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

public import PaperLib.Analysis.Matrix.TraceConvexity
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2005_08797.TruncatedEntropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Truncated Free-Energy Convexity, Swap Circuits, and Higher-Order Overlap Gradients

This module formalizes the convexity of the truncated variational free energy objective (both
explicitly at second order `K = 2` and for arbitrary truncation order `K`), the bipartite swap
operator and ancilla-free Destructive Swap Test circuit, the qubit-efficient ancilla-controlled
swap and mid-circuit reset gadget for cubic state overlaps, and the tripartite cyclic-shift
gradient reduction for `Tr(ρ(θ)^3)` (all proved under standard Lean axioms).

## Main declarations

- Convexity of truncated entropy & free energy:
  `secondOrderEntropyLoss`, `secondOrderScalarFun`, `deriv2_secondOrderScalarFun`,
  `one_le_deriv2_secondOrderScalarFun`, `convexOn_secondOrderEntropyLoss`,
  `concaveOn_truncatedEntropy_two`, `convexOn_truncatedFreeEnergy_two`,
  `truncatedEntropyNegScalar`, `convexOn_truncatedEntropyNegScalar`,
  `concaveOn_truncatedEntropy`, `convexOn_truncatedFreeEnergy`.
- Swap operator & Destructive Swap Test:
  `swapMatrix`, `trace_kronecker_mul_swapMatrix`, `destructiveSwapCircuit`,
  `destructiveSwapCircuit_mem_unitaryGroup`, `destructiveSwapSign`,
  `destructiveSwapCircuit_observable_eq_swapMatrix`,
  `destructiveSwapTest_expectation_eq_trace_mul`,
  `destructiveSwapTest_re_expectation_eq_purity`,
  `multiQubitDestructiveSwapCircuit`, `multiQubitDestructiveSwapSign`,
  `multiQubitDestructiveSwapSign_eq_prod`,
  `multiQubitDestructiveSwapCircuit_mem_unitaryGroup`,
  `multiQubitDestructiveSwapCircuit_observable_eq_swapMatrix`,
  `multiQubitDestructiveSwapTest_expectation_eq_trace_mul`,
  `multiQubitDestructiveSwapTest_re_expectation_eq_purity`.
- Qubit-efficient cubic state overlap circuit with mid-circuit reset:
  `ancillaPlusState`, `isDensityMatrix_ancillaPlusState`, `cubicOverlapStage1`,
  `cubicOverlapFinalState`, `cubicOverlapCircuit_expectation_eq`,
  `cubicOverlapCircuit_self_expectation_eq`, `cubicOverlapCircuit_re_expectation_eq`,
  `isDensityMatrix_cubicOverlapStage1`, `isDensityMatrix_cubicOverlapFinalState`.
- Higher-order overlap gradient reduction:
  `tripartiteSwap12`, `tripartiteSwap23`, `trace_kronecker3_mul_tripartiteSwap`,
  `trace_kronecker3_tripartiteSwap_eq_star_swap12`,
  `trace_kronecker3_tripartiteSwap_eq_star_swap13`,
  `hasDerivAt_trace_pow_three_eq_tripartiteSwap`,
  `deriv_re_trace_pow_three_eq_tripartiteSwap`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`), `Fig1.pdf`,
and `Fig2.pdf`:
- `Fig1.pdf` & lines 171, 183–191, 1498: `swapMatrix`, `destructiveSwapCircuit`,
  `destructiveSwapTest_expectation_eq_trace_mul`, `multiQubitDestructiveSwapCircuit`,
  `multiQubitDestructiveSwapSign`, `multiQubitDestructiveSwapCircuit_observable_eq_swapMatrix`,
  `multiQubitDestructiveSwapTest_expectation_eq_trace_mul`,
  `multiQubitDestructiveSwapTest_re_expectation_eq_purity` (built on
  `QuantumInformation.hadamardBool`, `QuantumInformation.controlledNot`,
  `QuantumInformation.diffusionOp`, `QuantumInformation.cnotChain`).
- `Fig2.pdf` & lines 193–201: `ancillaPlusState`, `cubicOverlapStage1`,
  `cubicOverlapFinalState`, `cubicOverlapCircuit_expectation_eq`,
  `cubicOverlapCircuit_self_expectation_eq`, `cubicOverlapCircuit_re_expectation_eq` (built on
  `QuantumInformation.hadamardBool`, `QuantumInformation.proj0Bool`,
  `QuantumInformation.controlledGate`, `QuantumInformation.pauliZBool`).
- Eq. `\eqref{EQ:35}` & Lemma `\ref{PR:1}` (lines 323–342): `secondOrderEntropyLoss`,
  `convexOn_secondOrderEntropyLoss`, `convexOn_truncatedFreeEnergy_two`,
  `concaveOn_truncatedEntropy`, `convexOn_truncatedFreeEnergy`.
- Lemma `\ref{lemma:optimization:1}` (lines 1628–1663): `tripartiteSwap12`, `tripartiteSwap23`,
  `hasDerivAt_trace_pow_three_eq_tripartiteSwap`, `deriv_re_trace_pow_three_eq_tripartiteSwap`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Matrix QuantumInformation
open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: Convexity of the 2-Truncated and General-K Truncated Free Energy -/

section Convexity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The negative second-order truncated entropy functional
`g(ρ) = 2 * Re Tr(ρ^2) - (1 / 2) * Re Tr(ρ^3) - 3 / 2`. -/
def secondOrderEntropyLoss (ρ : Matrix m m 𝕜) : ℝ :=
  2 * RCLike.re (ρ ^ 2).trace - (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace - 3 / 2

theorem secondOrderEntropyLoss_def :
    secondOrderEntropyLoss (𝕜 := 𝕜) (m := m) =
      fun ρ ↦ 2 * RCLike.re (ρ ^ 2).trace - (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace - 3 / 2 :=
  by rfl

@[simp, grind =] theorem secondOrderEntropyLoss_apply (ρ : Matrix m m 𝕜) :
    secondOrderEntropyLoss ρ =
      2 * RCLike.re (ρ ^ 2).trace - (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace - 3 / 2 :=
  by rfl

@[grind =] theorem secondOrderEntropyLoss_zero :
    secondOrderEntropyLoss (0 : Matrix m m 𝕜) = -(3 / 2) := by
  simp [secondOrderEntropyLoss_apply]

/-- For a density matrix `ρ`, `secondOrderEntropyLoss ρ` equals `-truncatedEntropy 2 ρ`. -/
theorem IsDensityMatrix.secondOrderEntropyLoss_eq_neg_truncatedEntropy {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    secondOrderEntropyLoss ρ = -truncatedEntropy 2 ρ := by
  rw [secondOrderEntropyLoss_apply, IsDensityMatrix.truncatedEntropy_two_eq hρ]
  ring

/-- Decomposition of the second-order truncated free energy of a density matrix `ρ` into the
linear energy expectation and `β⁻¹ * secondOrderEntropyLoss ρ`. -/
theorem IsDensityMatrix.truncatedFreeEnergy_two_eq_add_secondOrderEntropyLoss
    (H : Matrix m m 𝕜) (β : ℝ) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    truncatedFreeEnergy 2 H β ρ = RCLike.re (H * ρ).trace + β⁻¹ * secondOrderEntropyLoss ρ := by
  rw [truncatedFreeEnergy_two_eq H β hρ, secondOrderEntropyLoss_apply]

/-- Scalar polynomial `f(x) = 2x^2 - x^3 / 2 - 3 / 2` associated with `secondOrderEntropyLoss`. -/
def secondOrderScalarFun (x : ℝ) : ℝ :=
  2 * x ^ 2 - (1 / 2 : ℝ) * x ^ 3 - 3 / 2

theorem secondOrderScalarFun_def :
    secondOrderScalarFun = fun x : ℝ ↦ 2 * x ^ 2 - (1 / 2 : ℝ) * x ^ 3 - 3 / 2 := by rfl

@[simp, grind =] theorem secondOrderScalarFun_apply (x : ℝ) :
    secondOrderScalarFun x = 2 * x ^ 2 - (1 / 2 : ℝ) * x ^ 3 - 3 / 2 := by rfl

/-- Second derivative `f''(x) = 4 - 3x` of `secondOrderScalarFun`. -/
theorem deriv2_secondOrderScalarFun (x : ℝ) :
    deriv (deriv secondOrderScalarFun) x = 4 - 3 * x := by
  have hd1 : deriv secondOrderScalarFun = fun y : ℝ ↦ 4 * y - (3 / 2 : ℝ) * y ^ 2 := by
    funext y
    rw [secondOrderScalarFun_def]
    refine ((((hasDerivAt_pow 2 y).const_mul (2 : ℝ)).sub
      ((hasDerivAt_pow 3 y).const_mul (1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)).deriv.trans ?_
    ring
  rw [hd1]
  refine (((hasDerivAt_id' x).const_mul (4 : ℝ)).sub
    ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))).deriv.trans ?_
  ring

/-- Uniform strict positivity `f''(x) = 4 - 3x ≥ 1` on `[0, 1]`. -/
theorem one_le_deriv2_secondOrderScalarFun {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ deriv (deriv secondOrderScalarFun) x := by
  rw [deriv2_secondOrderScalarFun]
  linarith [hx.2]

/-- Convexity of `secondOrderScalarFun` on `[0, 1]`. -/
theorem convexOn_secondOrderScalarFun :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) secondOrderScalarFun := by
  have heq : secondOrderScalarFun = fun x : ℝ ↦ (2 * x ^ 2 - x ^ 3 / 2) + (-(3 / 2 : ℝ)) := by
    funext x; rw [secondOrderScalarFun_apply]; ring
  rw [heq]
  exact ConvexOn.add_const
    (Matrix.convexOn_cubic_sub_half_cube_Icc (by norm_num : (1 : ℝ) ≤ 4 / 3)) (-(3 / 2 : ℝ))

/-- For any Hermitian matrix `ρ`, `Re Tr(cfc (fun x ↦ 2x^2 - x^3 / 2) ρ)` equals
`2 * Re Tr(ρ^2) - (1 / 2) * Re Tr(ρ^3)`. -/
theorem IsHermitian.re_trace_cfc_cubic_eq {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) ρ).trace =
      2 * RCLike.re (ρ ^ 2).trace - (1 / 2 : ℝ) * RCLike.re (ρ ^ 3).trace := by
  have hs : (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) =
      fun x : ℝ ↦ (2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x ^ 3 := by funext x; ring
  have hc1 : ContinuousOn (fun x : ℝ ↦ (2 : ℝ) * x ^ 2) (spectrum ℝ ρ) :=
    Continuous.continuousOn (by fun_prop)
  have hc2 : ContinuousOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3) (spectrum ℝ ρ) :=
    Continuous.continuousOn (by fun_prop)
  rw [hs, cfc_sub (fun x : ℝ ↦ (2 : ℝ) * x ^ 2) (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3) ρ hc1 hc2,
    cfc_const_mul (2 : ℝ) (· ^ 2) ρ, cfc_const_mul (1 / 2 : ℝ) (· ^ 3) ρ,
    cfc_pow_id ρ 2 hρ.isSelfAdjoint, cfc_pow_id ρ 3 hρ.isSelfAdjoint,
    trace_sub, trace_smul, trace_smul, map_sub, RCLike.smul_re, RCLike.smul_re]

/-- Convexity of `secondOrderEntropyLoss` on the convex set of density matrices. -/
theorem convexOn_secondOrderEntropyLoss :
    ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} secondOrderEntropyLoss := by
  have hcfc : ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}
      (fun ρ ↦ RCLike.re (cfc (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) ρ).trace + (-(3 / 2 : ℝ))) :=
    ConvexOn.add_const (Matrix.convexOn_re_trace_cfc_isDensityMatrix
      (Matrix.convexOn_cubic_sub_half_cube_Icc (by norm_num : (1 : ℝ) ≤ 4 / 3))) (-(3 / 2 : ℝ))
  refine hcfc.congr fun ρ hρ ↦ ?_
  dsimp only
  rw [secondOrderEntropyLoss_apply, IsHermitian.re_trace_cfc_cubic_eq hρ.isHermitian]
  ring

/-- Concavity of the second-order truncated von Neumann entropy `truncatedEntropy 2` on the set
of density matrices. -/
theorem concaveOn_truncatedEntropy_two :
    ConcaveOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} (truncatedEntropy 2) := by
  refine neg_convexOn_iff.mp ?_
  refine convexOn_secondOrderEntropyLoss.congr fun ρ hρ ↦ ?_
  rw [Pi.neg_apply, IsDensityMatrix.secondOrderEntropyLoss_eq_neg_truncatedEntropy hρ]

end Convexity

section GeneralKConvexity

/-- Scalar function `g_K(x) = -x * ∑_{k=1}^K (1 - x)^k / k` generating `-S_K(ρ)` via functional
calculus. -/
def truncatedEntropyNegScalar (K : ℕ) (x : ℝ) : ℝ :=
  -x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)

theorem truncatedEntropyNegScalar_def (K : ℕ) :
    truncatedEntropyNegScalar K =
      fun x : ℝ ↦ -x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) := by rfl

@[simp, grind =] theorem truncatedEntropyNegScalar_apply (K : ℕ) (x : ℝ) :
    truncatedEntropyNegScalar K x = -x * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) := by rfl

@[grind =] theorem truncatedEntropyNegScalar_zero (x : ℝ) :
    truncatedEntropyNegScalar 0 x = 0 := by simp [truncatedEntropyNegScalar_apply]

private lemma sum_Icc_pow_sub_pow (a : ℝ) :
    ∀ {K : ℕ}, 1 ≤ K → ∑ k ∈ Finset.Icc 1 K, (a ^ (k - 1) - a ^ k) = 1 - a ^ K
  | 0, hK => absurd hK (by decide)
  | m + 1, _ => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
          sum_Icc_pow_sub_pow a (Nat.pos_of_ne_zero hm)]
        simp only [Nat.add_sub_cancel]; ring

private lemma hasDerivAt_one_sub_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) ^ n) (-(n : ℝ) * (1 - x) ^ (n - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
  exact ((hasDerivAt_pow n (1 - x)).comp x h1).congr_deriv (by ring)

/-- Convexity of `truncatedEntropyNegScalar K` on `[0, 1]` for all truncation orders `K : ℕ`. -/
theorem convexOn_truncatedEntropyNegScalar (K : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (truncatedEntropyNegScalar K) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [show truncatedEntropyNegScalar 0 = fun _ : ℝ ↦ (0 : ℝ) from
      funext truncatedEntropyNegScalar_zero]
    exact convexOn_const 0 (convex_Icc 0 1)
  · have hK1 : 1 ≤ K := hK
    let f' : ℝ → ℝ := fun x ↦ 1 - (1 - x) ^ K - ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)
    let f'' : ℝ → ℝ :=
      fun x ↦ (K : ℝ) * (1 - x) ^ (K - 1) + ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ (k - 1)
    have hcont : ContinuousOn (truncatedEntropyNegScalar K) (Set.Icc 0 1) :=
      Continuous.continuousOn (by rw [truncatedEntropyNegScalar_def]; fun_prop)
    have hf1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (truncatedEntropyNegScalar K) (f' x) x := by
      intro x _
      rw [show truncatedEntropyNegScalar K =
          fun y : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, (-y) * ((1 - y) ^ k / (k : ℝ)) from
        funext fun y ↦ by rw [truncatedEntropyNegScalar_apply, Finset.mul_sum]]
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          HasDerivAt (fun y : ℝ ↦ (-y) * ((1 - y) ^ k / (k : ℝ)))
            (((1 - x) ^ (k - 1) - (1 - x) ^ k) - (1 - x) ^ k / (k : ℝ)) x := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine (((hasDerivAt_id x).neg).mul
          ((hasDerivAt_one_sub_pow k x).div_const (k : ℝ))).congr_deriv ?_
        simp only [Pi.neg_apply, id_eq]
        have hpow_succ : (1 - x) ^ k = (1 - x) ^ (k - 1) * (1 - x) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        field_simp [hk0]
        linear_combination (k : ℝ) * hpow_succ
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      rw [Finset.sum_sub_distrib, sum_Icc_pow_sub_pow (1 - x) hK1]
    have hf2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' x) x := by
      intro x _
      have hmain : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ K)
          ((K : ℝ) * (1 - x) ^ (K - 1)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_one_sub_pow K x)).congr_deriv (by ring)
      have htail : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, (1 - y) ^ k / (k : ℝ))
          (∑ k ∈ Finset.Icc 1 K, -(1 - x) ^ (k - 1)) x := by
        refine HasDerivAt.fun_sum fun k hk ↦ ?_
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
        exact ((hasDerivAt_one_sub_pow k x).div_const (k : ℝ)).congr_deriv (by field_simp [hk0])
      refine (hmain.sub htail).congr_deriv ?_
      dsimp only [f'']; rw [Finset.sum_neg_distrib, sub_neg_eq_add]
    have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f'' x := fun x hx ↦ by
      have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg h1mx _))
        (Finset.sum_nonneg fun k _ ↦ pow_nonneg h1mx _)
    exact Matrix.convexOn_Icc_of_hasDerivAt2_nonneg hcont hf1 hf2 hnonneg

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Spectral trace identity linking `cfc (truncatedEntropyNegScalar K) ρ` to `-truncatedEntropy K ρ`
for any Hermitian matrix `ρ`. -/
theorem IsHermitian.re_trace_cfc_truncatedEntropyNegScalar {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (K : ℕ) :
    RCLike.re (cfc (truncatedEntropyNegScalar K) ρ).trace = -truncatedEntropy K ρ := by
  rw [hρ.re_trace_cfc_eq_sum_inner (truncatedEntropyNegScalar K) hρ.eigenvectorBasis,
    IsHermitian.truncatedEntropy_eq_sum_eigenvalues hρ K, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hρ.re_inner_cfc_eq_sum, Finset.sum_eq_single k]
  · have hnorm : ‖inner 𝕜 (hρ.eigenvectorBasis k) (hρ.eigenvectorBasis k)‖ = 1 := by
      rw [orthonormal_iff_ite.mp hρ.eigenvectorBasis.orthonormal]; simp
    rw [hnorm, one_pow, one_mul, truncatedEntropyNegScalar_apply]; ring
  · intro i _ hik
    rw [orthonormal_iff_ite.mp hρ.eigenvectorBasis.orthonormal,
      ite_eq_right_iff.mpr fun h ↦ absurd h hik]; simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Concavity of the `K`-truncated von Neumann entropy `truncatedEntropy K` on the set of density
matrices for every truncation order `K : ℕ`. -/
theorem concaveOn_truncatedEntropy (K : ℕ) :
    ConcaveOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} (truncatedEntropy K) := by
  refine neg_convexOn_iff.mp ?_
  refine (Matrix.convexOn_re_trace_cfc_isDensityMatrix
    (convexOn_truncatedEntropyNegScalar K)).congr fun ρ hρ ↦ ?_
  dsimp only
  rw [Pi.neg_apply, IsHermitian.re_trace_cfc_truncatedEntropyNegScalar hρ.isHermitian K]

/-- Convexity of the `K`-truncated free energy `truncatedFreeEnergy K H β` on the set of density
matrices for every truncation order `K : ℕ`, matrix `H`, and `β > 0`. -/
theorem convexOn_truncatedFreeEnergy (K : ℕ) (H : Matrix m m 𝕜) {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} (truncatedFreeEnergy K H β) := by
  let L : Matrix m m 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun ρ ↦ RCLike.re (H * ρ).trace
      map_add' := fun ρ₁ ρ₂ ↦ by rw [mul_add, trace_add, map_add]
      map_smul' := fun c ρ ↦ by
        rw [mul_smul_comm, trace_smul, RCLike.smul_re, RingHom.id_apply, smul_eq_mul] }
  have hlin : ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} L :=
    L.convexOn convex_setOf_isDensityMatrix
  have hent : ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} (fun ρ ↦ -truncatedEntropy K ρ) :=
    neg_convexOn_iff.mpr (concaveOn_truncatedEntropy K)
  refine (hlin.add (hent.smul (inv_pos.mpr hβ).le)).congr fun ρ _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, truncatedFreeEnergy_apply, L,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Convexity of the second-order truncated free energy `truncatedFreeEnergy 2 H β` on the set of
density matrices for any matrix `H` and positive inverse temperature `β > 0`. -/
theorem convexOn_truncatedFreeEnergy_two (H : Matrix m m 𝕜) {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} (truncatedFreeEnergy 2 H β) :=
  convexOn_truncatedFreeEnergy 2 H hβ

end GeneralKConvexity

/-! ### Section 2: Swap Operator and Ancilla-Free Destructive Swap Test -/

section SwapAndDestructiveSwap

/-- Bipartite register swap operator sending computational basis state `(k, l)` to `(l, k)`. -/
def swapMatrix (m R : Type*) [DecidableEq m] [Zero R] [One R] : Matrix (m × m) (m × m) R :=
  Matrix.of fun ij kl ↦ if ij.1 = kl.2 ∧ ij.2 = kl.1 then 1 else 0

theorem swapMatrix_def (m R : Type*) [DecidableEq m] [Zero R] [One R] :
    swapMatrix m R = Matrix.of fun ij kl ↦ if ij.1 = kl.2 ∧ ij.2 = kl.1 then 1 else 0 := by rfl

@[simp, grind =] theorem swapMatrix_apply {m R : Type*} [DecidableEq m] [Zero R] [One R]
    (ij kl : m × m) :
    swapMatrix m R ij kl = if ij.1 = kl.2 ∧ ij.2 = kl.1 then 1 else 0 := by rfl

/-- Right-multiplying by `swapMatrix` swaps the two factors of every column index. -/
theorem mul_swapMatrix {m p R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix p (m × m) R) : M * swapMatrix m R = M.submatrix id Prod.swap := by
  ext u ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapMatrix_apply, mul_ite, mul_one, mul_zero,
    submatrix_apply, id_eq, Prod.swap_prod_mk, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Left-multiplying by `swapMatrix` swaps the two factors of every row index. -/
theorem swapMatrix_mul {m p R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix (m × m) p R) : swapMatrix m R * M = M.submatrix Prod.swap id := by
  ext ⟨i, j⟩ v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapMatrix_apply, ite_mul, one_mul, zero_mul,
    submatrix_apply, id_eq, Prod.swap_prod_mk, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

@[simp, grind =] theorem swapMatrix_mul_self {m R : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] : swapMatrix m R * swapMatrix m R = 1 := by
  rw [mul_swapMatrix]; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.one_apply, Prod.ext_iff]

@[simp, grind =] theorem conjTranspose_swapMatrix {m R : Type*} [DecidableEq m]
    [Semiring R] [StarRing R] : (swapMatrix m R)ᴴ = swapMatrix m R := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [conjTranspose_apply, swapMatrix_apply]
  by_cases h : k = j ∧ l = i
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i = l ∧ j = k) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

theorem isHermitian_swapMatrix {m R : Type*} [DecidableEq m] [Semiring R] [StarRing R] :
    (swapMatrix m R).IsHermitian := conjTranspose_swapMatrix

theorem swapMatrix_mem_unitaryGroup {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] : swapMatrix m R ∈ Matrix.unitaryGroup (m × m) R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_swapMatrix,
    swapMatrix_mul_self]

/-- Swap-test overlap identity: `Tr((ρ ⊗ σ) * SWAP) = Tr(ρ * σ)`. -/
@[simp, grind =] theorem trace_kronecker_mul_swapMatrix {m R : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] (ρ σ : Matrix m m R) : ((ρ ⊗ₖ σ) * swapMatrix m R).trace = (ρ * σ).trace := by
  rw [mul_swapMatrix, Matrix.trace]
  simp only [diag_apply, submatrix_apply, id_eq, Fintype.sum_prod_type, Prod.swap_prod_mk,
    kroneckerMap_apply, Matrix.trace, Matrix.mul_apply]

/-- Purity swap-test identity: `Tr((ρ ⊗ ρ) * SWAP) = Tr(ρ^2)`. -/
theorem trace_kronecker_self_mul_swapMatrix {m R : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] (ρ : Matrix m m R) : ((ρ ⊗ₖ ρ) * swapMatrix m R).trace = (ρ ^ 2).trace := by
  rw [trace_kronecker_mul_swapMatrix, sq]

/-- Ancilla-free two-qubit Destructive Swap Test circuit `(H ⊗ I) * CNOT`. -/
def destructiveSwapCircuit : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlledNot (fun b : Bool ↦ b = true)

theorem destructiveSwapCircuit_def :
    destructiveSwapCircuit =
      (hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlledNot (fun b : Bool ↦ b = true) := by
  rfl

theorem destructiveSwapCircuit_mem_unitaryGroup :
    destructiveSwapCircuit ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [destructiveSwapCircuit_def]
  refine Submonoid.mul_mem _ ?_ (controlledNot_mem_unitaryGroup _)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
    hadamardBool_isHermitian.eq, conjTranspose_one, ← mul_kronecker_mul, hadamardBool_mul_self,
    mul_one, one_kronecker_one]

/-- Post-processing sign `(-1)^(a · b)` for computational-basis outcomes of the Destructive Swap
Test (`-1` on `(true, true)` and `+1` on `(false, false)`, `(false, true)`, `(true, false)`). -/
def destructiveSwapSign (ab : Bool × Bool) : ℝ :=
  if ab.1 = true ∧ ab.2 = true then -1 else 1

theorem destructiveSwapSign_def :
    destructiveSwapSign = fun ab : Bool × Bool ↦ if ab.1 = true ∧ ab.2 = true then -1 else 1 := by
  rfl

@[simp, grind =] theorem destructiveSwapSign_apply (ab : Bool × Bool) :
    destructiveSwapSign ab = if ab.1 = true ∧ ab.2 = true then -1 else 1 := by rfl

/-- Heisenberg-picture identity for the Destructive Swap Test: conjugating the diagonal
post-processing observable by `destructiveSwapCircuit` reconstructs `swapMatrix Bool ℂ`. -/
theorem destructiveSwapCircuit_observable_eq_swapMatrix :
    destructiveSwapCircuitᴴ *
        Matrix.diagonal (fun ab : Bool × Bool ↦ (destructiveSwapSign ab : ℂ)) *
        destructiveSwapCircuit =
      swapMatrix Bool ℂ := by
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let D : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.diagonal fun ab : Bool × Bool ↦ (destructiveSwapSign ab : ℂ)
  have hD : D = proj0Bool ⊗ₖ (1 : Matrix Bool Bool ℂ) + proj1Bool ⊗ₖ pauliZBool := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [D]
  have hH0 : hadamardBoolᴴ * proj0Bool * hadamardBool = (2 : ℂ)⁻¹ • (1 + pauliXBool) := by
    rw [hadamardBool_isHermitian.eq]
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, hinv]
  have hH1 : hadamardBoolᴴ * proj1Bool * hadamardBool = (2 : ℂ)⁻¹ • (1 - pauliXBool) := by
    rw [hadamardBool_isHermitian.eq]
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply, hinv]
  have hM :
      (hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ * D *
          (hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
        (2 : ℂ)⁻¹ • ((1 + pauliXBool) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
          (1 - pauliXBool) ⊗ₖ pauliZBool) := by
    rw [hD, conjTranspose_kronecker, conjTranspose_one, mul_add, add_mul]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hH0, hH1, smul_kronecker,
      ← smul_add]
  have hact : ∀ p q : Bool × Bool,
      controlledNot (fun b : Bool ↦ b = true) p q =
        if p = (q.1, xor q.1 q.2) then 1 else 0 := by
    intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> simp [controlledNot_def]
  have hL : ∀ M : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      (controlledNot (fun b : Bool ↦ b = true))ᴴ * M =
        Matrix.of fun p r ↦ M (p.1, xor p.1 p.2) r := by
    intro M
    ext p r
    rw [Matrix.mul_apply, Fintype.sum_eq_single (p.1, xor p.1 p.2)]
    · rw [conjTranspose_apply, hact]
      simp
    · intro x hx
      rw [conjTranspose_apply, hact]
      have hne : x ≠ (p.1, xor p.1 p.2) := hx
      simp [hne]
  have hR : ∀ N : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      N * controlledNot (fun b : Bool ↦ b = true) =
        Matrix.of fun p q ↦ N p (q.1, xor q.1 q.2) := by
    intro N
    ext p q
    simp [Matrix.mul_apply, hact]
  have hassoc :
      destructiveSwapCircuitᴴ * D * destructiveSwapCircuit =
        (controlledNot (fun b : Bool ↦ b = true))ᴴ *
          ((hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ * D *
            (hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
          controlledNot (fun b : Bool ↦ b = true) := by
    rw [destructiveSwapCircuit_def, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [show Matrix.diagonal (fun ab : Bool × Bool ↦ (destructiveSwapSign ab : ℂ)) = D from rfl,
    hassoc, hM, hL, hR]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [Matrix.one_apply] <;> norm_num

/-- **Destructive Swap Test Theorem**: measuring `destructiveSwapCircuit * (ρ ⊗ₖ σ) *
destructiveSwapCircuitᴴ` in the computational basis and weighting outcomes by `destructiveSwapSign`
yields exact state overlap `(ρ * σ).trace`. -/
theorem destructiveSwapTest_expectation_eq_trace_mul (ρ σ : Matrix Bool Bool ℂ) :
    (∑ ab : Bool × Bool,
      (destructiveSwapSign ab : ℂ) *
        (destructiveSwapCircuit * (ρ ⊗ₖ σ) * destructiveSwapCircuitᴴ) ab ab) =
      (ρ * σ).trace := by
  let D : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.diagonal (fun ab ↦ (destructiveSwapSign ab : ℂ))
  have hsum :
      (∑ ab : Bool × Bool,
        (destructiveSwapSign ab : ℂ) *
          (destructiveSwapCircuit * (ρ ⊗ₖ σ) * destructiveSwapCircuitᴴ) ab ab) =
        ((destructiveSwapCircuit * (ρ ⊗ₖ σ) * destructiveSwapCircuitᴴ) * D).trace := by
    dsimp only [D]
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
  have htr : ((destructiveSwapCircuit * (ρ ⊗ₖ σ) * destructiveSwapCircuitᴴ) * D).trace =
      ((ρ ⊗ₖ σ) * (destructiveSwapCircuitᴴ * D * destructiveSwapCircuit)).trace := by
    calc
      ((destructiveSwapCircuit * (ρ ⊗ₖ σ) * destructiveSwapCircuitᴴ) * D).trace
          = (destructiveSwapCircuit * ((ρ ⊗ₖ σ) * (destructiveSwapCircuitᴴ * D))).trace := by
              simp only [Matrix.mul_assoc]
      _ = (((ρ ⊗ₖ σ) * (destructiveSwapCircuitᴴ * D)) * destructiveSwapCircuit).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((ρ ⊗ₖ σ) * (destructiveSwapCircuitᴴ * D * destructiveSwapCircuit)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hsum, htr]
  dsimp only [D]
  rw [destructiveSwapCircuit_observable_eq_swapMatrix, trace_kronecker_mul_swapMatrix]

/-- Real-part purity specialization of the single-qubit Destructive Swap Test for `σ = ρ`. -/
theorem destructiveSwapTest_re_expectation_eq_purity (ρ : Matrix Bool Bool ℂ) :
    (∑ ab : Bool × Bool,
      destructiveSwapSign ab *
        RCLike.re ((destructiveSwapCircuit * (ρ ⊗ₖ ρ) * destructiveSwapCircuitᴴ) ab ab)) =
      RCLike.re (ρ ^ 2).trace := by
  have h := congrArg RCLike.re (destructiveSwapTest_expectation_eq_trace_mul ρ ρ)
  rw [sq, ← h, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  exact (RCLike.re_ofReal_mul (destructiveSwapSign ab) _).symm

/-- Multi-qubit ancilla-free Destructive Swap Test circuit
`(diffusionOp n ⊗ₖ I) * cnotChain n` on two `n`-qubit registers (`Fig1.pdf`, Algorithm 1 step 5,
Algorithm S1 step 5). -/
def multiQubitDestructiveSwapCircuit (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * cnotChain n

theorem multiQubitDestructiveSwapCircuit_def (n : ℕ) :
    multiQubitDestructiveSwapCircuit n =
      (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * cnotChain n := by
  rfl

/-- Multi-qubit post-processing parity sign `(-1)^{#{i | a_i = true ∧ b_i = true}}` for the `2n`-bit
computational-basis measurement outcomes `(a, b)` of the `n`-qubit Destructive Swap Test
(`Fig1.pdf`). -/
def multiQubitDestructiveSwapSign (n : ℕ) (ab : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ ab.1 i = true ∧ ab.2 i = true).card

theorem multiQubitDestructiveSwapSign_def (n : ℕ) :
    multiQubitDestructiveSwapSign n = fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ ab.1 i = true ∧ ab.2 i = true).card := by rfl

@[simp, grind =] theorem multiQubitDestructiveSwapSign_apply (n : ℕ)
    (ab : (Fin n → Bool) × (Fin n → Bool)) :
    multiQubitDestructiveSwapSign n ab =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ ab.1 i = true ∧ ab.2 i = true).card := by rfl

/-- Bitwise parity factorization of `multiQubitDestructiveSwapSign` into single-qubit pair signs. -/
theorem multiQubitDestructiveSwapSign_eq_prod (n : ℕ)
    (ab : (Fin n → Bool) × (Fin n → Bool)) :
    multiQubitDestructiveSwapSign n ab =
      ∏ i : Fin n, destructiveSwapSign (ab.1 i, ab.2 i) := by
  simp [multiQubitDestructiveSwapSign_apply, destructiveSwapSign_apply, Finset.prod_ite]

private def pairPiTensor (n : ℕ) (M : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun ab cd ↦ ∏ i : Fin n, M i (ab.1 i, ab.2 i) (cd.1 i, cd.2 i)

private def pairRegEquiv (n : ℕ) :
    (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun ab i := (ab.1 i, ab.2 i)
  left_inv _ := rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma pairPiTensor_mul (n : ℕ)
    (M N : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    pairPiTensor n M * pairPiTensor n N = pairPiTensor n (fun i ↦ M i * N i) := by
  ext ab ef
  simp only [pairPiTensor, Matrix.mul_apply, Matrix.of_apply]
  rw [← (pairRegEquiv n).sum_comp]
  simp only [pairRegEquiv, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i w ↦ M i (ab.1 i, ab.2 i) w * N i w (ef.1 i, ef.2 i)).symm

private lemma conjTranspose_pairPiTensor (n : ℕ)
    (M : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (pairPiTensor n M)ᴴ = pairPiTensor n (fun i ↦ (M i)ᴴ) := by
  ext ab cd
  simp only [pairPiTensor, conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_prod]

private lemma diffusionOp_kronecker_one_eq_pairPiTensor (n : ℕ) :
    diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      pairPiTensor n (fun _ ↦ hadamardBool ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  ext ab cd
  simp only [pairPiTensor, Matrix.of_apply, kroneckerMap_apply, diffusionOp_apply,
    Finset.prod_mul_distrib]
  congr 1
  by_cases h : ab.2 = cd.2
  · rw [h, Matrix.one_apply_eq]
    symm
    exact Finset.prod_eq_one fun i _ ↦ Matrix.one_apply_eq (cd.2 i)
  · rw [Matrix.one_apply_ne h]
    symm
    have hex : ∃ i : Fin n, ab.2 i ≠ cd.2 i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private lemma cnotChain_eq_pairPiTensor (n : ℕ) :
    cnotChain n = pairPiTensor n (fun _ ↦ controlledNot (fun b : Bool ↦ b = true)) := by
  ext ab cd
  simp only [cnotChain_apply, pairPiTensor, Matrix.of_apply, controlledNot_def,
    controlledGate_apply]
  by_cases h : ab = (cd.1, fun i ↦ xor (cd.1 i) (cd.2 i))
  · subst ab
    simp only [↓reduceIte]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases h1 : cd.1 i <;> cases h2 : cd.2 i <;> simp [Matrix.one_apply, h1, h2]
  · simp only [h, ↓reduceIte]
    symm
    have hex : ∃ i : Fin n, (ab.1 i, ab.2 i) ≠ (cd.1 i, xor (cd.1 i) (cd.2 i)) := by
      by_contra hall
      push Not at hall
      exact h (Prod.ext (funext fun i ↦ (Prod.mk.inj (hall i)).1)
        (funext fun i ↦ (Prod.mk.inj (hall i)).2))
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases ha : ab.1 i <;> cases hb : ab.2 i <;> cases hc : cd.1 i <;> cases hd : cd.2 i <;>
      simp_all

private lemma multiQubitDestructiveSwapCircuit_eq_pairPiTensor (n : ℕ) :
    multiQubitDestructiveSwapCircuit n = pairPiTensor n (fun _ ↦ destructiveSwapCircuit) := by
  rw [multiQubitDestructiveSwapCircuit_def, diffusionOp_kronecker_one_eq_pairPiTensor,
    cnotChain_eq_pairPiTensor, pairPiTensor_mul]
  rfl

private lemma diagonal_multiQubitDestructiveSwapSign_eq_pairPiTensor (n : ℕ) :
    Matrix.diagonal (fun ab ↦ (multiQubitDestructiveSwapSign n ab : ℂ)) =
      pairPiTensor n
        (fun _ ↦ Matrix.diagonal (fun uv : Bool × Bool ↦ (destructiveSwapSign uv : ℂ))) := by
  ext ab cd
  simp only [pairPiTensor, Matrix.of_apply]
  by_cases h : ab = cd
  · subst h
    rw [Matrix.diagonal_apply_eq, multiQubitDestructiveSwapSign_eq_prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  · rw [Matrix.diagonal_apply_ne _ h]
    symm
    have hex : ∃ i : Fin n, (ab.1 i, ab.2 i) ≠ (cd.1 i, cd.2 i) := by
      by_contra hall
      push Not at hall
      exact h (Prod.ext (funext fun i ↦ (Prod.mk.inj (hall i)).1)
        (funext fun i ↦ (Prod.mk.inj (hall i)).2))
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private lemma swapMatrix_eq_pairPiTensor (n : ℕ) :
    swapMatrix (Fin n → Bool) ℂ = pairPiTensor n (fun _ ↦ swapMatrix Bool ℂ) := by
  ext ab cd
  simp only [pairPiTensor, Matrix.of_apply, swapMatrix_apply]
  by_cases h : ab.1 = cd.2 ∧ ab.2 = cd.1
  · rcases h with ⟨h1, h2⟩
    simp [h1, h2]
  · simp only [h, ↓reduceIte]
    symm
    have hex : ∃ i : Fin n, ¬ (ab.1 i = cd.2 i ∧ ab.2 i = cd.1 i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Unitarity of the `n`-qubit Destructive Swap Test circuit (`Fig1.pdf`). -/
theorem multiQubitDestructiveSwapCircuit_mem_unitaryGroup (n : ℕ) :
    multiQubitDestructiveSwapCircuit n ∈
      Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [multiQubitDestructiveSwapCircuit_def]
  refine Submonoid.mul_mem _ ?_ (cnotChain_mem_unitaryGroup n)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
    (diffusionOp_isHermitian n).eq, conjTranspose_one, ← mul_kronecker_mul, diffusionOp_mul_self,
    mul_one, one_kronecker_one]

/-- Multi-qubit Heisenberg-picture identity for the Destructive Swap Test (`Fig1.pdf`):
conjugating the diagonal `2n`-bit parity observable `multiQubitDestructiveSwapSign n` by
`multiQubitDestructiveSwapCircuit n` reconstructs the `n`-qubit register swap operator
`swapMatrix (Fin n → Bool) ℂ`. -/
theorem multiQubitDestructiveSwapCircuit_observable_eq_swapMatrix (n : ℕ) :
    (multiQubitDestructiveSwapCircuit n)ᴴ *
        Matrix.diagonal (fun ab ↦ (multiQubitDestructiveSwapSign n ab : ℂ)) *
        multiQubitDestructiveSwapCircuit n =
      swapMatrix (Fin n → Bool) ℂ := by
  rw [multiQubitDestructiveSwapCircuit_eq_pairPiTensor,
    diagonal_multiQubitDestructiveSwapSign_eq_pairPiTensor, conjTranspose_pairPiTensor,
    pairPiTensor_mul, pairPiTensor_mul, swapMatrix_eq_pairPiTensor]
  congr 1; funext _
  exact destructiveSwapCircuit_observable_eq_swapMatrix

/-- **Multi-Qubit Destructive Swap Test Theorem (`Fig1.pdf`, Algorithm 1 step 5, Algorithm S1
step 5)**: measuring `multiQubitDestructiveSwapCircuit n * (ρ ⊗ₖ σ) *
(multiQubitDestructiveSwapCircuit n)ᴴ` on two `n`-qubit registers in the computational basis and
weighting outcomes by `multiQubitDestructiveSwapSign n` yields the exact state overlap
`(ρ * σ).trace`. -/
theorem multiQubitDestructiveSwapTest_expectation_eq_trace_mul (n : ℕ)
    (ρ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ ab : (Fin n → Bool) × (Fin n → Bool),
      (multiQubitDestructiveSwapSign n ab : ℂ) *
        (multiQubitDestructiveSwapCircuit n * (ρ ⊗ₖ σ) *
          (multiQubitDestructiveSwapCircuit n)ᴴ) ab ab) =
      (ρ * σ).trace := by
  let U := multiQubitDestructiveSwapCircuit n
  let D : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.diagonal (fun ab ↦ (multiQubitDestructiveSwapSign n ab : ℂ))
  have hsum :
      (∑ ab : (Fin n → Bool) × (Fin n → Bool),
        (multiQubitDestructiveSwapSign n ab : ℂ) * (U * (ρ ⊗ₖ σ) * Uᴴ) ab ab) =
        ((U * (ρ ⊗ₖ σ) * Uᴴ) * D).trace := by
    dsimp only [D]
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
  have htr : ((U * (ρ ⊗ₖ σ) * Uᴴ) * D).trace = ((ρ ⊗ₖ σ) * (Uᴴ * D * U)).trace := by
    calc
      ((U * (ρ ⊗ₖ σ) * Uᴴ) * D).trace
          = (U * ((ρ ⊗ₖ σ) * (Uᴴ * D))).trace := by simp only [Matrix.mul_assoc]
      _ = (((ρ ⊗ₖ σ) * (Uᴴ * D)) * U).trace := Matrix.trace_mul_comm _ _
      _ = ((ρ ⊗ₖ σ) * (Uᴴ * D * U)).trace := by simp only [Matrix.mul_assoc]
  rw [hsum, htr]
  dsimp only [U, D]
  rw [multiQubitDestructiveSwapCircuit_observable_eq_swapMatrix, trace_kronecker_mul_swapMatrix]

/-- Real-part purity specialization of the `n`-qubit Destructive Swap Test (`Fig1.pdf`) for
`σ = ρ`. -/
theorem multiQubitDestructiveSwapTest_re_expectation_eq_purity (n : ℕ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ ab : (Fin n → Bool) × (Fin n → Bool),
      multiQubitDestructiveSwapSign n ab *
        RCLike.re
          ((multiQubitDestructiveSwapCircuit n * (ρ ⊗ₖ ρ) *
            (multiQubitDestructiveSwapCircuit n)ᴴ) ab ab)) =
      RCLike.re (ρ ^ 2).trace := by
  have h := congrArg RCLike.re (multiQubitDestructiveSwapTest_expectation_eq_trace_mul n ρ ρ)
  rw [sq, ← h, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  exact (RCLike.re_ofReal_mul (multiQubitDestructiveSwapSign n ab) _).symm

end SwapAndDestructiveSwap

/-! ### Section 3: Qubit-Efficient Cubic Overlap Circuit with Mid-Circuit Reset -/

section QubitEfficientCubicOverlap

/-- Single-qubit `|+⟩⟨+| = H |0⟩⟨0| Hᴴ` ancilla state prepared at the start of the cubic overlap
circuit. -/
def ancillaPlusState : Matrix Bool Bool ℂ :=
  hadamardBool * proj0Bool * hadamardBoolᴴ

theorem ancillaPlusState_def :
    ancillaPlusState = hadamardBool * proj0Bool * hadamardBoolᴴ := by rfl

@[simp, grind =] theorem ancillaPlusState_apply (i j : Bool) :
    ancillaPlusState i j = (2 : ℂ)⁻¹ := by
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [ancillaPlusState_def, hadamardBool_isHermitian.eq]
  cases i <;> cases j <;> simp [Matrix.mul_apply, hinv]

theorem isDensityMatrix_ancillaPlusState : ancillaPlusState.IsDensityMatrix := by
  have h0 : proj0Bool.IsDensityMatrix := by
    have hdiag : proj0Bool = Matrix.diagonal (fun b : Bool ↦ if b = false then (1 : ℂ) else 0) := by
      ext a b; cases a <;> cases b <;> simp
    rw [hdiag, Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun b ↦ ?_, by simp [Matrix.trace]⟩
    cases b <;> simp
  have hH : hadamardBoolᴴ * hadamardBool = 1 := by
    rw [hadamardBool_isHermitian.eq, hadamardBool_mul_self]
  exact h0.conj_of_conjTranspose_mul_self hH

/-- Stage-1 reduced state on `Bool × m` after applying
`controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ)` to `ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)`
and tracing out the second `m`-register prior to reset. -/
def cubicOverlapStage1 {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ : Matrix m m ℂ) : Matrix (Bool × m) (Bool × m) ℂ :=
  ((controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
      (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ).submatrix
    (Equiv.prodAssoc Bool m m) (Equiv.prodAssoc Bool m m)).partialTraceRight

theorem cubicOverlapStage1_def {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ : Matrix m m ℂ) :
    cubicOverlapStage1 ρ₁ ρ₂ =
      ((controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
          (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
          (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ).submatrix
        (Equiv.prodAssoc Bool m m) (Equiv.prodAssoc Bool m m)).partialTraceRight := by rfl

/-- Stage-2 final state on `Bool × (m × m)` obtained by resetting the second `m`-register to `ρ₃`,
applying the second controlled SWAP, and applying `hadamardBool` on the ancilla. -/
def cubicOverlapFinalState {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ ρ₃ : Matrix m m ℂ) : Matrix (Bool × (m × m)) (Bool × (m × m)) ℂ :=
  (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) *
    (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
      (cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃).submatrix
        (Equiv.prodAssoc Bool m m).symm (Equiv.prodAssoc Bool m m).symm *
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ) *
    (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))ᴴ

theorem cubicOverlapFinalState_def {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ ρ₃ : Matrix m m ℂ) :
    cubicOverlapFinalState ρ₁ ρ₂ ρ₃ =
      (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) *
        (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
          (cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃).submatrix
            (Equiv.prodAssoc Bool m m).symm (Equiv.prodAssoc Bool m m).symm *
          (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ) *
        (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))ᴴ := by rfl

private lemma partialTraceRight_submatrix_prodAssoc {m : Type*} [Fintype m]
    (A : Matrix Bool Bool ℂ) (M : Matrix (m × m) (m × m) ℂ) :
    ((A ⊗ₖ M).submatrix (Equiv.prodAssoc Bool m m)
      (Equiv.prodAssoc Bool m m)).partialTraceRight = A ⊗ₖ M.partialTraceRight := by
  ext ⟨a, x⟩ ⟨b, y⟩; simp [Matrix.partialTraceRight_apply, Finset.mul_sum]

private lemma partialTraceRight_kronecker_mul_swap {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ : Matrix m m ℂ) :
    ((ρ₁ ⊗ₖ ρ₂) * swapMatrix m ℂ).partialTraceRight = ρ₁ * ρ₂ := by
  rw [mul_swapMatrix]; ext x y; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

private lemma partialTraceRight_swap_mul_kronecker {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ : Matrix m m ℂ) :
    (swapMatrix m ℂ * (ρ₁ ⊗ₖ ρ₂)).partialTraceRight = ρ₂ * ρ₁ := by
  rw [swapMatrix_mul]; ext x y
  simp only [Matrix.partialTraceRight_apply, submatrix_apply, Prod.swap_prod_mk, id_eq,
    kroneckerMap_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma cubicOverlapStage1_eq_blocks {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ : Matrix m m ℂ) :
    cubicOverlapStage1 ρ₁ ρ₂ =
      ((2 : ℂ)⁻¹ • Matrix.single false false 1) ⊗ₖ (ρ₁ ⊗ₖ ρ₂).partialTraceRight +
      ((2 : ℂ)⁻¹ • Matrix.single false true 1) ⊗ₖ (ρ₁ * ρ₂) +
      ((2 : ℂ)⁻¹ • Matrix.single true false 1) ⊗ₖ (ρ₂ * ρ₁) +
      ((2 : ℂ)⁻¹ • Matrix.single true true 1) ⊗ₖ
        (swapMatrix m ℂ * (ρ₁ ⊗ₖ ρ₂) * swapMatrix m ℂ).partialTraceRight := by
  have h00 : proj0Bool * ancillaPlusState * proj0Bool =
    (2 : ℂ)⁻¹ • Matrix.single false false 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have h01 : proj0Bool * ancillaPlusState * proj1Bool = (2 : ℂ)⁻¹ • Matrix.single false true 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have h10 : proj1Bool * ancillaPlusState * proj0Bool = (2 : ℂ)⁻¹ • Matrix.single true false 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have h11 : proj1Bool * ancillaPlusState * proj1Bool = (2 : ℂ)⁻¹ • Matrix.single true true 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hcs_conj :
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ =
        controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) := by
    rw [controlledGate_conjTranspose, conjTranspose_swapMatrix]
  have hexpand :
      controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
          (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
          (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ =
        ((2 : ℂ)⁻¹ • Matrix.single false false 1) ⊗ₖ (ρ₁ ⊗ₖ ρ₂) +
        ((2 : ℂ)⁻¹ • Matrix.single false true 1) ⊗ₖ ((ρ₁ ⊗ₖ ρ₂) * swapMatrix m ℂ) +
        ((2 : ℂ)⁻¹ • Matrix.single true false 1) ⊗ₖ (swapMatrix m ℂ * (ρ₁ ⊗ₖ ρ₂)) +
        ((2 : ℂ)⁻¹ • Matrix.single true true 1) ⊗ₖ
          (swapMatrix m ℂ * (ρ₁ ⊗ₖ ρ₂) * swapMatrix m ℂ) := by
    rw [hcs_conj, controlledGate_true_eq]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      h00, h01, h10, h11]
    abel
  have hpt_add : ∀ X Y : Matrix ((Bool × m) × m) ((Bool × m) × m) ℂ,
      (X + Y).partialTraceRight = X.partialTraceRight + Y.partialTraceRight := fun X Y ↦ by
    ext i j; simp [Matrix.partialTraceRight_apply, Finset.sum_add_distrib]
  rw [cubicOverlapStage1_def, hexpand]
  simp only [Matrix.submatrix_add, Pi.add_apply, hpt_add, partialTraceRight_submatrix_prodAssoc,
    partialTraceRight_kronecker_mul_swap, partialTraceRight_swap_mul_kronecker]

private lemma heisenberg_cubicOverlap_observable {m : Type*} [Fintype m] [DecidableEq m] :
    (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ *
        ((hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))ᴴ *
          (pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) *
          (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))) *
        controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) =
      pauliXBool ⊗ₖ swapMatrix m ℂ := by
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hHZH : hadamardBoolᴴ * pauliZBool * hadamardBool = pauliXBool := by
    rw [hadamardBool_isHermitian.eq]
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, hinv] <;> norm_num
  have hstage2 :
      (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))ᴴ *
          (pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) *
          (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) =
        pauliXBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hHZH]
  have hp00 : proj0Bool * pauliXBool * proj0Bool = 0 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hp01 : proj0Bool * pauliXBool * proj1Bool = Matrix.single false true 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hp10 : proj1Bool * pauliXBool * proj0Bool = Matrix.single true false 1 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hp11 : proj1Bool * pauliXBool * proj1Bool = 0 := by
    ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hx_eq : Matrix.single true false (1 : ℂ) + Matrix.single false true 1 = pauliXBool := by
    ext i j; cases i <;> cases j <;> simp
  have hcs_conj :
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ =
        controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) := by
    rw [controlledGate_conjTranspose, conjTranspose_swapMatrix]
  rw [hstage2, hcs_conj, controlledGate_true_eq]
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hp00, hp01, hp10, hp11, Matrix.zero_kronecker, zero_add, add_zero, ← add_kronecker]
  rw [add_comm (Matrix.single false true (1 : ℂ)), hx_eq]

/-- **Qubit-Efficient Cubic Overlap Theorem**: measuring `pauliZBool ⊗ₖ 1` at the output of the
two-stage controlled-SWAP and mid-circuit reset circuit on inputs `ρ₁, ρ₂, ρ₃` yields
`(1 / 2) * (Tr(ρ₁ ρ₂ ρ₃) + Tr(ρ₂ ρ₁ ρ₃))`. -/
theorem cubicOverlapCircuit_expectation_eq {m : Type*} [Fintype m] [DecidableEq m]
    (ρ₁ ρ₂ ρ₃ : Matrix m m ℂ) :
    (cubicOverlapFinalState ρ₁ ρ₂ ρ₃ *
        (pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))).trace =
      (2 : ℂ)⁻¹ * ((ρ₁ * ρ₂ * ρ₃).trace + (ρ₂ * ρ₁ * ρ₃).trace) := by
  let H1 := hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)
  let CS := controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ)
  let Z1 := pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)
  let PR := (cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃).submatrix
    (Equiv.prodAssoc Bool m m).symm (Equiv.prodAssoc Bool m m).symm
  have htr : (cubicOverlapFinalState ρ₁ ρ₂ ρ₃ * Z1).trace =
      (PR * (CSᴴ * (H1ᴴ * Z1 * H1) * CS)).trace := by
    change ((H1 * (CS * PR * CSᴴ) * H1ᴴ) * Z1).trace = _
    calc ((H1 * (CS * PR * CSᴴ) * H1ᴴ) * Z1).trace
        = ((CS * PR * CSᴴ) * (H1ᴴ * Z1 * H1)).trace := by
            simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm H1]
            simp only [Matrix.mul_assoc]
      _ = (PR * (CSᴴ * (H1ᴴ * Z1 * H1) * CS)).trace := by
            simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm CS]
            simp only [Matrix.mul_assoc]
  have hassoc : ∀ (A : Matrix Bool Bool ℂ) (M : Matrix m m ℂ),
      ((A ⊗ₖ M) ⊗ₖ ρ₃).submatrix
          (Equiv.prodAssoc Bool m m).symm (Equiv.prodAssoc Bool m m).symm =
        A ⊗ₖ (M ⊗ₖ ρ₃) := fun A M ↦ by
    ext ⟨a, x, y⟩ ⟨b, u, v⟩; simp [mul_assoc]
  have hterm : ∀ (A : Matrix Bool Bool ℂ) (M : Matrix m m ℂ),
      ((A ⊗ₖ (M ⊗ₖ ρ₃)) * (pauliXBool ⊗ₖ swapMatrix m ℂ)).trace =
        (A * pauliXBool).trace * (M * ρ₃).trace := fun A M ↦ by
    rw [← mul_kronecker_mul, Matrix.trace_kronecker, trace_kronecker_mul_swapMatrix]
  have ht00 : (((2 : ℂ)⁻¹ • Matrix.single false false (1 : ℂ)) * pauliXBool).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  have ht01 : (((2 : ℂ)⁻¹ • Matrix.single false true (1 : ℂ)) * pauliXBool).trace = (2 : ℂ)⁻¹ := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  have ht10 : (((2 : ℂ)⁻¹ • Matrix.single true false (1 : ℂ)) * pauliXBool).trace = (2 : ℂ)⁻¹ := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  have ht11 : (((2 : ℂ)⁻¹ • Matrix.single true true (1 : ℂ)) * pauliXBool).trace = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  rw [htr, heisenberg_cubicOverlap_observable]
  dsimp only [PR]
  rw [cubicOverlapStage1_eq_blocks]
  simp only [add_kronecker, Matrix.submatrix_add, Pi.add_apply, hassoc, add_mul, Matrix.trace_add,
    hterm, ht00, ht01, ht10, ht11, zero_mul, zero_add, add_zero, mul_add]

/-- Specialization of the qubit-efficient controlled-SWAP + reset circuit to three identical copies
`ρ₁ = ρ₂ = ρ₃ = ρ`, yielding exact cubic overlap `(ρ ^ 3).trace`. -/
theorem cubicOverlapCircuit_self_expectation_eq {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) :
    (cubicOverlapFinalState ρ ρ ρ *
        (pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))).trace = (ρ ^ 3).trace := by
  rw [cubicOverlapCircuit_expectation_eq, pow_succ', sq, Matrix.mul_assoc]; ring

/-- Real-part specialization of the qubit-efficient cubic overlap circuit for `ρ₁ = ρ₂ = ρ₃ = ρ`. -/
theorem cubicOverlapCircuit_re_expectation_eq {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) :
    RCLike.re (cubicOverlapFinalState ρ ρ ρ *
        (pauliZBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))).trace =
      RCLike.re (ρ ^ 3).trace := by
  rw [cubicOverlapCircuit_self_expectation_eq]

/-- When `ρ₁` and `ρ₂` are density matrices, the Stage-1 post-reset reduced state
`cubicOverlapStage1 ρ₁ ρ₂` is a valid density matrix. -/
theorem isDensityMatrix_cubicOverlapStage1 {m : Type*} [Fintype m] [DecidableEq m]
    {ρ₁ ρ₂ : Matrix m m ℂ} (h₁ : ρ₁.IsDensityMatrix) (h₂ : ρ₂.IsDensityMatrix) :
    (cubicOverlapStage1 ρ₁ ρ₂).IsDensityMatrix := by
  have h12 : (ρ₁ ⊗ₖ ρ₂).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨h₁.posSemidef.kronecker h₂.posSemidef,
      by rw [Matrix.trace_kronecker, h₁.trace, h₂.trace, mul_one]⟩
  have hinit : (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨isDensityMatrix_ancillaPlusState.posSemidef.kronecker h12.posSemidef,
      by rw [Matrix.trace_kronecker, isDensityMatrix_ancillaPlusState.trace, h12.trace, mul_one]⟩
  have hcs_iso :
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ *
          controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (controlledGate_mem_unitaryGroup _ swapMatrix_mem_unitaryGroup)
  have hconj := hinit.conj_of_conjTranspose_mul_self hcs_iso
  let e := Equiv.prodAssoc Bool m m
  have hsub_psd :
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
          (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
          (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ).submatrix
        e e |>.PosSemidef := hconj.posSemidef.submatrix e
  have hsub_tr :
      ((controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
          (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
          (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ).submatrix
        e e).trace = 1 :=
    (Equiv.sum_comp e fun x ↦
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) *
        (ancillaPlusState ⊗ₖ (ρ₁ ⊗ₖ ρ₂)) *
        (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ) x x).trans hconj.trace
  rw [cubicOverlapStage1_def, Matrix.isDensityMatrix_iff]
  exact ⟨hsub_psd.partialTraceRight, (Matrix.trace_partialTraceRight _).trans hsub_tr⟩

/-- When `ρ₁, ρ₂, ρ₃` are density matrices, the final output state
`cubicOverlapFinalState ρ₁ ρ₂ ρ₃` is a valid density matrix. -/
theorem isDensityMatrix_cubicOverlapFinalState {m : Type*} [Fintype m] [DecidableEq m]
    {ρ₁ ρ₂ ρ₃ : Matrix m m ℂ} (h₁ : ρ₁.IsDensityMatrix) (h₂ : ρ₂.IsDensityMatrix)
    (h₃ : ρ₃.IsDensityMatrix) :
    (cubicOverlapFinalState ρ₁ ρ₂ ρ₃).IsDensityMatrix := by
  have hs1 := isDensityMatrix_cubicOverlapStage1 h₁ h₂
  have hkr : (cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨hs1.posSemidef.kronecker h₃.posSemidef,
      by rw [Matrix.trace_kronecker, hs1.trace, h₃.trace, mul_one]⟩
  let e := (Equiv.prodAssoc Bool m m).symm
  have hsub : ((cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃).submatrix e e).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hkr.posSemidef.submatrix e, ?_⟩
    exact (Equiv.sum_comp e fun x ↦ (cubicOverlapStage1 ρ₁ ρ₂ ⊗ₖ ρ₃) x x).trans hkr.trace
  have hcs_iso :
      (controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ))ᴴ *
          controlledGate (fun b : Bool ↦ b = true) (swapMatrix m ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (controlledGate_mem_unitaryGroup _ swapMatrix_mem_unitaryGroup)
  have hH1_iso : (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ))ᴴ *
      (hadamardBool ⊗ₖ (1 : Matrix (m × m) (m × m) ℂ)) = 1 := by
    rw [conjTranspose_kronecker, hadamardBool_isHermitian.eq, conjTranspose_one,
      ← mul_kronecker_mul, hadamardBool_mul_self, Matrix.mul_one, one_kronecker_one]
  exact (hsub.conj_of_conjTranspose_mul_self hcs_iso).conj_of_conjTranspose_mul_self hH1_iso

end QubitEfficientCubicOverlap

/-! ### Section 4: Tripartite Cyclic Shift and Higher-Order Overlap Gradient Reduction -/

section HigherOrderGradient

/-- Tripartite swap operator `S₁ = SWAP₁₂ ⊗ I₃` on `(m × m) × m`. -/
def tripartiteSwap12 (m R : Type*) [DecidableEq m] [Semiring R] :
    Matrix ((m × m) × m) ((m × m) × m) R :=
  swapMatrix m R ⊗ₖ (1 : Matrix m m R)

theorem tripartiteSwap12_def (m R : Type*) [DecidableEq m] [Semiring R] :
    tripartiteSwap12 m R = swapMatrix m R ⊗ₖ (1 : Matrix m m R) := by rfl

/-- Tripartite swap operator `S₂ = I₁ ⊗ SWAP₂₃` reindexed onto `(m × m) × m`. -/
def tripartiteSwap23 (m R : Type*) [DecidableEq m] [Semiring R] :
    Matrix ((m × m) × m) ((m × m) × m) R :=
  ((1 : Matrix m m R) ⊗ₖ swapMatrix m R).submatrix (Equiv.prodAssoc m m m) (Equiv.prodAssoc m m m)

theorem tripartiteSwap23_def (m R : Type*) [DecidableEq m] [Semiring R] :
    tripartiteSwap23 m R =
      ((1 : Matrix m m R) ⊗ₖ swapMatrix m R).submatrix
        (Equiv.prodAssoc m m m) (Equiv.prodAssoc m m m) := by rfl

private lemma mul_tripartiteSwap12 {m p R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (M : Matrix p ((m × m) × m) R) :
    M * tripartiteSwap12 m R = M.submatrix id (fun x ↦ ((x.1.2, x.1.1), x.2)) := by
  ext u ⟨⟨i, j⟩, k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, tripartiteSwap12_def, kroneckerMap_apply,
    swapMatrix_apply, Matrix.one_apply, submatrix_apply, id_eq, mul_ite, mul_one, mul_zero,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma mul_tripartiteSwap23 {m p R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (M : Matrix p ((m × m) × m) R) :
    M * tripartiteSwap23 m R = M.submatrix id (fun x ↦ ((x.1.1, x.2), x.1.2)) := by
  ext u ⟨⟨i, j⟩, k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, tripartiteSwap23_def, submatrix_apply,
    Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply, swapMatrix_apply, id_eq,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Tripartite cyclic shift identity: `Tr((ρ₁ ⊗ ρ₂ ⊗ ρ₃) * (S₁ * S₂)) = Tr(ρ₁ * ρ₃ * ρ₂)`. -/
theorem trace_kronecker3_mul_tripartiteSwap {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (ρ₁ ρ₂ ρ₃ : Matrix m m R) :
    (((ρ₁ ⊗ₖ ρ₂) ⊗ₖ ρ₃) * (tripartiteSwap12 m R * tripartiteSwap23 m R)).trace =
      (ρ₁ * ρ₃ * ρ₂).trace := by
  rw [← Matrix.mul_assoc, mul_tripartiteSwap12, mul_tripartiteSwap23, Matrix.trace]
  simp only [diag_apply, submatrix_apply, id_eq, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Matrix.trace]
  simp only [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Cubic state overlap identity: `Tr((ρ ⊗ ρ ⊗ ρ) * (S₁ * S₂)) = Tr(ρ^3)`. -/
theorem trace_kronecker3_self_mul_tripartiteSwap {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (ρ : Matrix m m R) :
    (((ρ ⊗ₖ ρ) ⊗ₖ ρ) * (tripartiteSwap12 m R * tripartiteSwap23 m R)).trace = (ρ ^ 3).trace := by
  rw [trace_kronecker3_mul_tripartiteSwap, pow_succ', sq, Matrix.mul_assoc]

/-- First tripartite conjugation relation for Hermitian operators `ρ₁, ρ₂, ρ₃`:
`Tr((ρ₁ ⊗ ρ₂ ⊗ ρ₃) * (S₁ * S₂)) = star (Tr((ρ₂ ⊗ ρ₁ ⊗ ρ₃) * (S₁ * S₂)))`. -/
theorem trace_kronecker3_tripartiteSwap_eq_star_swap12 {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ₁ ρ₂ ρ₃ : Matrix m m 𝕜} (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian)
    (h₃ : ρ₃.IsHermitian) :
    (((ρ₁ ⊗ₖ ρ₂) ⊗ₖ ρ₃) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace =
      star ((((ρ₂ ⊗ₖ ρ₁) ⊗ₖ ρ₃) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace) := by
  rw [trace_kronecker3_mul_tripartiteSwap, trace_kronecker3_mul_tripartiteSwap,
    ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, h₁.eq, h₂.eq, h₃.eq,
    Matrix.mul_assoc]

/-- Second tripartite conjugation relation for Hermitian operators `ρ₁, ρ₂, ρ₃`:
`Tr((ρ₁ ⊗ ρ₂ ⊗ ρ₃) * (S₁ * S₂)) = star (Tr((ρ₃ ⊗ ρ₂ ⊗ ρ₁) * (S₁ * S₂)))`. -/
theorem trace_kronecker3_tripartiteSwap_eq_star_swap13 {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ₁ ρ₂ ρ₃ : Matrix m m 𝕜} (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian)
    (h₃ : ρ₃.IsHermitian) :
    (((ρ₁ ⊗ₖ ρ₂) ⊗ₖ ρ₃) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace =
      star ((((ρ₃ ⊗ₖ ρ₂) ⊗ₖ ρ₁) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace) := by
  rw [trace_kronecker3_mul_tripartiteSwap, trace_kronecker3_mul_tripartiteSwap,
    ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, h₁.eq, h₂.eq, h₃.eq]
  exact (Matrix.trace_mul_comm ρ₂ (ρ₁ * ρ₃)).symm.trans (by rw [← Matrix.mul_assoc])

/-- Entrywise characterization of `HasDerivAt` for matrix-valued curves. -/
theorem hasDerivAt_matrix_iff {m n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {M : ℝ → Matrix m n 𝕜} {M' : Matrix m n 𝕜} {t₀ : ℝ} :
    HasDerivAt M M' t₀ ↔ ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  cases nonempty_fintype n
  exact hasDerivAt_pi.trans (forall_congr' fun _ ↦ hasDerivAt_pi)

/-- Product rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_mul {l m n 𝕜 : Type*} [Fintype m] [Finite n]
    [RCLike 𝕜] {M : ℝ → Matrix l m 𝕜} {M' : Matrix l m 𝕜}
    {N : ℝ → Matrix m n 𝕜} {N' : Matrix m n 𝕜}
    {t₀ : ℝ} (hM : HasDerivAt M M' t₀) (hN : HasDerivAt N N' t₀) :
    HasDerivAt (fun t ↦ M t * N t) (M' * N t₀ + M t₀ * N') t₀ := by
  rw [hasDerivAt_matrix_iff] at hM hN ⊢
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM i k).mul (hN k j)

/-- Right-constant multiplication rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_mul_const {l m n 𝕜 : Type*} [Fintype m] [Finite n]
    [RCLike 𝕜] {M : ℝ → Matrix l m 𝕜} {M' : Matrix l m 𝕜} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) (B : Matrix m n 𝕜) :
    HasDerivAt (fun t ↦ M t * B) (M' * B) t₀ := by
  have hc : HasDerivAt (fun _ : ℝ ↦ B) 0 t₀ :=
    hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const t₀ (B i j)
  simpa using hasDerivAt_matrix_mul hM hc

/-- Left-constant multiplication rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_const_mul {l m n 𝕜 : Type*} [Fintype m] [Finite n]
    [RCLike 𝕜] (A : Matrix l m 𝕜) {N : ℝ → Matrix m n 𝕜} {N' : Matrix m n 𝕜} {t₀ : ℝ}
    (hN : HasDerivAt N N' t₀) :
    HasDerivAt (fun t ↦ A * N t) (A * N') t₀ := by
  have hc : HasDerivAt (fun _ : ℝ ↦ A) 0 t₀ :=
    hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const t₀ (A i j)
  simpa using hasDerivAt_matrix_mul hc hN

/-- Conjugate-transpose derivative rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_conjTranspose {m n 𝕜 : Type*} [Finite m] [Finite n] [RCLike 𝕜]
    {M : ℝ → Matrix m n 𝕜} {M' : Matrix m n 𝕜} {t₀ : ℝ} (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ (M t)ᴴ) M'ᴴ t₀ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_iff.mp hM j i).star

/-- Trace derivative rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_trace {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    {M : ℝ → Matrix m m 𝕜} {M' : Matrix m m 𝕜} {t₀ : ℝ} (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ (M t).trace) M'.trace t₀ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_matrix_iff.mp hM) i i

/-- Real-part trace derivative rule for matrix-valued curves. -/
theorem hasDerivAt_matrix_re_trace {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    {M : ℝ → Matrix m m 𝕜} {M' : Matrix m m 𝕜} {t₀ : ℝ} (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ RCLike.re (M t).trace) (RCLike.re M'.trace) t₀ :=
  (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_matrix_trace hM)

/-- Left partial-trace derivative rule for bipartite matrix-valued curves. -/
theorem hasDerivAt_matrix_partialTraceLeft {m n 𝕜 : Type*} [Fintype m] [Finite n] [RCLike 𝕜]
    {M : ℝ → Matrix (m × n) (m × n) 𝕜} {M' : Matrix (m × n) (m × n) 𝕜} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ (M t).partialTraceLeft) M'.partialTraceLeft t₀ := by
  rw [hasDerivAt_matrix_iff] at hM ⊢
  intro i j
  simp only [Matrix.partialTraceLeft_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ hM (k, i) (k, j)

/-- First-register derivative of the tripartite cyclic shift overlap. -/
theorem hasDerivAt_trace_kronecker3_first {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]
    {ρ : ℝ → Matrix m m 𝕜} {ρ' : Matrix m m 𝕜} {θ : ℝ} (hρ : HasDerivAt ρ ρ' θ)
    (σ₂ σ₃ : Matrix m m 𝕜) :
    HasDerivAt
      (fun t ↦ (((ρ t ⊗ₖ σ₂) ⊗ₖ σ₃) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace)
      ((((ρ' ⊗ₖ σ₂) ⊗ₖ σ₃) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace) θ := by
  have heq : (fun t ↦ (((ρ t ⊗ₖ σ₂) ⊗ₖ σ₃) *
      (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace) =
      fun t ↦ (ρ t * (σ₃ * σ₂)).trace := by
    funext t; rw [trace_kronecker3_mul_tripartiteSwap, Matrix.mul_assoc]
  rw [heq, trace_kronecker3_mul_tripartiteSwap, Matrix.mul_assoc]
  exact hasDerivAt_matrix_trace (hasDerivAt_matrix_mul_const hρ (σ₃ * σ₂))

/-- **Higher-Order Overlap Gradient Lemma**: for a differentiable matrix curve
`ρ : ℝ → Matrix m m 𝕜` with derivative `ρ'` at `θ`, the derivative of `t ↦ Tr(ρ(t)^3)` equals
three times the first-register derivative of `Tr((ρ₁ ⊗ ρ₂ ⊗ ρ₃) * (S₁ * S₂))`. -/
theorem hasDerivAt_trace_pow_three_eq_tripartiteSwap {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ : ℝ → Matrix m m 𝕜} {ρ' : Matrix m m 𝕜} {θ : ℝ} (hρ : HasDerivAt ρ ρ' θ) :
    HasDerivAt (fun t ↦ ((ρ t) ^ 3).trace)
      (3 * ((((ρ' ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace)) θ := by
  have hp3 : (fun t ↦ (ρ t) ^ 3) = fun t ↦ ρ t * ρ t * ρ t :=
    funext fun t ↦ by rw [pow_succ', sq, Matrix.mul_assoc]
  have hmul : HasDerivAt (fun t ↦ (ρ t) ^ 3)
      ((ρ' * ρ θ + ρ θ * ρ') * ρ θ + (ρ θ * ρ θ) * ρ') θ := by
    rw [hp3]; exact hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hρ hρ) hρ
  refine (hasDerivAt_matrix_trace hmul).congr_deriv ?_
  rw [trace_kronecker3_mul_tripartiteSwap, add_mul, Matrix.trace_add, Matrix.trace_add]
  have h2 : (ρ θ * ρ' * ρ θ).trace = (ρ' * ρ θ * ρ θ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h3 : (ρ θ * ρ θ * ρ').trace = (ρ' * ρ θ * ρ θ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h2, h3]; ring

/-- `deriv` form of the higher-order overlap gradient reduction for complex matrix traces. -/
theorem deriv_trace_pow_three_eq_tripartiteSwap {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ : ℝ → Matrix m m 𝕜} {ρ' : Matrix m m 𝕜} {θ : ℝ} (hρ : HasDerivAt ρ ρ' θ) :
    deriv (fun t ↦ ((ρ t) ^ 3).trace) θ =
      3 * deriv (fun t ↦
        (((ρ t ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace) θ := by
  rw [(hasDerivAt_trace_pow_three_eq_tripartiteSwap hρ).deriv,
    (hasDerivAt_trace_kronecker3_first hρ (ρ θ) (ρ θ)).deriv]

/-- Real-part `HasDerivAt` version of the higher-order overlap gradient reduction. -/
theorem hasDerivAt_re_trace_pow_three_eq_tripartiteSwap {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ : ℝ → Matrix m m 𝕜} {ρ' : Matrix m m 𝕜} {θ : ℝ} (hρ : HasDerivAt ρ ρ' θ) :
    HasDerivAt (fun t ↦ RCLike.re ((ρ t) ^ 3).trace)
      (3 * RCLike.re
        ((((ρ' ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace)) θ := by
  have h : HasDerivAt (fun t ↦ RCLike.re ((ρ t) ^ 3).trace)
      (RCLike.re (3 * ((((ρ' ⊗ₖ ρ θ) ⊗ₖ ρ θ) *
        (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace))) θ :=
    (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_trace_pow_three_eq_tripartiteSwap hρ)
  have hcast : (3 : 𝕜) = ((3 : ℝ) : 𝕜) := by push_cast; rfl
  rwa [hcast, RCLike.re_ofReal_mul] at h

/-- Real-part `deriv` version of the higher-order overlap gradient reduction. -/
theorem deriv_re_trace_pow_three_eq_tripartiteSwap {m 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {ρ : ℝ → Matrix m m 𝕜} {ρ' : Matrix m m 𝕜} {θ : ℝ} (hρ : HasDerivAt ρ ρ' θ) :
    deriv (fun t ↦ RCLike.re ((ρ t) ^ 3).trace) θ =
      3 * deriv (fun t ↦ RCLike.re
        ((((ρ t ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace)) θ := by
  have hfirst : HasDerivAt
      (fun t ↦ RCLike.re
        ((((ρ t ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace))
      (RCLike.re
        ((((ρ' ⊗ₖ ρ θ) ⊗ₖ ρ θ) * (tripartiteSwap12 m 𝕜 * tripartiteSwap23 m 𝕜)).trace)) θ :=
    (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_trace_kronecker3_first hρ (ρ θ) (ρ θ))
  rw [(hasDerivAt_re_trace_pow_three_eq_tripartiteSwap hρ).deriv, hfirst.deriv]

end HigherOrderGradient

end Papers.arxiv_2005_08797
