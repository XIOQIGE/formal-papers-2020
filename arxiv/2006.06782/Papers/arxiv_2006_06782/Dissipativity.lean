/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2006_06782.ConvexConjugate
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dissipativity Theory, Integral Quadratic Constraints, and Robust Momentum Algebra

Coordinate-free formalization of linear discrete-time dissipativity theory, sector and
tilted-suboptimality integral quadratic constraints (IQCs), and the exact algebraic linear matrix
equality of the Robust Momentum Method (RMM) on real inner product spaces.

## Main declarations

* **Sector IQC**: `sectorIQC`, `sectorIQC_def`,
  `sectorIQC_apply`, `sectorIQC_eq_two_mul_inner`,
  `sectorIQC_nonpos`, and `exists_nontrivial_sectorIQC_neg_zero_pos`.
* **Discrete-time quadratic dissipativity**: `quadraticStorage`,
  `quadraticSupply`, `quadraticStorage_add_sub_mul_eq`,
  `quadraticStorage_sub_le_of_lmi`,
  `quadraticStorage_sub_le_quadraticSupply_of_block_lmi`,
  `quadraticStorage_le_mul_of_supply_nonpos`,
  `quadraticStorage_nonneg_and_le_pow_mul_of_supply_nonpos`,
  `mul_integral_quadraticStorage_le_of_weighted_lmi`, and
  `mul_integral_quadraticStorage_le_of_weighted_block_lmi`.
* **Tilted suboptimality and two-point IQC (`Lemma 8.1`)**: `tiltedSubopt`,
  `iqcResidual`, `iqcResidual_nonneg`,
  `iqc_pointwise_lower_bound`, `iqc_two_point_lower_bound`, and
  `exists_nontrivial_iqcResidual_pos_and_neg`.
* **Robust Momentum Method (RMM) parameters and linear matrix equality**: `rmmEta`,
  `rmmBeta`, `rmmAlpha`, `rmmLambda`, `rmmNu`,
  `rmmState`, `rmmLambda_mul_eta_div_sq`, `rmmState_step`,
  `rmmState_eq_sub_of_eq_sub`, `rmm_diff_identity`,
  `rmm_one_step_lme`, `rmm_two_step_lme`, and `rmm_trajectory_lme`.

## Source correspondence

From `main.tex` (arXiv:2006.06782v4):

* Section 3.2 (`Theorem 3.2` and RMM parameters):
  `rmmEta`, `rmmBeta`, `rmmAlpha`, `rmmLambda`, `rmmNu`, `rmmState`.
* Section 2 and Section 8 (dissipativity framework and `Lemma 8.1`):
  `sectorIQC`, `sectorIQC_eq_two_mul_inner`, `sectorIQC_nonpos`,
  `quadraticStorage`, `quadraticSupply`, `quadraticStorage_add_sub_mul_eq`,
  `quadraticStorage_sub_le_of_lmi`, `quadraticStorage_sub_le_quadraticSupply_of_block_lmi`,
  `quadraticStorage_le_mul_of_supply_nonpos`,
  `quadraticStorage_nonneg_and_le_pow_mul_of_supply_nonpos`,
  `mul_integral_quadraticStorage_le_of_weighted_lmi`,
  `mul_integral_quadraticStorage_le_of_weighted_block_lmi`,
  `tiltedSubopt`, `iqcResidual`, `iqcResidual_nonneg`,
  `iqc_pointwise_lower_bound`, `iqc_two_point_lower_bound`.
* Section 8 (RMM matrix identity, eq. (8.5)):
  `rmmLambda_mul_eta_div_sq`, `rmmState_eq_sub_of_eq_sub`, `rmm_diff_identity`,
  `rmm_one_step_lme`, `rmm_two_step_lme`, `rmm_trajectory_lme`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2006_06782

/-! ### Section 1: Sector Integral Quadratic Constraint -/

section SectorIQC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic sector IQC form around an equilibrium point `x_star` with sector slopes `[m, L]`:
`2 * m * L * ‖x - x_star‖ ^ 2 - 2 * (m + L) * ⟪x - x_star, gx⟫_ℝ + 2 * ‖gx‖ ^ 2`. -/
def sectorIQC (m L : ℝ) (x_star x gx : E) : ℝ :=
  2 * m * L * ‖x - x_star‖ ^ 2 - 2 * (m + L) * ⟪x - x_star, gx⟫_ℝ + 2 * ‖gx‖ ^ 2

theorem sectorIQC_def (m L : ℝ) :
    sectorIQC m L = fun (x_star x gx : E) ↦
      2 * m * L * ‖x - x_star‖ ^ 2 - 2 * (m + L) * ⟪x - x_star, gx⟫_ℝ + 2 * ‖gx‖ ^ 2 := rfl
@[simp, grind =] theorem sectorIQC_apply (m L : ℝ) (x_star x gx : E) :
    sectorIQC m L x_star x gx =
      2 * m * L * ‖x - x_star‖ ^ 2 - 2 * (m + L) * ⟪x - x_star, gx⟫_ℝ + 2 * ‖gx‖ ^ 2 := rfl

/-- Exact inner-product factorization of `sectorIQC`:
`sectorIQC m L x_star x gx = 2 * ⟪gx - m • (x - x_star), gx - L • (x - x_star)⟫_ℝ`. -/
theorem sectorIQC_eq_two_mul_inner (m L : ℝ) (x_star x gx : E) :
    sectorIQC m L x_star x gx =
      2 * ⟪gx - m • (x - x_star), gx - L • (x - x_star)⟫_ℝ := by
  have hrhs : ⟪gx - m • (x - x_star), gx - L • (x - x_star)⟫_ℝ =
      ‖gx‖ ^ 2 - (m + L) * ⟪x - x_star, gx⟫_ℝ + m * L * ‖x - x_star‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (x - x_star) gx]
    ring
  rw [sectorIQC_apply, hrhs]; ring

/-- **Sector IQC inequality for strongly convex `L`-smooth functions:** if `f : E → ℝ` is
`m`-strongly convex on `Set.univ` with `L`-Lipschitz gradient `g`, `0 < m`, `m ≤ L`, and
`g x_star = 0`, then `sectorIQC m L x_star x (g x) ≤ 0` for every `x : E`. -/
theorem sectorIQC_nonpos {m L : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hm : 0 < m) (hmL : m ≤ L) (hstar : g x_star = 0) (x : E) :
    sectorIQC m L x_star x (g x) ≤ 0 := by
  have hL : 0 < L := hm.trans_le hmL
  have hsum : 0 < m + L := add_pos hm hL
  have hnest :=
    nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hm hL hf hsmooth x x_star
  rw [hstar, sub_zero, real_inner_comm (x - x_star) (g x)] at hnest
  have hmul := mul_le_mul_of_nonneg_left hnest (mul_nonneg zero_le_two hsum.le)
  have hlhs : 2 * (m + L) * (m * L / (m + L) * ‖x - x_star‖ ^ 2 + 1 / (m + L) * ‖g x‖ ^ 2) =
      2 * m * L * ‖x - x_star‖ ^ 2 + 2 * ‖g x‖ ^ 2 := by
    have hne : m + L ≠ 0 := hsum.ne'; field_simp
  rw [hlhs] at hmul; rw [sectorIQC_apply]; linarith

end SectorIQC

/-! ### Section 2: Discrete-Time Quadratic Dissipativity (Deterministic and Stochastic) -/

section QuadraticStorage

variable {E_ξ : Type*} [NormedAddCommGroup E_ξ] [InnerProductSpace ℝ E_ξ]

/-- Quadratic storage functional `V(ξ) = ⟪ξ, P ξ⟫_ℝ` associated with a continuous linear operator
`P : E_ξ →L[ℝ] E_ξ` on a real inner product space. -/
def quadraticStorage (P : E_ξ →L[ℝ] E_ξ) (ξ : E_ξ) : ℝ := ⟪ξ, P ξ⟫_ℝ

theorem quadraticStorage_def (P : E_ξ →L[ℝ] E_ξ) : quadraticStorage P = fun ξ ↦ ⟪ξ, P ξ⟫_ℝ := rfl
@[simp, grind =] theorem quadraticStorage_apply (P : E_ξ →L[ℝ] E_ξ) (ξ : E_ξ) :
    quadraticStorage P ξ = ⟪ξ, P ξ⟫_ℝ := rfl
/-- `quadraticStorage` vanishes at `0`. -/
@[grind =] theorem quadraticStorage_zero (P : E_ξ →L[ℝ] E_ξ) : quadraticStorage P 0 = 0 := by
  simp

/-- Nonnegativity of `quadraticStorage` for a positive-semidefinite operator `P`. -/
theorem quadraticStorage_nonneg {P : E_ξ →L[ℝ] E_ξ} (hP : ∀ ξ, 0 ≤ ⟪ξ, P ξ⟫_ℝ) (ξ : E_ξ) :
    0 ≤ quadraticStorage P ξ := hP ξ

end QuadraticStorage

section Dissipativity

variable {E_ξ E_ω : Type*} [NormedAddCommGroup E_ξ] [InnerProductSpace ℝ E_ξ]
  [NormedAddCommGroup E_ω] [InnerProductSpace ℝ E_ω]

/-- Block quadratic supply rate
`S(ξ, ω) = ⟪ξ, X_ξξ ξ⟫_ℝ + 2 * ⟪ξ, X_ξω ω⟫_ℝ + ⟪ω, X_ωω ω⟫_ℝ` on `E_ξ × E_ω`. -/
def quadraticSupply (X_ξξ : E_ξ →L[ℝ] E_ξ) (X_ξω : E_ω →L[ℝ] E_ξ)
    (X_ωω : E_ω →L[ℝ] E_ω) (ξ : E_ξ) (ω : E_ω) : ℝ :=
  ⟪ξ, X_ξξ ξ⟫_ℝ + 2 * ⟪ξ, X_ξω ω⟫_ℝ + ⟪ω, X_ωω ω⟫_ℝ

theorem quadraticSupply_def (X_ξξ : E_ξ →L[ℝ] E_ξ) (X_ξω : E_ω →L[ℝ] E_ξ) (X_ωω : E_ω →L[ℝ] E_ω) :
    quadraticSupply X_ξξ X_ξω X_ωω =
      fun ξ ω ↦ ⟪ξ, X_ξξ ξ⟫_ℝ + 2 * ⟪ξ, X_ξω ω⟫_ℝ + ⟪ω, X_ωω ω⟫_ℝ := rfl
@[simp, grind =] theorem quadraticSupply_apply (X_ξξ : E_ξ →L[ℝ] E_ξ) (X_ξω : E_ω →L[ℝ] E_ξ)
    (X_ωω : E_ω →L[ℝ] E_ω) (ξ : E_ξ) (ω : E_ω) : quadraticSupply X_ξξ X_ξω X_ωω ξ ω =
      ⟪ξ, X_ξξ ξ⟫_ℝ + 2 * ⟪ξ, X_ξω ω⟫_ℝ + ⟪ω, X_ωω ω⟫_ℝ := rfl
/-- `quadraticSupply` vanishes at `(0, 0)`. -/
@[grind =] theorem quadraticSupply_zero (X_ξξ : E_ξ →L[ℝ] E_ξ) (X_ξω : E_ω →L[ℝ] E_ξ)
    (X_ωω : E_ω →L[ℝ] E_ω) : quadraticSupply X_ξξ X_ξω X_ωω 0 0 = 0 := by simp

/-- Block quadratic expansion of `quadraticStorage P (A ξ + B ω) - ρ ^ 2 * quadraticStorage P ξ`
for a symmetric operator `P`. -/
theorem quadraticStorage_add_sub_mul_eq (A P : E_ξ →L[ℝ] E_ξ) (B : E_ω →L[ℝ] E_ξ)
    (hPsym : ∀ u v : E_ξ, ⟪u, P v⟫_ℝ = ⟪v, P u⟫_ℝ) (ρ : ℝ) (ξ : E_ξ) (ω : E_ω) :
    quadraticStorage P (A ξ + B ω) - ρ ^ 2 * quadraticStorage P ξ =
      (⟪A ξ, P (A ξ)⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ) + 2 * ⟪A ξ, P (B ω)⟫_ℝ + ⟪B ω, P (B ω)⟫_ℝ := by
  rw [quadraticStorage_apply, quadraticStorage_apply, map_add, inner_add_left, inner_add_right,
    inner_add_right, hPsym (B ω) (A ξ)]
  ring

/-- **One-step discrete-time dissipation inequality:** if the storage difference along `(A, B)` is
pointwise bounded by a supply rate `S : E_ξ → E_ω → ℝ`, then every trajectory step
`ξ (k + 1) = A (ξ k) + B (ω k)` satisfies
`quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤ S (ξ k) (ω k)`. -/
theorem quadraticStorage_sub_le_of_lmi {A P : E_ξ →L[ℝ] E_ξ} {B : E_ω →L[ℝ] E_ξ}
    {S : E_ξ → E_ω → ℝ} {ρ : ℝ}
    (hlmi : ∀ x u, quadraticStorage P (A x + B u) - ρ ^ 2 * quadraticStorage P x ≤ S x u)
    {ξ : ℕ → E_ξ} {ω : ℕ → E_ω} {k : ℕ} (hstep : ξ (k + 1) = A (ξ k) + B (ω k)) :
    quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤ S (ξ k) (ω k) := by
  rw [hstep]; exact hlmi (ξ k) (ω k)

/-- **Block-LMI discrete-time dissipation inequality:** for symmetric `P : E_ξ →L[ℝ] E_ξ` and
block quadratic supply `quadraticSupply X_ξξ X_ξω X_ωω`, the block quadratic form inequality
implies the trajectory dissipation bound
`quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤
  quadraticSupply X_ξξ X_ξω X_ωω (ξ k) (ω k)`. -/
theorem quadraticStorage_sub_le_quadraticSupply_of_block_lmi
    {A P X_ξξ : E_ξ →L[ℝ] E_ξ} {B X_ξω : E_ω →L[ℝ] E_ξ} {X_ωω : E_ω →L[ℝ] E_ω} {ρ : ℝ}
    (hPsym : ∀ u v : E_ξ, ⟪u, P v⟫_ℝ = ⟪v, P u⟫_ℝ)
    (hlmi : ∀ x u,
      (⟪A x, P (A x)⟫_ℝ - ρ ^ 2 * ⟪x, P x⟫_ℝ) + 2 * ⟪A x, P (B u)⟫_ℝ + ⟪B u, P (B u)⟫_ℝ ≤
        quadraticSupply X_ξξ X_ξω X_ωω x u)
    {ξ : ℕ → E_ξ} {ω : ℕ → E_ω} {k : ℕ} (hstep : ξ (k + 1) = A (ξ k) + B (ω k)) :
    quadraticStorage P (ξ (k + 1)) - ρ ^ 2 * quadraticStorage P (ξ k) ≤
      quadraticSupply X_ξξ X_ξω X_ωω (ξ k) (ω k) := by
  refine quadraticStorage_sub_le_of_lmi (fun x u ↦ ?_) hstep
  rw [quadraticStorage_add_sub_mul_eq A P B hPsym ρ x u]; exact hlmi x u

/-- **One-step Lyapunov contraction under nonpositive supply:** if the dissipation inequality holds
and `S (ξ k) (ω k) ≤ 0`, then
`quadraticStorage P (ξ (k + 1)) ≤ ρ ^ 2 * quadraticStorage P (ξ k)`. -/
theorem quadraticStorage_le_mul_of_supply_nonpos {A P : E_ξ →L[ℝ] E_ξ} {B : E_ω →L[ℝ] E_ξ}
    {S : E_ξ → E_ω → ℝ} {ρ : ℝ}
    (hlmi : ∀ x u, quadraticStorage P (A x + B u) - ρ ^ 2 * quadraticStorage P x ≤ S x u)
    {ξ : ℕ → E_ξ} {ω : ℕ → E_ω} {k : ℕ} (hstep : ξ (k + 1) = A (ξ k) + B (ω k))
    (hS : S (ξ k) (ω k) ≤ 0) :
    quadraticStorage P (ξ (k + 1)) ≤ ρ ^ 2 * quadraticStorage P (ξ k) := by
  linarith [quadraticStorage_sub_le_of_lmi hlmi hstep]

/-- **Multi-step exponential Lyapunov contraction under nonpositive supply:** for a
positive-semidefinite storage operator `P` (`∀ x, 0 ≤ ⟪x, P x⟫_ℝ`), any trajectory satisfying
`ξ (k + 1) = A (ξ k) + B (ω k)` and `S (ξ k) (ω k) ≤ 0` for all `k` obeys
`0 ≤ quadraticStorage P (ξ k)` and
`quadraticStorage P (ξ k) ≤ (ρ ^ 2) ^ k * quadraticStorage P (ξ 0)`. -/
theorem quadraticStorage_nonneg_and_le_pow_mul_of_supply_nonpos
    {A P : E_ξ →L[ℝ] E_ξ} {B : E_ω →L[ℝ] E_ξ} {S : E_ξ → E_ω → ℝ} {ρ : ℝ}
    (hP : ∀ x, 0 ≤ ⟪x, P x⟫_ℝ)
    (hlmi : ∀ x u, quadraticStorage P (A x + B u) - ρ ^ 2 * quadraticStorage P x ≤ S x u)
    {ξ : ℕ → E_ξ} {ω : ℕ → E_ω} (htraj : ∀ k, ξ (k + 1) = A (ξ k) + B (ω k))
    (hS : ∀ k, S (ξ k) (ω k) ≤ 0) (k : ℕ) :
    0 ≤ quadraticStorage P (ξ k) ∧
      quadraticStorage P (ξ k) ≤ (ρ ^ 2) ^ k * quadraticStorage P (ξ 0) := by
  refine ⟨quadraticStorage_nonneg hP (ξ k), ?_⟩
  induction k with
  | zero => simp
  | succ n ih =>
    have hstep := quadraticStorage_le_mul_of_supply_nonpos hlmi (htraj n) (hS n)
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
    rw [pow_succ']; linarith

private lemma integrable_and_integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (J : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ j ∈ J, Integrable (f j) μ) :
    Integrable (fun s ↦ ∑ j ∈ J, f j s) μ ∧
      (∫ s, (∑ j ∈ J, f j s) ∂μ) = ∑ j ∈ J, ∫ s, f j s ∂μ := by
  classical
  revert hf
  refine Finset.induction_on J (fun _ ↦ by simp) fun j t hjt ih hf ↦ ?_
  obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
  have hj : Integrable (f j) μ := hf j (Finset.mem_insert_self j t)
  simp_rw [Finset.sum_insert hjt]; exact ⟨hj.add hint, by rw [integral_add hj hint, heq]⟩

/-- **Stochastic multi-supply dissipation inequality in expectation:** if a weighted LMI
`c₀ * (quadraticStorage P (A x + B u) - ρ ^ 2 * quadraticStorage P x) ≤ ∑ j ∈ J, wt j * S j x u`
holds pointwise and the storage evaluations at `k + 1` and `k` together with each supply process
`s ↦ S j (ξ k s) (ω k s)` (`j ∈ J`) are `μ`-integrable along a random trajectory satisfying
`ξ (k + 1) s = A (ξ k s) + B (ω k s)`, then
`c₀ * ∫ s, quadraticStorage P (ξ (k + 1) s) ∂μ ≤
  ρ ^ 2 * c₀ * ∫ s, quadraticStorage P (ξ k s) ∂μ +
    ∑ j ∈ J, wt j * ∫ s, S j (ξ k s) (ω k s) ∂μ`. -/
theorem mul_integral_quadraticStorage_le_of_weighted_lmi
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : Finset ι}
    {A P : E_ξ →L[ℝ] E_ξ} {B : E_ω →L[ℝ] E_ξ} {S : ι → E_ξ → E_ω → ℝ} {c₀ ρ : ℝ} {wt : ι → ℝ}
    (hlmi : ∀ x u,
      c₀ * (quadraticStorage P (A x + B u) - ρ ^ 2 * quadraticStorage P x) ≤
        ∑ j ∈ J, wt j * S j x u)
    {ξ : ℕ → Ω → E_ξ} {ω : ℕ → Ω → E_ω} {k : ℕ} (hstep : ∀ s, ξ (k + 1) s = A (ξ k s) + B (ω k s))
    (hint_next : Integrable (fun s ↦ quadraticStorage P (ξ (k + 1) s)) μ)
    (hint_curr : Integrable (fun s ↦ quadraticStorage P (ξ k s)) μ)
    (hint_S : ∀ j ∈ J, Integrable (fun s ↦ S j (ξ k s) (ω k s)) μ) :
    c₀ * ∫ s, quadraticStorage P (ξ (k + 1) s) ∂μ ≤
      ρ ^ 2 * c₀ * ∫ s, quadraticStorage P (ξ k s) ∂μ +
        ∑ j ∈ J, wt j * ∫ s, S j (ξ k s) (ω k s) ∂μ := by
  have hint_lhs : Integrable (fun s ↦
      c₀ * (quadraticStorage P (ξ (k + 1) s) - ρ ^ 2 * quadraticStorage P (ξ k s))) μ :=
    (hint_next.sub (hint_curr.const_mul (ρ ^ 2))).const_mul c₀
  obtain ⟨hint_rhs, hrhs_sum⟩ := integrable_and_integral_finset_sum_real μ J
    (fun j s ↦ wt j * S j (ξ k s) (ω k s)) fun j hj ↦ (hint_S j hj).const_mul (wt j)
  have hmono : (∫ s,
        c₀ * (quadraticStorage P (ξ (k + 1) s) - ρ ^ 2 * quadraticStorage P (ξ k s)) ∂μ) ≤
      ∫ s, (∑ j ∈ J, wt j * S j (ξ k s) (ω k s)) ∂μ :=
    integral_mono hint_lhs hint_rhs fun s ↦ by rw [hstep s]; exact hlmi (ξ k s) (ω k s)
  have hlhs_eq : (∫ s,
        c₀ * (quadraticStorage P (ξ (k + 1) s) - ρ ^ 2 * quadraticStorage P (ξ k s)) ∂μ) =
      c₀ * ∫ s, quadraticStorage P (ξ (k + 1) s) ∂μ -
        ρ ^ 2 * c₀ * ∫ s, quadraticStorage P (ξ k s) ∂μ := by
    rw [integral_const_mul, integral_sub hint_next (hint_curr.const_mul (ρ ^ 2)),
      integral_const_mul]; ring
  have hrhs_eq : (∫ s, (∑ j ∈ J, wt j * S j (ξ k s) (ω k s)) ∂μ) =
      ∑ j ∈ J, wt j * ∫ s, S j (ξ k s) (ω k s) ∂μ := by
    rw [hrhs_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]
  linarith

/-- **Stochastic block-quadratic multi-supply dissipation inequality in expectation:**
specialization of `mul_integral_quadraticStorage_le_of_weighted_lmi` to symmetric `P` and block
quadratic supply rates `quadraticSupply (X_ξξ j) (X_ξω j) (X_ωω j)`. -/
theorem mul_integral_quadraticStorage_le_of_weighted_block_lmi
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : Finset ι}
    {A P : E_ξ →L[ℝ] E_ξ} {B : E_ω →L[ℝ] E_ξ}
    {X_ξξ : ι → E_ξ →L[ℝ] E_ξ} {X_ξω : ι → E_ω →L[ℝ] E_ξ} {X_ωω : ι → E_ω →L[ℝ] E_ω}
    {c₀ ρ : ℝ} {wt : ι → ℝ} (hPsym : ∀ u v : E_ξ, ⟪u, P v⟫_ℝ = ⟪v, P u⟫_ℝ)
    (hlmi : ∀ x u,
      c₀ * ((⟪A x, P (A x)⟫_ℝ - ρ ^ 2 * ⟪x, P x⟫_ℝ) +
        2 * ⟪A x, P (B u)⟫_ℝ + ⟪B u, P (B u)⟫_ℝ) ≤
        ∑ j ∈ J, wt j * quadraticSupply (X_ξξ j) (X_ξω j) (X_ωω j) x u)
    {ξ : ℕ → Ω → E_ξ} {ω : ℕ → Ω → E_ω} {k : ℕ} (hstep : ∀ s, ξ (k + 1) s = A (ξ k s) + B (ω k s))
    (hint_next : Integrable (fun s ↦ quadraticStorage P (ξ (k + 1) s)) μ)
    (hint_curr : Integrable (fun s ↦ quadraticStorage P (ξ k s)) μ)
    (hint_S : ∀ j ∈ J,
      Integrable (fun s ↦ quadraticSupply (X_ξξ j) (X_ξω j) (X_ωω j) (ξ k s) (ω k s)) μ) :
    c₀ * ∫ s, quadraticStorage P (ξ (k + 1) s) ∂μ ≤
      ρ ^ 2 * c₀ * ∫ s, quadraticStorage P (ξ k s) ∂μ +
        ∑ j ∈ J, wt j *
          ∫ s, quadraticSupply (X_ξξ j) (X_ξω j) (X_ωω j) (ξ k s) (ω k s) ∂μ := by
  refine mul_integral_quadraticStorage_le_of_weighted_lmi (fun x u ↦ ?_) hstep hint_next
    hint_curr hint_S
  rw [quadraticStorage_add_sub_mul_eq A P B hPsym ρ x u]; exact hlmi x u

end Dissipativity

/-! ### Section 3: Tilted Suboptimality and Repaired Cyrus–Hu–Lessard Two-Point IQC -/

section TiltedSuboptDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratically tilted suboptimality potential around `x_star`:
`g_θ(y) = f(y) - f(x_star) - (θ * m / 2) * ‖y - x_star‖ ^ 2`. -/
def tiltedSubopt (f : E → ℝ) (x_star : E) (θ m : ℝ) (y : E) : ℝ :=
  f y - f x_star - (θ * m / 2) * ‖y - x_star‖ ^ 2

theorem tiltedSubopt_def (f : E → ℝ) (x_star : E) (θ m : ℝ) :
    tiltedSubopt f x_star θ m = fun y ↦ f y - f x_star - (θ * m / 2) * ‖y - x_star‖ ^ 2 := rfl
@[simp, grind =] theorem tiltedSubopt_apply (f : E → ℝ) (x_star : E) (θ m : ℝ) (y : E) :
    tiltedSubopt f x_star θ m y = f y - f x_star - (θ * m / 2) * ‖y - x_star‖ ^ 2 := rfl
/-- `tiltedSubopt` vanishes at `x_star`. -/
@[grind =] theorem tiltedSubopt_self (f : E → ℝ) (x_star : E) (θ m : ℝ) :
    tiltedSubopt f x_star θ m x_star = 0 := by simp
end TiltedSuboptDefs

section IQCResidualDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repaired Cyrus–Hu–Lessard quadratic IQC residual potential:
`q_θ(y) = (L - θ * m) * tiltedSubopt f x_star θ m y - ‖g y - (θ * m) • (y - x_star)‖ ^ 2 / 2`. -/
def iqcResidual (f : E → ℝ) (g : E → E) (x_star : E) (θ m L : ℝ) (y : E) : ℝ :=
  (L - θ * m) * tiltedSubopt f x_star θ m y - ‖g y - (θ * m) • (y - x_star)‖ ^ 2 / 2

theorem iqcResidual_def (f : E → ℝ) (g : E → E) (x_star : E) (θ m L : ℝ) :
    iqcResidual f g x_star θ m L = fun y ↦
      (L - θ * m) * tiltedSubopt f x_star θ m y - ‖g y - (θ * m) • (y - x_star)‖ ^ 2 / 2 := rfl
@[simp, grind =] theorem iqcResidual_apply (f : E → ℝ) (g : E → E) (x_star : E) (θ m L : ℝ)
    (y : E) : iqcResidual f g x_star θ m L y =
      (L - θ * m) * tiltedSubopt f x_star θ m y - ‖g y - (θ * m) • (y - x_star)‖ ^ 2 / 2 := rfl

/-- At a stationary point `x_star` (`g x_star = 0`), `iqcResidual` vanishes. -/
theorem iqcResidual_self {f : E → ℝ} {g : E → E} {x_star : E} (hstar : g x_star = 0)
    (θ m L : ℝ) : iqcResidual f g x_star θ m L x_star = 0 := by simp [hstar]
end IQCResidualDefs

section TiltedIQC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma strongConvexOn_mono {τ m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ m f) (hτm : τ ≤ m) : StrongConvexOn univ τ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans ?_⟩
  simp only [smul_eq_mul]
  have h1 : τ / 2 * ‖x - y‖ ^ 2 ≤ m / 2 * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : a * (b * (τ / 2 * ‖x - y‖ ^ 2)) ≤ a * (b * (m / 2 * ‖x - y‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hb) ha
  linarith

private lemma hasLipschitzGrad_const_mul_half_norm_sq {c L : ℝ} (hcL : |c| ≤ L) :
    TauCeti.HasLipschitzGrad L (fun x : E ↦ (c / 2) * ‖x‖ ^ 2) (fun x : E ↦ c • x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨(abs_nonneg c).trans hcL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (c / 2)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

private lemma convexOn_tiltedSubopt {f : E → ℝ} {x_star : E} {θ m : ℝ}
    (hf : StrongConvexOn univ m f) (hm : 0 ≤ m) (hθ : θ ≤ 1) :
    ConvexOn ℝ univ (tiltedSubopt f x_star θ m) := by
  have hθm : θ * m ≤ m := mul_le_of_le_one_left hm hθ
  have hbase : ConvexOn ℝ univ (fun y ↦ f y - (θ * m) / 2 * ‖y‖ ^ 2) :=
    strongConvexOn_sub_half_norm_sq_convexOn (strongConvexOn_mono hf hθm)
  have hlin : ConvexOn ℝ univ (fun y ↦ ((θ * m) • innerSL ℝ x_star).toLinearMap y) :=
    LinearMap.convexOn ((θ * m) • innerSL ℝ x_star).toLinearMap convex_univ
  have hconst : ConvexOn ℝ univ (fun _ : E ↦ -f x_star - (θ * m / 2) * ‖x_star‖ ^ 2) :=
    convexOn_const _ convex_univ
  refine ((hbase.add hlin).add hconst).congr fun y _ ↦ ?_
  simp only [Pi.add_apply, coe_coe, smul_apply, innerSL_apply_apply, smul_eq_mul,
    tiltedSubopt_apply, norm_sub_sq_real, real_inner_comm y x_star]
  ring

private lemma hasFDerivAt_tiltedSubopt {f : E → ℝ} {g : E → E} {x_star : E} {θ m : ℝ}
    (hd : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y) (y : E) :
    HasFDerivAt (tiltedSubopt f x_star θ m) (innerSL ℝ (g y - (θ * m) • (y - x_star))) y := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x_star) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x_star
  have hnorm := ((hasStrictFDerivAt_norm_sq (y - x_star)).hasFDerivAt).comp y hsub
  have hmain := ((hd y).sub_const (f x_star)).sub (hnorm.const_smul (θ * m / 2))
  refine (hmain.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · exact Filter.Eventually.of_forall fun z ↦ by simp [Function.comp_def, tiltedSubopt_apply]
  · ext v
    simp only [sub_apply, smul_apply, comp_id, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring

private lemma tiltedSubopt_quad_upper_bound {f : E → ℝ} {g : E → E} {x_star : E} {θ m L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (u v : E) :
    tiltedSubopt f x_star θ m v ≤
      tiltedSubopt f x_star θ m u + ⟪g u - (θ * m) • (u - x_star), v - u⟫_ℝ +
        (L - θ * m) / 2 * ‖v - u‖ ^ 2 := by
  have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
  have hnsq : ‖v - x_star‖ ^ 2 =
      ‖u - x_star‖ ^ 2 + 2 * ⟪u - x_star, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    simpa only [sub_add_sub_cancel'] using norm_add_sq_real (u - x_star) (v - u)
  have hin : ⟪g u - (θ * m) • (u - x_star), v - u⟫_ℝ =
      ⟪g u, v - u⟫_ℝ - θ * m * ⟪u - x_star, v - u⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [tiltedSubopt_apply, tiltedSubopt_apply, hnsq, hin]; linarith

private lemma norm_grad_tiltedSubopt_sub_sq_div_two_le
    {f : E → ℝ} {g : E → E} {x_star : E} {θ m L : ℝ}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hm : 0 ≤ m) (hmL : m ≤ L) (hθ : θ ≤ 1) (x y : E) :
    ‖(g y - (θ * m) • (y - x_star)) - (g x - (θ * m) • (x - x_star))‖ ^ 2 / 2 ≤
      (L - θ * m) * (tiltedSubopt f x_star θ m y - tiltedSubopt f x_star θ m x -
        ⟪g x - (θ * m) • (x - x_star), y - x⟫_ℝ) := by
  have hconv := convexOn_tiltedSubopt (x_star := x_star) hf hm hθ
  have hderiv := hasFDerivAt_tiltedSubopt (x_star := x_star) (θ := θ) (m := m) hsmooth.hasFDerivAt
  have hub := tiltedSubopt_quad_upper_bound (x_star := x_star) (θ := θ) (m := m) hsmooth
  have hθmL : θ * m ≤ L := (mul_le_of_le_one_left hm hθ).trans hmL
  rcases (sub_nonneg.2 hθmL).eq_or_lt with hzero | hpos
  · have hbreg_zero : ∀ u v : E,
        tiltedSubopt f x_star θ m v - tiltedSubopt f x_star θ m u =
          ⟪g u - (θ * m) • (u - x_star), v - u⟫_ℝ := by
      intro u v
      have hlow := hconv.add_inner_le_of_hasFDerivAt
        (g := fun z ↦ g z - (θ * m) • (z - x_star)) (hderiv u) v
      have hhi := hub u v
      rw [← hzero, zero_div, zero_mul, add_zero] at hhi; linarith
    set d : E := (g x - (θ * m) • (x - x_star)) - (g y - (θ * m) • (y - x_star))
    have horth : ∀ v : E, ⟪d, v - y⟫_ℝ = 0 := by
      intro v
      have h1 := hbreg_zero x v; have h2 := hbreg_zero y v; have h3 := hbreg_zero x y
      have hcomb : ⟪g x - (θ * m) • (x - x_star), v - x⟫_ℝ -
            ⟪g x - (θ * m) • (x - x_star), y - x⟫_ℝ =
          ⟪g x - (θ * m) • (x - x_star), v - y⟫_ℝ := by
        rw [← inner_sub_right, show (v - x) - (y - x) = v - y by abel]
      have hd_eq : ⟪d, v - y⟫_ℝ = ⟪g x - (θ * m) • (x - x_star), v - y⟫_ℝ -
          ⟪g y - (θ * m) • (y - x_star), v - y⟫_ℝ := by dsimp only [d]; rw [inner_sub_left]
      linarith
    have hself := horth (y + d)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
    rw [norm_sub_rev, show (g x - (θ * m) • (x - x_star)) - (g y - (θ * m) • (y - x_star)) = d
      from rfl, hself, zero_div, ← hzero, zero_mul]
  · have hbreg := div_two_mul_norm_grad_sub_sq_le_bregman hpos hconv hderiv hub x y
    have hmul := mul_le_mul_of_nonneg_left hbreg hpos.le
    have hlhs : (L - θ * m) * (1 / (2 * (L - θ * m)) *
          ‖(g y - (θ * m) • (y - x_star)) - (g x - (θ * m) • (x - x_star))‖ ^ 2) =
        ‖(g y - (θ * m) • (y - x_star)) - (g x - (θ * m) • (x - x_star))‖ ^ 2 / 2 := by
      have hne : L - θ * m ≠ 0 := hpos.ne'; field_simp
    rwa [hlhs] at hmul

/-- **Nonnegativity of the repaired quadratic IQC residual:** if `f` is `m`-strongly convex on
`Set.univ` with `L`-Lipschitz gradient `g`, `g x_star = 0`, `0 ≤ m`, `m ≤ L`, and `θ ≤ 1`, then
`0 ≤ iqcResidual f g x_star θ m L y` for every `y : E`. -/
theorem iqcResidual_nonneg {f : E → ℝ} {g : E → E} {x_star : E} {θ m L : ℝ}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 ≤ m) (hmL : m ≤ L) (hθ : θ ≤ 1) (y : E) :
    0 ≤ iqcResidual f g x_star θ m L y := by
  have hb := norm_grad_tiltedSubopt_sub_sq_div_two_le
    (x_star := x_star) hf hsmooth hm hmL hθ x_star y
  simp only [hstar, sub_self, smul_zero, sub_zero, tiltedSubopt_self, inner_zero_left] at hb
  rw [iqcResidual_apply]; linarith

/-- **Pointwise lower bound by `iqcResidual`:** under `StrongConvexOn univ m f`,
`TauCeti.HasLipschitzGrad L f g`, `g x_star = 0`, `0 ≤ m`, `m ≤ L`, and `θ ≤ 1`, every `y : E`
satisfies
`iqcResidual f g x_star θ m L y ≤ ⟪g y - (θ * m) • (y - x_star), L • (y - x_star) - g y⟫_ℝ`. -/
theorem iqc_pointwise_lower_bound {f : E → ℝ} {g : E → E} {x_star : E} {θ m L : ℝ}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 ≤ m) (hmL : m ≤ L) (hθ : θ ≤ 1) (y : E) :
    iqcResidual f g x_star θ m L y ≤
      ⟪g y - (θ * m) • (y - x_star), L • (y - x_star) - g y⟫_ℝ := by
  set gh : E := g y - (θ * m) • (y - x_star)
  have hb := norm_grad_tiltedSubopt_sub_sq_div_two_le
    (x_star := x_star) hf hsmooth hm hmL hθ y x_star
  simp only [hstar, sub_self, smul_zero, zero_sub, norm_neg, tiltedSubopt_self] at hb
  have hin_neg : ⟪gh, x_star - y⟫_ℝ = -⟪gh, y - x_star⟫_ℝ := by
    rw [show x_star - y = -(y - x_star) by abel, inner_neg_right]
  have hrhs_eq : L • (y - x_star) - g y = (L - θ * m) • (y - x_star) - gh := by
    dsimp only [gh]; module
  have hin_rhs : ⟪gh, L • (y - x_star) - g y⟫_ℝ =
      (L - θ * m) * ⟪gh, y - x_star⟫_ℝ - ‖gh‖ ^ 2 := by
    rw [hrhs_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hin_neg] at hb
  rw [iqcResidual_apply, show g y - (θ * m) • (y - x_star) = gh from rfl, hin_rhs]; linarith

/-- **Two-point `ρ`-dissipative lower bound by `iqcResidual`:** under `StrongConvexOn univ m f`,
`TauCeti.HasLipschitzGrad L f g`, `g x_star = 0`, `0 ≤ m`, `m ≤ L`, `θ ≤ 1`, and `0 ≤ ρ ≤ 1`,
every pair of points `y, y_prev : E` satisfies
`iqcResidual f g x_star θ m L y - ρ ^ 2 * iqcResidual f g x_star θ m L y_prev ≤
  ⟪g y - (θ * m) • (y - x_star),
    L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (g y - ρ ^ 2 • g y_prev)⟫_ℝ`. -/
theorem iqc_two_point_lower_bound {f : E → ℝ} {g : E → E} {x_star : E} {θ m L ρ : ℝ}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 ≤ m) (hmL : m ≤ L) (hθ : θ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y y_prev : E) :
    iqcResidual f g x_star θ m L y - ρ ^ 2 * iqcResidual f g x_star θ m L y_prev ≤
      ⟪g y - (θ * m) • (y - x_star),
        L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (g y - ρ ^ 2 • g y_prev)⟫_ℝ := by
  set gh_y : E := g y - (θ * m) • (y - x_star)
  set gh_prev : E := g y_prev - (θ * m) • (y_prev - x_star)
  have hb := norm_grad_tiltedSubopt_sub_sq_div_two_le
    (x_star := x_star) hf hsmooth hm hmL hθ y y_prev
  have hpol : ⟪gh_y, gh_prev - gh_y⟫_ℝ =
      (‖gh_prev‖ ^ 2 - ‖gh_y‖ ^ 2 - ‖gh_prev - gh_y‖ ^ 2) / 2 := by
    have hnsq := norm_sub_sq_real gh_prev gh_y
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm gh_prev gh_y]; linarith
  have hvec_one : L • ((y - x_star) - (y_prev - x_star)) - (g y - g y_prev) =
      (L - θ * m) • (y - y_prev) + (gh_prev - gh_y) := by dsimp only [gh_y, gh_prev]; module
  have hin_one : ⟪gh_y, L • ((y - x_star) - (y_prev - x_star)) - (g y - g y_prev)⟫_ℝ =
      -(L - θ * m) * ⟪gh_y, y_prev - y⟫_ℝ + ⟪gh_y, gh_prev - gh_y⟫_ℝ := by
    rw [hvec_one, inner_add_right, real_inner_smul_right,
      show y - y_prev = -(y_prev - y) by abel, inner_neg_right]; ring
  have hone : iqcResidual f g x_star θ m L y - iqcResidual f g x_star θ m L y_prev ≤
      ⟪gh_y, L • ((y - x_star) - (y_prev - x_star)) - (g y - g y_prev)⟫_ℝ := by
    rw [iqcResidual_apply, iqcResidual_apply,
      show g y - (θ * m) • (y - x_star) = gh_y from rfl,
      show g y_prev - (θ * m) • (y_prev - x_star) = gh_prev from rfl, hin_one, hpol]
    linarith
  have hpt : iqcResidual f g x_star θ m L y ≤ ⟪gh_y, L • (y - x_star) - g y⟫_ℝ :=
    iqc_pointwise_lower_bound hf hsmooth hstar hm hmL hθ y
  have h1ρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hw1 := mul_le_mul_of_nonneg_left hone (sq_nonneg ρ)
  have hw2 := mul_le_mul_of_nonneg_left hpt h1ρ2
  have hrhs_split :
      L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (g y - ρ ^ 2 • g y_prev) =
        ρ ^ 2 • (L • ((y - x_star) - (y_prev - x_star)) - (g y - g y_prev)) +
          (1 - ρ ^ 2) • (L • (y - x_star) - g y) := by module
  rw [hrhs_split, inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith

end TiltedIQC

/-! ### Section 4: Robust Momentum Method (RMM) Parameters and Exact Linear Matrix Equality -/

section RobustMomentumLME

/-- Step-size parameter `η = (L / (θ * m)) * (1 - ρ) * (1 - ρ ^ 2)` of the Robust Momentum
Method. -/
def rmmEta (θ m L ρ : ℝ) : ℝ := (L / (θ * m)) * (1 - ρ) * (1 - ρ ^ 2)

theorem rmmEta_def : rmmEta = fun θ m L ρ ↦ (L / (θ * m)) * (1 - ρ) * (1 - ρ ^ 2) := rfl
@[simp, grind =] theorem rmmEta_apply (θ m L ρ : ℝ) :
    rmmEta θ m L ρ = (L / (θ * m)) * (1 - ρ) * (1 - ρ ^ 2) := rfl

/-- Momentum parameter `β = (L / (θ * m)) * ρ ^ 3 / (L / (θ * m) - 1)` of the Robust Momentum
Method. -/
def rmmBeta (θ m L ρ : ℝ) : ℝ := (L / (θ * m)) * ρ ^ 3 / (L / (θ * m) - 1)

theorem rmmBeta_def : rmmBeta = fun θ m L ρ ↦ (L / (θ * m)) * ρ ^ 3 / (L / (θ * m) - 1) := rfl
@[simp, grind =] theorem rmmBeta_apply (θ m L ρ : ℝ) :
    rmmBeta θ m L ρ = (L / (θ * m)) * ρ ^ 3 / (L / (θ * m) - 1) := rfl

/-- Extrapolation ratio `α = rmmBeta θ m L ρ / rmmEta θ m L ρ` in `y_k = x_k + α • z_k` for the
Robust Momentum Method. -/
def rmmAlpha (θ m L ρ : ℝ) : ℝ := rmmBeta θ m L ρ / rmmEta θ m L ρ

theorem rmmAlpha_def : rmmAlpha = fun θ m L ρ ↦ rmmBeta θ m L ρ / rmmEta θ m L ρ := rfl
@[simp, grind =] theorem rmmAlpha_apply (θ m L ρ : ℝ) :
    rmmAlpha θ m L ρ = rmmBeta θ m L ρ / rmmEta θ m L ρ := rfl

/-- Lyapunov storage weight
`λ = (θ * m) ^ 2 * (L / (θ * m) - L / (θ * m) * ρ ^ 2 - 1) /
  (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2)` of the Robust Momentum Method. -/
def rmmLambda (θ m L ρ : ℝ) : ℝ :=
  (θ * m) ^ 2 * (L / (θ * m) - L / (θ * m) * ρ ^ 2 - 1) / (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2)

theorem rmmLambda_def : rmmLambda = fun θ m L ρ ↦
    (θ * m) ^ 2 * (L / (θ * m) - L / (θ * m) * ρ ^ 2 - 1) / (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2) :=
  rfl
@[simp, grind =] theorem rmmLambda_apply (θ m L ρ : ℝ) : rmmLambda θ m L ρ =
    (θ * m) ^ 2 * (L / (θ * m) - L / (θ * m) * ρ ^ 2 - 1) / (2 * ρ * (1 - ρ) * (1 - ρ ^ 2) ^ 2) :=
  rfl

/-- Dissipation margin weight
`ν = (1 + ρ) * (1 - L / (θ * m) + 2 * (L / (θ * m)) * ρ - (L / (θ * m)) * ρ ^ 2) / (2 * ρ)` of
the Robust Momentum Method. -/
def rmmNu (θ m L ρ : ℝ) : ℝ :=
  (1 + ρ) * (1 - L / (θ * m) + 2 * (L / (θ * m)) * ρ - (L / (θ * m)) * ρ ^ 2) / (2 * ρ)

theorem rmmNu_def : rmmNu = fun θ m L ρ ↦
    (1 + ρ) * (1 - L / (θ * m) + 2 * (L / (θ * m)) * ρ - (L / (θ * m)) * ρ ^ 2) / (2 * ρ) := rfl
@[simp, grind =] theorem rmmNu_apply (θ m L ρ : ℝ) : rmmNu θ m L ρ =
    (1 + ρ) * (1 - L / (θ * m) + 2 * (L / (θ * m)) * ρ - (L / (θ * m)) * ρ ^ 2) / (2 * ρ) := rfl

/-- Strict positivity of `rmmEta θ m L ρ` for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ < 1`. -/
theorem rmmEta_pos {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < rmmEta θ m L ρ := by
  rw [rmmEta_apply]
  exact mul_pos (mul_pos (div_pos hL (mul_pos hθ hm)) (sub_pos.2 hρ1)) (by nlinarith)

/-- Exact RMM noise-gain identity `rmmLambda θ m L ρ * (rmmEta θ m L ρ / L) ^ 2 = 1 - rmmNu θ m L ρ`
for `0 < θ`, `0 < m`, `0 < L`, and `0 < ρ < 1`. -/
theorem rmmLambda_mul_eta_div_sq {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    rmmLambda θ m L ρ * (rmmEta θ m L ρ / L) ^ 2 = 1 - rmmNu θ m L ρ := by
  rw [rmmLambda_apply, rmmEta_apply, rmmNu_apply]
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'; have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  have h1ρ2 : 1 - ρ ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - ρ ^ 2).ne'
  field_simp; ring

section InnerProductRMM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired centered Lyapunov state vector
`w_k = (1 - ρ ^ 2) • (x - x_star) + ρ ^ 2 • z` of the Robust Momentum Method. -/
def rmmState (ρ : ℝ) (x_star x z : E) : E := (1 - ρ ^ 2) • (x - x_star) + ρ ^ 2 • z

theorem rmmState_def (ρ : ℝ) :
    rmmState ρ = fun (x_star x z : E) ↦ (1 - ρ ^ 2) • (x - x_star) + ρ ^ 2 • z := rfl
@[simp, grind =] theorem rmmState_apply (ρ : ℝ) (x_star x z : E) :
    rmmState ρ x_star x z = (1 - ρ ^ 2) • (x - x_star) + ρ ^ 2 • z := rfl
/-- `rmmState` vanishes at `(x_star, 0)`. -/
@[grind =] theorem rmmState_self_zero (ρ : ℝ) (x_star : E) :
    rmmState ρ x_star x_star 0 = 0 := by simp

/-- Next-step simplification of `rmmState`: along `x_next = x + z_next`,
`rmmState ρ x_star (x + z_next) z_next = (1 - ρ ^ 2) • (x - x_star) + z_next`. -/
theorem rmmState_step (ρ : ℝ) (x_star x z_next : E) :
    rmmState ρ x_star (x + z_next) z_next = (1 - ρ ^ 2) • (x - x_star) + z_next := by
  rw [rmmState_apply]; module

/-- Two-iterate representation of `rmmState`: whenever `z = x - x_prev`,
`rmmState ρ x_star x z = (x - x_star) - ρ ^ 2 • (x_prev - x_star)`. -/
theorem rmmState_eq_sub_of_eq_sub (ρ : ℝ) (x_star x x_prev z : E) (hz : z = x - x_prev) :
    rmmState ρ x_star x z = (x - x_star) - ρ ^ 2 • (x_prev - x_star) := by
  rw [rmmState_apply, hz]; module

/-- Exact momentum difference elimination for RMM: along one RMM step
`y_prev = x_prev + rmmAlpha θ m L ρ • z_prev`,
`z = rmmBeta θ m L ρ • z_prev - (rmmEta θ m L ρ / L) • ω_prev`, `x = x_prev + z`, and
`y = x + rmmAlpha θ m L ρ • z`, both `z_prev` and `ω_prev` cancel from
`L • ((y - x_star) - (y_prev - x_star)) - (u - ω_prev)` to leave
`(L * (rmmEta θ m L ρ + rmmBeta θ m L ρ - 1) / rmmEta θ m L ρ) • z - u` for every `u : E`. -/
theorem rmm_diff_identity {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hL : 0 < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x_star x_prev z_prev ω_prev u : E) :
    let α := rmmAlpha θ m L ρ; let β := rmmBeta θ m L ρ; let η := rmmEta θ m L ρ
    let y_prev := x_prev + α • z_prev; let z := β • z_prev - (η / L) • ω_prev
    let x := x_prev + z; let y := x + α • z
    L • ((y - x_star) - (y_prev - x_star)) - (u - ω_prev) = (L * (η + β - 1) / η) • z - u := by
  intro α β η y_prev z x y
  have hη : η ≠ 0 := (rmmEta_pos hθ hm hL hρ0 hρ1).ne'; have hL0 : L ≠ 0 := hL.ne'
  have hy_diff : (y - x_star) - (y_prev - x_star) = (1 + β / η) • z - (β / η) • z_prev := by
    dsimp only [y, x, y_prev, α]; rw [rmmAlpha_apply]; module
  have hω_prev : ω_prev = (L * β / η) • z_prev - (L / η) • z := by
    have hz_def : z = β • z_prev - (η / L) • ω_prev := rfl
    have hsmul : (L / η) • (β • z_prev - z) = ω_prev := by
      rw [hz_def, sub_sub_cancel, smul_smul, show L / η * (η / L) = 1 by field_simp, one_smul]
    rw [← hsmul, smul_sub, smul_smul, mul_div_right_comm]
  rw [hy_diff, smul_sub, smul_smul, smul_smul, hω_prev]
  have hc1 : L * (1 + β / η) - L / η = L * (η + β - 1) / η := by field_simp
  rw [show L * (β / η) = L * β / η by ring, ← hc1, sub_smul]; abel

private lemma inner_linComb3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (e₁ e₂ e₃ : E) :
    ⟪a₁ • e₁ + a₂ • e₂ + a₃ • e₃, b₁ • e₁ + b₂ • e₂ + b₃ • e₃⟫_ℝ =
      (a₁ * b₁) * ⟪e₁, e₁⟫_ℝ + (a₂ * b₂) * ⟪e₂, e₂⟫_ℝ + (a₃ * b₃) * ⟪e₃, e₃⟫_ℝ +
      (a₁ * b₂ + a₂ * b₁) * ⟪e₁, e₂⟫_ℝ + (a₁ * b₃ + a₃ * b₁) * ⟪e₁, e₃⟫_ℝ +
      (a₂ * b₃ + a₃ * b₂) * ⟪e₂, e₃⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e₁ e₂, real_inner_comm e₁ e₃, real_inner_comm e₂ e₃]; ring

/-- **One-step RMM linear matrix equality:** for `0 < θ`, `0 < m`, `θ * m < L`, and `0 < ρ < 1`,
and any vectors `x_star, x, z, u : E`, setting `y = x + rmmAlpha θ m L ρ • z`,
`z_next = rmmBeta θ m L ρ • z - (rmmEta θ m L ρ / L) • u`, and `x_next = x + z_next`, the
quadratic identity
`⟪u - (θ * m) • (y - x_star),
    (1 - ρ ^ 2) • (L • (y - x_star) - u) +
      ρ ^ 2 • ((L * (rmmEta θ m L ρ + rmmBeta θ m L ρ - 1) / rmmEta θ m L ρ) • z - u)⟫_ℝ +
  rmmLambda θ m L ρ *
    (‖rmmState ρ x_star x_next z_next‖ ^ 2 - ρ ^ 2 * ‖rmmState ρ x_star x z‖ ^ 2) +
  rmmNu θ m L ρ * ‖u - (θ * m) • (y - x_star)‖ ^ 2 = 0` holds identically. -/
theorem rmm_one_step_lme {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x_star x z u : E) :
    let α := rmmAlpha θ m L ρ; let β := rmmBeta θ m L ρ; let η := rmmEta θ m L ρ
    let y := x + α • z; let z_next := β • z - (η / L) • u; let x_next := x + z_next
    ⟪u - (θ * m) • (y - x_star),
        (1 - ρ ^ 2) • (L • (y - x_star) - u) + ρ ^ 2 • ((L * (η + β - 1) / η) • z - u)⟫_ℝ +
      rmmLambda θ m L ρ *
        (‖rmmState ρ x_star x_next z_next‖ ^ 2 - ρ ^ 2 * ‖rmmState ρ x_star x z‖ ^ 2) +
      rmmNu θ m L ρ * ‖u - (θ * m) • (y - x_star)‖ ^ 2 = 0 := by
  intro α β η y z_next x_next
  have hθm : 0 < θ * m := mul_pos hθ hm; have hL : 0 < L := hθm.trans hθmL
  have hθ0 : θ ≠ 0 := hθ.ne'; have hm0 : m ≠ 0 := hm.ne'; have hL0 : L ≠ 0 := hL.ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'; have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  have hκ1 : L / (θ * m) - 1 ≠ 0 := (sub_pos.2 ((one_lt_div hθm).2 hθmL)).ne'
  have hη : η ≠ 0 := (rmmEta_pos hθ hm hL hρ0 hρ1).ne'
  set e₁ : E := x - x_star; set a₁ : ℝ := -(θ * m); set a₂ : ℝ := -(θ * m * α)
  set b₁ : ℝ := (1 - ρ ^ 2) * L
  set b₂ : ℝ := (1 - ρ ^ 2) * (L * α) + ρ ^ 2 * (L * (η + β - 1) / η); set d₃ : ℝ := -(η / L)
  have h1ρ2 : 1 - ρ ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - ρ ^ 2).ne'
  have hvA : u - (θ * m) • (y - x_star) = a₁ • e₁ + a₂ • z + (1 : ℝ) • u := by
    dsimp only [y, e₁, a₁, a₂]; module
  have hvB : (1 - ρ ^ 2) • (L • (y - x_star) - u) +
      ρ ^ 2 • ((L * (η + β - 1) / η) • z - u) = b₁ • e₁ + b₂ • z + (-1 : ℝ) • u := by
    dsimp only [y, e₁, b₁, b₂]; module
  have hvC : rmmState ρ x_star x z = (1 - ρ ^ 2) • e₁ + ρ ^ 2 • z + (0 : ℝ) • u := by
    rw [rmmState_apply]; dsimp only [e₁]; module
  have hvD : rmmState ρ x_star x_next z_next = (1 - ρ ^ 2) • e₁ + β • z + d₃ • u := by
    dsimp only [x_next, z_next, e₁, d₃]; rw [rmmState_step]; module
  rw [← real_inner_self_eq_norm_sq (rmmState ρ x_star x_next z_next),
    ← real_inner_self_eq_norm_sq (rmmState ρ x_star x z),
    ← real_inner_self_eq_norm_sq (u - (θ * m) • (y - x_star)), hvA, hvB, hvC, hvD,
    inner_linComb3 a₁ a₂ 1 b₁ b₂ (-1) e₁ z u,
    inner_linComb3 (1 - ρ ^ 2) β d₃ (1 - ρ ^ 2) β d₃ e₁ z u,
    inner_linComb3 (1 - ρ ^ 2) (ρ ^ 2) 0 (1 - ρ ^ 2) (ρ ^ 2) 0 e₁ z u,
    inner_linComb3 a₁ a₂ 1 a₁ a₂ 1 e₁ z u]
  set lam := rmmLambda θ m L ρ; set nu := rmmNu θ m L ρ
  have h11 : a₁ * b₁ + lam * ((1 - ρ ^ 2) * (1 - ρ ^ 2) - ρ ^ 2 * ((1 - ρ ^ 2) * (1 - ρ ^ 2))) +
      nu * (a₁ * a₁) = 0 := by
    dsimp only [a₁, b₁, lam, nu]; rw [rmmLambda_apply, rmmNu_apply]; field_simp; ring
  have h22 : a₂ * b₂ + lam * (β * β - ρ ^ 2 * (ρ ^ 2 * ρ ^ 2)) + nu * (a₂ * a₂) = 0 := by
    dsimp only [a₂, b₂, α, β, η, lam, nu]
    rw [rmmAlpha_apply, rmmBeta_apply, rmmEta_apply, rmmLambda_apply, rmmNu_apply]; field_simp; ring
  have h33 : 1 * (-1) + lam * (d₃ * d₃ - ρ ^ 2 * (0 * 0)) + nu * (1 * 1) = 0 := by
    have hgain := rmmLambda_mul_eta_div_sq hθ hm hL hρ0 hρ1
    have hd3 : d₃ * d₃ - ρ ^ 2 * (0 * 0) = (η / L) ^ 2 := by dsimp only [d₃]; ring
    dsimp only [lam, nu, η]; rw [hd3]; linarith
  have h12 : (a₁ * b₂ + a₂ * b₁) + lam * (((1 - ρ ^ 2) * β + β * (1 - ρ ^ 2)) -
      ρ ^ 2 * ((1 - ρ ^ 2) * ρ ^ 2 + ρ ^ 2 * (1 - ρ ^ 2))) + nu * (a₁ * a₂ + a₂ * a₁) = 0 := by
    dsimp only [a₁, a₂, b₁, b₂, α, β, η, lam, nu]
    rw [rmmAlpha_apply, rmmBeta_apply, rmmEta_apply, rmmLambda_apply, rmmNu_apply]; field_simp; ring
  have h13 : (a₁ * (-1) + 1 * b₁) + lam * (((1 - ρ ^ 2) * d₃ + d₃ * (1 - ρ ^ 2)) -
      ρ ^ 2 * ((1 - ρ ^ 2) * 0 + 0 * (1 - ρ ^ 2))) + nu * (a₁ * 1 + 1 * a₁) = 0 := by
    dsimp only [a₁, b₁, d₃, η, lam, nu]
    rw [rmmEta_apply, rmmLambda_apply, rmmNu_apply]; field_simp; ring
  have h23 : (a₂ * (-1) + 1 * b₂) + lam * ((β * d₃ + d₃ * β) - ρ ^ 2 * (ρ ^ 2 * 0 + 0 * ρ ^ 2)) +
      nu * (a₂ * 1 + 1 * a₂) = 0 := by
    dsimp only [a₂, b₂, d₃, α, β, η, lam, nu]
    rw [rmmAlpha_apply, rmmBeta_apply, rmmEta_apply, rmmLambda_apply, rmmNu_apply]; field_simp; ring
  linear_combination
    ⟪e₁, e₁⟫_ℝ * h11 + ⟪z, z⟫_ℝ * h22 + ⟪u, u⟫_ℝ * h33 +
    ⟪e₁, z⟫_ℝ * h12 + ⟪e₁, u⟫_ℝ * h13 + ⟪z, u⟫_ℝ * h23

/-- **Two-step RMM linear matrix equality for arbitrary input pairs:** for `0 < θ`, `0 < m`,
`θ * m < L`, and `0 < ρ < 1`, and any `x_star, x_prev, z_prev, ω_prev, ω : E` (without assuming
`ω` comes from an exact gradient), two consecutive RMM transitions satisfy
`⟪ω - (θ * m) • (y - x_star),
    L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (ω - ρ ^ 2 • ω_prev)⟫_ℝ +
  rmmLambda θ m L ρ *
    (‖rmmState ρ x_star x_next z_next‖ ^ 2 - ρ ^ 2 * ‖rmmState ρ x_star x z‖ ^ 2) +
  rmmNu θ m L ρ * ‖ω - (θ * m) • (y - x_star)‖ ^ 2 = 0`. -/
theorem rmm_two_step_lme {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x_star x_prev z_prev ω_prev ω : E) :
    let α := rmmAlpha θ m L ρ; let β := rmmBeta θ m L ρ; let η := rmmEta θ m L ρ
    let y_prev := x_prev + α • z_prev; let z := β • z_prev - (η / L) • ω_prev
    let x := x_prev + z; let y := x + α • z
    let z_next := β • z - (η / L) • ω; let x_next := x + z_next
    ⟪ω - (θ * m) • (y - x_star),
        L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (ω - ρ ^ 2 • ω_prev)⟫_ℝ +
      rmmLambda θ m L ρ *
        (‖rmmState ρ x_star x_next z_next‖ ^ 2 - ρ ^ 2 * ‖rmmState ρ x_star x z‖ ^ 2) +
      rmmNu θ m L ρ * ‖ω - (θ * m) • (y - x_star)‖ ^ 2 = 0 := by
  intro α β η y_prev z x y z_next x_next
  have hL : 0 < L := (mul_pos hθ hm).trans hθmL
  have hdiff : L • ((y - x_star) - (y_prev - x_star)) - (ω - ω_prev) =
      (L * (η + β - 1) / η) • z - ω :=
    rmm_diff_identity hθ hm hL hρ0 hρ1 x_star x_prev z_prev ω_prev ω
  have hsplit : L • ((y - x_star) - ρ ^ 2 • (y_prev - x_star)) - (ω - ρ ^ 2 • ω_prev) =
      (1 - ρ ^ 2) • (L • (y - x_star) - ω) +
        ρ ^ 2 • (L • ((y - x_star) - (y_prev - x_star)) - (ω - ω_prev)) := by module
  rw [hsplit, hdiff]; exact rmm_one_step_lme hθ hm hθmL hρ0 hρ1 x_star x z ω

/-- **Trajectory RMM linear matrix equality for arbitrary input sequences:** if `x, z, y, ω : ℕ → E`
evolve according to `z (k + 1) = rmmBeta θ m L ρ • z k - (rmmEta θ m L ρ / L) • ω k`,
`x (k + 1) = x k + z (k + 1)`, and `y k = x k + rmmAlpha θ m L ρ • z k`, then for `0 < θ`,
`0 < m`, `θ * m < L`, `0 < ρ < 1`, and every `k : ℕ`,
`⟪ω (k + 1) - (θ * m) • (y (k + 1) - x_star),
    L • ((y (k + 1) - x_star) - ρ ^ 2 • (y k - x_star)) - (ω (k + 1) - ρ ^ 2 • ω k)⟫_ℝ +
  rmmLambda θ m L ρ *
    (‖rmmState ρ x_star (x (k + 2)) (z (k + 2))‖ ^ 2 -
      ρ ^ 2 * ‖rmmState ρ x_star (x (k + 1)) (z (k + 1))‖ ^ 2) +
  rmmNu θ m L ρ * ‖ω (k + 1) - (θ * m) • (y (k + 1) - x_star)‖ ^ 2 = 0`. -/
theorem rmm_trajectory_lme {θ m L ρ : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hθmL : θ * m < L)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x z y ω : ℕ → E}
    (hz : ∀ k, z (k + 1) = rmmBeta θ m L ρ • z k - (rmmEta θ m L ρ / L) • ω k)
    (hx : ∀ k, x (k + 1) = x k + z (k + 1))
    (hy : ∀ k, y k = x k + rmmAlpha θ m L ρ • z k) (x_star : E) (k : ℕ) :
    ⟪ω (k + 1) - (θ * m) • (y (k + 1) - x_star),
        L • ((y (k + 1) - x_star) - ρ ^ 2 • (y k - x_star)) - (ω (k + 1) - ρ ^ 2 • ω k)⟫_ℝ +
      rmmLambda θ m L ρ *
        (‖rmmState ρ x_star (x (k + 2)) (z (k + 2))‖ ^ 2 -
          ρ ^ 2 * ‖rmmState ρ x_star (x (k + 1)) (z (k + 1))‖ ^ 2) +
      rmmNu θ m L ρ * ‖ω (k + 1) - (θ * m) • (y (k + 1) - x_star)‖ ^ 2 = 0 := by
  have hbase := rmm_two_step_lme hθ hm hθmL hρ0 hρ1 x_star (x k) (z k) (ω k) (ω (k + 1))
  dsimp only at hbase; rw [hy k, hy (k + 1), hx (k + 1), hz (k + 1), hx k, hz k]; exact hbase

end InnerProductRMM

end RobustMomentumLME

/-! ### Section 5: Nontrivial Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Nontrivial strict-sign, tightness, and non-tautology witnesses for `sectorIQC`:** on any
nontrivial real inner product space `E`, there exist `f`, `g`, and `x ≠ 0` such that `f` is
`1`-strongly convex and `3`-smooth (`g 0 = 0`) with `sectorIQC 1 3 0 x (g x) < 0`,
`sectorIQC 2 2 0 x (g x) = 0`, and `0 < sectorIQC 1 3 0 x ((4 : ℝ) • x)`. -/
theorem exists_nontrivial_sectorIQC_neg_zero_pos [Nontrivial E] :
    ∃ (f : E → ℝ) (g : E → E) (x : E),
      x ≠ 0 ∧ StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 3 f g ∧ g 0 = 0 ∧
      sectorIQC 1 3 0 x (g x) < 0 ∧ sectorIQC 2 2 0 x (g x) = 0 ∧
      0 < sectorIQC 1 3 0 x ((4 : ℝ) • x) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨fun x ↦ (2 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ (2 : ℝ) • x, v, hv,
    strongConvexOn_mono (strongConvexOn_half_mul_norm_sq 2) (by norm_num),
    hasLipschitzGrad_const_mul_half_norm_sq (by norm_num), smul_zero 2, ?_, ?_, ?_⟩
  · rw [sectorIQC_eq_two_mul_inner, sub_zero, show (2 : ℝ) • v - (1 : ℝ) • v = v by module,
      show (2 : ℝ) • v - (3 : ℝ) • v = -v by module, inner_neg_right,
      real_inner_self_eq_norm_sq]; linarith
  · rw [sectorIQC_eq_two_mul_inner, sub_zero, sub_self, inner_zero_left, mul_zero]
  · rw [sectorIQC_eq_two_mul_inner, sub_zero,
      show (4 : ℝ) • v - (1 : ℝ) • v = (3 : ℝ) • v by module,
      show (4 : ℝ) • v - (3 : ℝ) • v = v by module, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; linarith

/-- **Nontrivial active positivity and smoothness-sharpness witnesses for `iqcResidual`:** on any
nontrivial real inner product space `E`, for `f(x) = ‖x‖ ^ 2` (`g(x) = 2 • x`, `x_star = 0`),
there exists `y ≠ 0` such that `f` is `1`-strongly convex and `4`-smooth with
`0 < iqcResidual f g 0 1 1 4 y`, while lowering the putative smoothness parameter below `2` to
`3 / 2` makes `iqcResidual f g 0 1 1 (3 / 2) y < 0`. -/
theorem exists_nontrivial_iqcResidual_pos_and_neg [Nontrivial E] :
    ∃ (f : E → ℝ) (g : E → E) (y : E),
      y ≠ 0 ∧ StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 4 f g ∧ g 0 = 0 ∧
      0 < iqcResidual f g 0 1 1 4 y ∧ iqcResidual f g 0 1 1 (3 / 2) y < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨fun x ↦ (2 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ (2 : ℝ) • x, v, hv,
    strongConvexOn_mono (strongConvexOn_half_mul_norm_sq 2) (by norm_num),
    hasLipschitzGrad_const_mul_half_norm_sq (by norm_num), smul_zero 2, ?_, ?_⟩
  · rw [iqcResidual_apply, tiltedSubopt_apply, sub_zero, norm_zero,
      show (2 : ℝ) • v - (1 * 1 : ℝ) • v = v by module]; linarith
  · rw [iqcResidual_apply, tiltedSubopt_apply, sub_zero, norm_zero,
      show (2 : ℝ) • v - (1 * 1 : ℝ) • v = v by module]; linarith
end Witnesses
end Papers.arxiv_2006_06782
end
