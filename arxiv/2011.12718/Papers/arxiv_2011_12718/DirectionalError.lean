module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.LayerBase
public import Papers.arxiv_2011_12718.ExampleProblem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Directional Interpolation Error Bounds and Printed-Rate Counterexample (`arXiv:2011.12718v1`, §4)

Establishes Lemma 9 (`\label{interpolation-H-nome}`) on the directional `∂_x` Lagrange
interpolation errors `‖(E_l - E_l^I)_x‖_{L^2((0, 1)²)}` for the boundary and corner layer
components `E₁₀`, `E₂₀`, `E₂₁`, `E₃₁`, and `E₃₄` on `bakhvalovMesh`, together with a genuine
classical-solution counterexample refuting the printed `O(μ₀ N^{-(k+1)})` first display of
Lemma 9.

## Main declarations
- `Papers.«arxiv-2011.12718».lemma9_directional_dx_e10`: repaired directional `∂_x` error bound
  `‖(E₁₀ - E₁₀^I)_x‖ ≤ C (μ₀^{1/2} N^{-k} + μ₀ N^{-(k+1)})`.
- `Papers.«arxiv-2011.12718».lemma9_directional_dx_e20`,
  `Papers.«arxiv-2011.12718».lemma9_directional_dx_e21`: directional `∂_x` error bounds
  `‖(E_i - E_i^I)_x‖ ≤ C (ε₁^{1/4} N^{-k} + N^{-(k+1)})` for `i = 20, 21`.
- `Papers.«arxiv-2011.12718».lemma9_directional_dx_e31`,
  `Papers.«arxiv-2011.12718».lemma9_directional_dx_e34`: directional `∂_x` error bounds
  `‖(E_j - E_j^I)_x‖ ≤ C (μ₀^{1/2} ε₁^{1/4} N^{-k} + μ₀ N^{-(k+1)})` for `j = 31, 34`.
- `Papers.«arxiv-2011.12718».lemma9_directional_dx_bounds`: combined five-component directional
  `∂_x` error theorem on `NineTermDecomp`.
- `Papers.«arxiv-2011.12718».counterexample_lemma9_printed_e10_bound`: counterexample on
  `exampleCoeffs` and `exampleDecomp` showing that `‖(E₁₀ - E₁₀^I)_x‖ ≤ C μ₀ N^{-(k+1)}` fails for
  every constant `C` inside `InExampleParamRange` and `IsBakhvalovMeshParams`.

## Source correspondence
- `V6-11-20.tex`: Section 4, Lemma 9 (`\label{interpolation-H-nome}`,
  `\eqref{eq:E10x-1-b}`, `\eqref{eq:E10x-2-b}`, lines 1684–1736).

## Formalization notes
- In Section 4, Lemma 9 (`\label{interpolation-H-nome}`, lines 1687 and 1718), combining the
  fine-layer squared bound `‖(E₁₀ - E₁₀^I)_x‖_{[x_0, x_{N/4-1}] × [0, 1]}^2 ≤ C μ₀ N^{-2k}`
  (`\eqref{eq:E10x-1-b}`) with the coarse-region bound
  `‖(E₁₀ - E₁₀^I)_x‖_{[x_{N/4-1}, x_N] × [0, 1]} ≤ C μ₀ N^{-τ}` (`\eqref{eq:E10x-2-b}`) yields
  `C (μ₀^{1/2} N^{-k} + μ₀ N^{-(k+1)})`, whereas lines 1687 and 1718 omit the leading fine-layer
  term `μ₀^{1/2} N^{-k}` and state `C μ₀ N^{-(k+1)}`. When `μ₀ = N` (attained inside the admissible
  regime `(ε₁, ε₂) = ((1/3) N^{-2}, (1/3) N^{-1}) ∈ R(ε₁, ε₂)`), `μ₀^{1/2} N^{-k} = N^{1/2 - k}`
  strictly dominates `μ₀ N^{-(k+1)} = N^{-k}`; `counterexample_lemma9_printed_e10_bound` proves
  `‖(E₁₀ - E₁₀^I)_x‖ ≥ c N^{-1/2}` for `k = 1`, refuting `C μ₀ N^{-(k+1)}` for all `C`. Note that
  downstream in `\eqref{eq:III}` (line 1798), `ε₂ μ₀^{1/2} N^{-k} = ε₂^{1/2} (ε₂ μ₀)^{1/2} N^{-k}
  ≤ C ε₂^{1/2} N^{-k} ≤ C (ε₁^{1/2} + ε₂)^{1/2} N^{-k}`, so the repaired Lemma 9 bound preserves
  the uniform convergence rate of Theorem 2 without modification.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set
open scoped ContDiff

/-! ### 1. Lemma 9: Directional `∂_x` Lagrange Interpolation Error Bounds -/

section Lemma9DirectionalBounds

private lemma rpow_neg_le_of_le_nat {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N) (neg_le_neg hab)

private lemma sq_rpow_quarter {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    (ε₁ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ε₁ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε₁,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

private lemma l2Norm_dx_le_of_fine_and_coarse_c1 {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v)
    (P : ℕ → ℕ → Prop) {K₁ Gc C_u A B : ℝ} (hK₁ : 0 ≤ K₁) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfine : ∀ i < T.N, ∀ j < T.N, P i j →
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        K₁ * A ^ 2 * cellWeight T i j)
    (hcoarse : ∀ i < T.N, ∀ j < T.N, ¬ P i j →
      ∀ q ∈ T.rect i j, |partialDerivX v q| ≤ Gc * C_u * B) :
    let K₂ := ((1 + c1Deriv2DConst k) * Gc * C_u) ^ 2
    l2Norm (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
      (Real.sqrt (4 * K₁) + Real.sqrt (4 * K₂) + 1) * (A + B) := by
  intro K₂
  have hK₂ : 0 ≤ K₂ := sq_nonneg _
  have hcell : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        (K₁ * A ^ 2 + K₂ * B ^ 2) * cellWeight T i j := fun i hiN j hjN ↦ by
    have hw : 0 ≤ cellWeight T i j := cellWeight_nonneg hT hiN hjN
    by_cases hP : P i j
    · exact (hfine i hiN j hjN hP).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hK₂ (sq_nonneg B))) hw)
    · have hc1 := cell_dx_err_le_of_c1 hT hk hiN hjN (hv.of_le (by norm_cast; omega))
        (hcoarse i hiN j hjN hP)
      have hB_sq : (1 + c1Deriv2DConst k) ^ 2 * T.hx i * T.hy j * (Gc * C_u * B) ^ 2 =
          K₂ * B ^ 2 * (T.hx i * T.hy j) := by dsimp [K₂]; ring
      exact (hc1.trans_eq hB_sq).trans ((mul_le_mul_of_nonneg_left
        (hx_hy_le_cellWeight hT hiN hjN) (mul_nonneg hK₂ (sq_nonneg B))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hK₁ (sq_nonneg A))) hw))
  have hsq : l2NormSq (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
      (4 * K₁) * A ^ 2 + (4 * K₂) * B ^ 2 :=
    (dx_interp_err_sq_le_of_cellWeight hT hk hv hcell).trans_eq (by ring)
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def]
  exact sqrt_le_of_sq_add_bounds (by positivity) (by positivity) hA hB hsq

private lemma symm_e10_dx_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      IsExpLeftBounded v k p muA C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      l2Norm (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        C * (muA ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          muA * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  set H := 4 * tau / p + 4 * tau / delta + 2
  set Gx := (1 + 8 * tau / p) ^ tau
  set K₁ := apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) * C_u ^ 2
  set K₂ := ((1 + c1Deriv2DConst k) * (5 : ℝ) ^ tau * C_u) ^ 2
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity [apelH1Const_pos k]
  refine ⟨Real.sqrt (4 * K₁) + Real.sqrt (4 * K₂) + 1, by positivity, ?_⟩
  intro N muA muB ε₁ v hsymm hv hbnd T
  rw [isExpLeftBounded_iff] at hbnd
  have hT : T.IsRegular := hsymm.isRegular
  have hmA : 0 < muA := hsymm.muA_pos
  have hNpos : 0 < N := hsymm.N_pos
  set A := muA ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ))
  set B := muA * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  refine l2Norm_dx_le_of_fine_and_coarse_c1 hT hk hv (fun i _ ↦ i ≤ N / 4 - 2)
    (Gc := (5 : ℝ) ^ tau) (C_u := C_u) hK₁ (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    (fun i hiN j hjN hi_f ↦ ?_) (fun i hiN j hjN hi_c q hq ↦ ?_)
  · rcases symm_step_le hsymm (by simpa [T] using hiN) (by simpa [T] using hjN) with
      ⟨hH1, _, hhy_le⟩
    have hbd : ∀ q ∈ T.rect i j, ∀ a b : ℕ, a + b ≤ k + 1 →
        |iteratedPartialDeriv a b v q| ≤
          C_u * muA ^ a * (1 : ℝ) ^ b * Real.exp (-p * muA * T.x i) * 1 := fun q hq a b hab ↦ by
      have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) a b hab
      simpa only [one_pow, mul_one] using h1.trans
        (mul_le_mul_of_nonneg_left (exp_x_mono_on_rect hp0 hmA hq)
          (mul_nonneg hCu (pow_nonneg hmA.le a)))
    have hy_fac : ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * ((1 : ℝ) ^ r * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * T.hy j := fun r hr ↦ by
      simpa only [one_pow, mul_one, mul_assoc] using mul_le_mul_of_nonneg_right
        (step_pow_le_rpow_neg_sq r k (hT.hy_pos hjN).le hhy_le hH1 hr) (hT.hy_pos hjN).le
    have hy_fac1 : ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * ((1 : ℝ) ^ (r + 1) * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * T.hy j := fun r hr ↦ by
      simpa only [one_pow] using hy_fac r hr
    have hapel := (cell_h1_apel_sep hT hk hNpos hiN hjN hv
      (Kx0 := Gx ^ 2 * muA⁻¹) (Kx1 := Gx ^ 2 * muA) (Ky0 := H ^ (2 * k)) (Ky1 := H ^ (2 * k))
      (wx := (N : ℝ)⁻¹) (wy := T.hy j)
      (by positivity) (by positivity) (by positivity) hbd
      (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).1)
      (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).2) hy_fac hy_fac1).1
    have hA_sq : apelH1Const k * (k + 1 : ℝ) * (Gx ^ 2 * muA) * H ^ (2 * k) * C_u ^ 2 *
        ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ)⁻¹ * T.hy j) =
        K₁ * A ^ 2 * ((N : ℝ)⁻¹ * T.hy j) := by
      dsimp [K₁, A]; rw [mul_pow, sq_rpow_half hmA.le]; ring
    exact (hapel.trans_eq hA_sq).trans
      (mul_le_mul_of_nonneg_left (inv_hy_le_cellWeight hT hiN hjN) (mul_nonneg hK₁ (sq_nonneg A)))
  · rw [← iteratedPartialDeriv_one_zero]
    have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) 1 0 (by omega)
    rw [pow_one] at h1
    have h2 := ((coarse_exp_x_le (j := j) hsymm (by simpa [T] using hiN) hi_c).2 q hq).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_le_of_le_nat hNpos htau) (by positivity))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hCu hmA.le)).trans_eq
      (by dsimp [B]; ring))

private lemma symm_e20_dx_interp_error (k : ℕ) (tau p delta beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ →
      ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      IsParabolicBottomBounded v k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      l2Norm (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        C * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  set H := 4 * tau / p + 4 * tau / delta + 2
  set Gy := (1 + 8 * tau / delta) ^ tau
  set Gc := (Real.sqrt beta + 4) ^ tau
  set K₁ := apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 * C_u ^ 2
  set K₂ := ((1 + c1Deriv2DConst k) * Gc * C_u) ^ 2
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hGc_pos : 0 < Gc := by dsimp [Gc]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity [apelH1Const_pos k]
  refine ⟨Real.sqrt (4 * K₁) + Real.sqrt (4 * K₂) + 1, by positivity, ?_⟩
  intro N muA muB ε₁ v hsymm hε hv hbnd T
  rw [isParabolicBottomBounded_iff] at hbnd
  have hT : T.IsRegular := hsymm.isRegular
  have hε₁ : 0 < ε₁ := hsymm.eps1_pos
  have hNpos : 0 < N := hsymm.N_pos
  set A := ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))
  set B := (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  refine l2Norm_dx_le_of_fine_and_coarse_c1 hT hk hv (fun _ j ↦ j ≤ N / 4 - 2)
    (Gc := Gc) (C_u := C_u) hK₁ (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    (fun i hiN j hjN hj_f ↦ ?_) (fun i hiN j hjN hj_c q hq ↦ ?_)
  · rcases symm_step_le hsymm (by simpa [T] using hiN) (by simpa [T] using hjN) with
      ⟨hH1, hhx_le, _⟩
    have hbd : ∀ q ∈ T.rect i j, ∀ a b : ℕ, a + b ≤ k + 1 →
        |iteratedPartialDeriv a b v q| ≤
          C_u * (1 : ℝ) ^ a * ((Real.sqrt ε₁)⁻¹) ^ b * 1 *
            Real.exp (-delta * T.y j / Real.sqrt ε₁) := fun q hq a b hab ↦ by
      have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) a b hab
      rw [← inv_sqrt_pow_eq_rpow hε₁ b] at h1
      simpa only [one_pow, mul_one] using h1.trans
        (mul_le_mul_of_nonneg_left (exp_y_mono_on_rect ε₁ hdelta hq)
          (mul_nonneg hCu (pow_nonneg (by positivity) b)))
    have hx_fac : ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * ((1 : ℝ) ^ l * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * T.hx i := fun l hl ↦ by
      simpa only [one_pow, mul_one, mul_assoc] using mul_le_mul_of_nonneg_right
        (step_pow_le_rpow_neg_sq l k (hT.hx_pos hiN).le hhx_le hH1 hl) (hT.hx_pos hiN).le
    have hx_fac1 : ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * ((1 : ℝ) ^ (l + 1) * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * T.hx i := fun l hl ↦ by
      simpa only [one_pow] using hx_fac l hl
    have hapel := (cell_h1_apel_sep hT hk hNpos hiN hjN hv
      (Kx0 := H ^ (2 * k)) (Kx1 := H ^ (2 * k))
      (Ky0 := Gy ^ 2 * Real.sqrt ε₁) (Ky1 := Gy ^ 2 * (Real.sqrt ε₁)⁻¹)
      (wx := T.hx i) (wy := (N : ℝ)⁻¹)
      (by positivity) (by positivity) (hT.hx_pos hiN).le hbd hx_fac hx_fac1
      (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).1)
      (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).2)).1
    have hA_sq : apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * (Gy ^ 2 * Real.sqrt ε₁) * C_u ^ 2 *
        ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (T.hx i * (N : ℝ)⁻¹) =
        K₁ * A ^ 2 * (T.hx i * (N : ℝ)⁻¹) := by
      dsimp [K₁, A]; rw [mul_pow, sq_rpow_quarter hε₁.le]; ring
    exact (hapel.trans_eq hA_sq).trans
      (mul_le_mul_of_nonneg_left (hx_inv_le_cellWeight hT hiN hjN) (mul_nonneg hK₁ (sq_nonneg A)))
  · rw [← iteratedPartialDeriv_one_zero]
    have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) 1 0 (by omega)
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at h1
    have h2 := ((coarse_exp_y_le (i := i) hsymm hbeta hε (by simpa [T] using hjN) hj_c).2
      q hq).trans (mul_le_mul_of_nonneg_left (rpow_neg_le_of_le_nat hNpos htau) hGc_pos.le)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCu).trans_eq (by dsimp [B]; ring))

private lemma symm_e31_dx_interp_error (k : ℕ) (tau p delta beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ →
      ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v →
      IsCorner31Bounded v k p muA ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      l2Norm (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        C * (muA ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          muA * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  set Gx := (1 + 8 * tau / p) ^ tau
  set Gy := (1 + 8 * tau / delta) ^ tau
  set Gc := (5 : ℝ) ^ tau + (Real.sqrt beta + 4) ^ tau
  set K₁ := apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2
  set K₂ := ((1 + c1Deriv2DConst k) * Gc * C_u) ^ 2
  have hGx_pos : 0 < Gx := by dsimp [Gx]; positivity
  have hGy_pos : 0 < Gy := by dsimp [Gy]; positivity
  have hGc_pos : 0 < Gc := by dsimp [Gc]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity [apelH1Const_pos k]
  refine ⟨Real.sqrt (4 * K₁) + Real.sqrt (4 * K₂) + 1, by positivity, ?_⟩
  intro N muA muB ε₁ v hsymm hε hv hbnd T
  rw [isCorner31Bounded_iff] at hbnd
  have hT : T.IsRegular := hsymm.isRegular
  have hmA : 0 < muA := hsymm.muA_pos
  have hε₁ : 0 < ε₁ := hsymm.eps1_pos
  have hNpos : 0 < N := hsymm.N_pos
  set A := muA ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ))
  set B := muA * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  refine l2Norm_dx_le_of_fine_and_coarse_c1 hT hk hv
    (fun i j ↦ i ≤ N / 4 - 2 ∧ j ≤ N / 4 - 2) (Gc := Gc) (C_u := C_u) hK₁
    (by dsimp [A]; positivity) (by dsimp [B]; positivity)
    (fun i hiN j hjN ⟨hi_f, hj_f⟩ ↦ ?_) (fun i hiN j hjN hnot q hq ↦ ?_)
  · have hbd : ∀ q ∈ T.rect i j, ∀ a b : ℕ, a + b ≤ k + 1 →
        |iteratedPartialDeriv a b v q| ≤
          C_u * muA ^ a * ((Real.sqrt ε₁)⁻¹) ^ b *
            Real.exp (-p * muA * T.x i) * Real.exp (-delta * T.y j / Real.sqrt ε₁) :=
      fun q hq a b hab ↦ by
        have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) a b hab
        rw [← inv_sqrt_pow_eq_rpow hε₁ b] at h1
        have hprod := mul_le_mul (exp_x_mono_on_rect hp0 hmA hq) (exp_y_mono_on_rect ε₁ hdelta hq)
          (Real.exp_pos _).le (Real.exp_pos _).le
        exact h1.trans ((by ring :
          C_u * ((Real.sqrt ε₁)⁻¹) ^ b * muA ^ a * Real.exp (-p * muA * q.1) *
            Real.exp (-delta * q.2 / Real.sqrt ε₁) =
          (C_u * muA ^ a * ((Real.sqrt ε₁)⁻¹) ^ b) *
            (Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁))).trans_le
          ((mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (mul_nonneg hCu (pow_nonneg hmA.le a)) (by positivity))).trans_eq
            (by ring)))
    have hapel := (cell_h1_apel_sep hT hk hNpos hiN hjN hv
      (Kx0 := Gx ^ 2 * muA⁻¹) (Kx1 := Gx ^ 2 * muA)
      (Ky0 := Gy ^ 2 * Real.sqrt ε₁) (Ky1 := Gy ^ 2 * (Real.sqrt ε₁)⁻¹)
      (wx := (N : ℝ)⁻¹) (wy := (N : ℝ)⁻¹)
      (by positivity) (by positivity) (by positivity) hbd
      (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).1)
      (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).2)
      (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).1)
      (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).2)).1
    have hA_sq : apelH1Const k * (k + 1 : ℝ) * (Gx ^ 2 * muA) * (Gy ^ 2 * Real.sqrt ε₁) *
        C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) =
        K₁ * A ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
      dsimp [K₁, A]; rw [mul_pow, mul_pow, sq_rpow_half hmA.le, sq_rpow_quarter hε₁.le]; ring
    exact (hapel.trans_eq hA_sq).trans
      (mul_le_mul_of_nonneg_left (inv_inv_le_cellWeight hT hiN hjN) (mul_nonneg hK₁ (sq_nonneg A)))
  · have hexp_prod : Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤
        Gc * (N : ℝ) ^ (-tau) := by
      rcases rect_exp_le_one hT hiN hjN ε₁ hp0.le hmA.le hdelta.le hq with ⟨hex1, hey1⟩
      by_cases hi_f : i ≤ N / 4 - 2
      · have hj_c : ¬ j ≤ N / 4 - 2 := fun hj_f ↦ hnot ⟨hi_f, hj_f⟩
        have hey := (coarse_exp_y_le (i := i) hsymm hbeta hε (by simpa [T] using hjN) hj_c).2 q hq
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hex1).trans
          (hey.trans (mul_le_mul_of_nonneg_right
            (by dsimp [Gc]; exact le_add_of_nonneg_left (by positivity)) (by positivity)))
      · have hex := (coarse_exp_x_le (j := j) hsymm (by simpa [T] using hiN) hi_f).2 q hq
        exact (mul_le_of_le_one_right (Real.exp_pos _).le hey1).trans
          (hex.trans (mul_le_mul_of_nonneg_right
            (by dsimp [Gc]; exact le_add_of_nonneg_right (by positivity)) (by positivity)))
    rw [← iteratedPartialDeriv_one_zero]
    have h1 := hbnd q (hT.rect_subset_unitSquareClosed hiN hjN hq) 1 0 (by omega)
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, pow_one, mul_one] at h1
    have h2 := hexp_prod.trans
      (mul_le_mul_of_nonneg_left (rpow_neg_le_of_le_nat hNpos htau) hGc_pos.le)
    exact (h1.trans_eq (mul_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hCu hmA.le)).trans_eq (by dsimp [B]; ring))

/-- Repaired directional `∂_x` Lagrange interpolation error bound for `E₁₀` in Lemma 9
  (`\label{interpolation-H-nome}`, `\eqref{eq:E10x-1-b}`–`\eqref{eq:E10x-2-b}`):
  `‖(E₁₀ - E₁₀^I)_x‖_{L^2((0, 1)²)} ≤ C (μ₀^{1/2} N^{-k} + μ₀ N^{-(k+1)})`. -/
theorem lemma9_directional_dx_e10 (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {E10 : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E10 →
      IsExpLeftBounded E10 k p mu0Val C_u →
      let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
      l2Norm (partialDerivX (fun q ↦ E10 q - T.lagrangeInterp k E10 q)) ≤
        C * (mu0Val ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          mu0Val * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hsymm⟩ := symm_e10_dx_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  exact ⟨C, hC, fun hmesh hv hbnd ↦ hsymm (SymmMeshParams.of_bakhvalov hmesh) hv hbnd⟩

/-- Directional `∂_x` Lagrange interpolation error bound for the bottom parabolic layer `E₂₀` in
  Lemma 9 (`\label{interpolation-H-nome}`):
  `‖(E₂₀ - E₂₀^I)_x‖_{L^2((0, 1)²)} ≤ C (ε₁^{1/4} N^{-k} + N^{-(k+1)})`. -/
theorem lemma9_directional_dx_e20 (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E20 : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E20 →
      IsParabolicBottomBounded E20 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (partialDerivX (fun q ↦ E20 q - T.lagrangeInterp k E20 q)) ≤
        C * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hsymm⟩ :=
    symm_e20_dx_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  exact ⟨C, hC, fun hε₂ hmesh hv hbnd ↦
    hsymm (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le hv hbnd⟩

/-- Directional `∂_x` Lagrange interpolation error bound for the top parabolic layer `E₂₁` in
  Lemma 9 (`\label{interpolation-H-nome}`):
  `‖(E₂₁ - E₂₁^I)_x‖_{L^2((0, 1)²)} ≤ C (ε₁^{1/4} N^{-k} + N^{-(k+1)})`. -/
theorem lemma9_directional_dx_e21 (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E21 : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E21 →
      IsParabolicTopBounded E21 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (partialDerivX (fun q ↦ E21 q - T.lagrangeInterp k E21 q)) ≤
        C * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, he20⟩ :=
    lemma9_directional_dx_e20 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  refine ⟨C, hC, fun hε₂ hmesh hv hbnd ↦ ?_⟩
  dsimp only
  rw [bakhvalov_interp_dx_reflectY hmesh.four_dvd hmesh.N_pos hk (isRegular_bakhvalovMesh hmesh)]
  exact he20 hε₂ hmesh (hv.comp contDiff_reflectY) (isParabolicTopBounded_iff_comp_reflectY.mp hbnd)

/-- Directional `∂_x` Lagrange interpolation error bound for the bottom-left corner layer `E₃₁` in
  Lemma 9 (`\label{interpolation-H-nome}`):
  `‖(E₃₁ - E₃₁^I)_x‖_{L^2((0, 1)²)} ≤ C (μ₀^{1/2} ε₁^{1/4} N^{-k} + μ₀ N^{-(k+1)})`. -/
theorem lemma9_directional_dx_e31 (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E31 : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E31 →
      IsCorner31Bounded E31 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let μ₀ := mu0 bStar beta ε₁ ε₂
      let T := bakhvalovMesh N tau p delta μ₀ (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (partialDerivX (fun q ↦ E31 q - T.lagrangeInterp k E31 q)) ≤
        C * (μ₀ ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          μ₀ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hsymm⟩ :=
    symm_e31_dx_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  exact ⟨C, hC, fun hε₂ hmesh hv hbnd ↦
    hsymm (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le hv hbnd⟩

/-- Directional `∂_x` Lagrange interpolation error bound for the top-left corner layer `E₃₄` in
  Lemma 9 (`\label{interpolation-H-nome}`):
  `‖(E₃₄ - E₃₄^I)_x‖_{L^2((0, 1)²)} ≤ C (μ₀^{1/2} ε₁^{1/4} N^{-k} + μ₀ N^{-(k+1)})`. -/
theorem lemma9_directional_dx_e34 (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E34 : ℝ × ℝ → ℝ},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E34 →
      IsCorner34Bounded E34 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let μ₀ := mu0 bStar beta ε₁ ε₂
      let T := bakhvalovMesh N tau p delta μ₀ (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (partialDerivX (fun q ↦ E34 q - T.lagrangeInterp k E34 q)) ≤
        C * (μ₀ ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          μ₀ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC, he31⟩ :=
    lemma9_directional_dx_e31 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  refine ⟨C, hC, fun hε₂ hmesh hv hbnd ↦ ?_⟩
  dsimp only
  rw [bakhvalov_interp_dx_reflectY hmesh.four_dvd hmesh.N_pos hk (isRegular_bakhvalovMesh hmesh)]
  exact he31 hε₂ hmesh (hv.comp contDiff_reflectY) (isCorner34Bounded_iff_comp_reflectY.mp hbnd)

/-- Combined Lemma 9 (`\label{interpolation-H-nome}`) directional `∂_x` Lagrange interpolation
  error bounds across `d.E10`, `d.E20`, `d.E21`, `d.E31`, and `d.E34` of a `NineTermDecomp` with a
  single uniform constant `C > 0` independent of `N`, `ε₁`, and `ε₂`. -/
theorem lemma9_directional_dx_bounds (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let μ₀ := mu0 bStar beta ε₁ ε₂
      let μ₁ := mu1 lam beta ε₁ ε₂
      let T := bakhvalovMesh N tau p delta μ₀ μ₁ ε₁
      l2Norm (partialDerivX (fun q ↦ d.E10 q - T.lagrangeInterp k d.E10 q)) ≤
          C * (μ₀ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            μ₀ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        l2Norm (partialDerivX (fun q ↦ d.E20 q - T.lagrangeInterp k d.E20 q)) ≤
          C * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        l2Norm (partialDerivX (fun q ↦ d.E21 q - T.lagrangeInterp k d.E21 q)) ≤
          C * (ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        l2Norm (partialDerivX (fun q ↦ d.E31 q - T.lagrangeInterp k d.E31 q)) ≤
          C * (μ₀ ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            μ₀ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        l2Norm (partialDerivX (fun q ↦ d.E34 q - T.lagrangeInterp k d.E34 q)) ≤
          C * (μ₀ ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            μ₀ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C₁, hC₁, he10⟩ := lemma9_directional_dx_e10 k tau p delta C_u hk htau hp0 hdelta hCu
  obtain ⟨C₂, hC₂, he20⟩ :=
    lemma9_directional_dx_e20 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C₃, hC₃, he21⟩ :=
    lemma9_directional_dx_e21 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C₄, hC₄, he31⟩ :=
    lemma9_directional_dx_e31 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C₅, hC₅, he34⟩ :=
    lemma9_directional_dx_e34 k tau p delta bStar lam beta C_u hk htau hp0 hdelta hlam hlb hbeta hCu
  set C := C₁ + C₂ + C₃ + C₄ + C₅
  refine ⟨C, by positivity, fun {N ε₁ ε₂ d} hε₂ hmesh hsm hbnd ↦ ?_⟩
  rcases hsm with ⟨_, s10, _, s20, s21, s31, _, _, s34⟩
  rw [NineTermDecomp.hasComponentBounds_iff] at hbnd
  rcases hbnd with ⟨_, b10, _, b20, b21, b31, _, _, b34⟩
  have hm0 : 0 ≤ mu0 bStar beta ε₁ ε₂ := hmesh.mu0_pos.le
  have hε1 : 0 ≤ ε₁ := hmesh.eps1_pos.le
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hr10 : 0 ≤ (mu0 bStar beta ε₁ ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
      mu0 bStar beta ε₁ ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by positivity
  have hr2 : 0 ≤ ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
      (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by positivity
  have hr3 : 0 ≤ (mu0 bStar beta ε₁ ε₂) ^ (1 / 2 : ℝ) * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
      mu0 bStar beta ε₁ ε₂ * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by positivity
  exact ⟨(he10 hmesh s10 b10).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr10),
    (he20 hε₂ hmesh s20 b20).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr2),
    (he21 hε₂ hmesh s21 b21).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr2),
    (he31 hε₂ hmesh s31 b31).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr3),
    (he34 hε₂ hmesh s34 b34).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr3)⟩

end Lemma9DirectionalBounds

/-! ### 2. Erratum 2 Counterexample to the Printed `E₁₀` Rate in Lemma 9 -/

section PrintedE10Counterexample

private lemma lagrangeInterp1D_one_eq_affine {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (x : ℝ) :
    lagrangeInterp1D 1 a b f x = f a + ((f b - f a) / (b - a)) * (x - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set c₁ : ℝ := (f b - f a) / (b - a)
  set c₀ : ℝ := f a - c₁ * a
  let P : Polynomial ℝ := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
  have hPeval : ∀ t : ℝ, P.eval t = c₀ + c₁ * t := fun t ↦ by simp [P]
  have hPa : P.eval a = f a := by rw [hPeval]; dsimp [c₀]; ring
  have hPb : P.eval b = f b := by rw [hPeval]; dsimp [c₀, c₁]; field_simp [hba]; ring
  have hdeg : P ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.degree_C_le.trans (by norm_num)
    · exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans (by norm_num))
  have hnodes : ∀ s : Fin 2, f (localNode 1 a b s) = P.eval (localNode 1 a b s) := fun s ↦ by
    fin_cases s
    · change f (localNode 1 a b 0) = P.eval (localNode 1 a b 0)
      rw [localNode_zero, hPa]
    · change f (localNode 1 a b (Fin.last 1)) = P.eval (localNode 1 a b (Fin.last 1))
      rw [localNode_last le_rfl, hPb]
  have heq : lagrangeInterp1D 1 a b f x = lagrangeInterp1D 1 a b P.eval x := by
    rw [lagrangeInterp1D_def, lagrangeInterp1D_def]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hnodes s]
  rw [heq, lagrangeInterp1D_eval_poly 1 hab.ne P hdeg x, hPeval]
  dsimp [c₀, c₁]; ring

private lemma partialDerivX_lagrangeInterp2D_one_fst {ax bx ay by_ : ℝ} (hx : ax < bx)
    (f : ℝ → ℝ) :
    ∃ c₁ : ℝ, ∀ p : ℝ × ℝ,
      partialDerivX (lagrangeInterp2D 1 ax bx ay by_ (fun q ↦ f q.1)) p = c₁ := by
  refine ⟨(f bx - f ax) / (bx - ax), fun p ↦ ?_⟩
  have hfn : lagrangeInterp2D 1 ax bx ay by_ (fun q ↦ f q.1) =
      fun q : ℝ × ℝ ↦ f ax + ((f bx - f ax) / (bx - ax)) * (q.1 - ax) := by
    ext q
    have hmul : (fun r : ℝ × ℝ ↦ f r.1) = fun r : ℝ × ℝ ↦ f r.1 * (fun _ : ℝ ↦ 1) r.2 := by
      ext; simp
    rw [hmul, lagrangeInterp2D_mul_prod 1 ax bx ay by_ f (fun _ ↦ 1) q, lagrangeInterp1D_const,
      mul_one, lagrangeInterp1D_one_eq_affine hx]
  rw [hfn, partialDerivX_def]
  exact (((((hasDerivAt_id' p.1).sub_const ax).const_mul _).const_add (f ax)).congr_deriv
    (by ring)).deriv

private lemma oscillation_sq_integral_ge {a b U L : ℝ} (hab : a < b) (hUL : L ≤ U)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hleft : ∀ x ∈ Set.Icc a (a + (b - a) / 4), U ≤ g x)
    (hright : ∀ x ∈ Set.Icc (a + 3 * (b - a) / 4) b, g x ≤ L) (c₁ : ℝ) :
    (b - a) * (U - L) ^ 2 / 16 ≤ ∫ x in a..b, (g x - c₁) ^ 2 := by
  set h := b - a
  have hh : 0 < h := sub_pos.mpr hab
  set x₁ := a + h / 4
  set x₂ := a + 3 * h / 4
  have hcont_sq : Continuous (fun x ↦ (g x - c₁) ^ 2) := (hg.sub continuous_const).pow 2
  by_cases hc : c₁ ≤ (U + L) / 2
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) a x₁)
      (hcont_sq.intervalIntegrable (μ := volume) x₁ b)).symm
    have hnonneg : 0 ≤ ∫ x in x₁..b, (g x - c₁) ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp [x₁, h]; linarith) fun _ _ ↦ sq_nonneg _
    have hmono : (∫ x in a..x₁, ((U - L) / 2) ^ 2) ≤ ∫ x in a..x₁, (g x - c₁) ^ 2 :=
      intervalIntegral.integral_mono_on (by dsimp [x₁, h]; linarith)
        (continuous_const.intervalIntegrable (μ := volume) a x₁)
        (hcont_sq.intervalIntegrable (μ := volume) a x₁) fun x hx ↦
          pow_le_pow_left₀ (by linarith) (by linarith [hleft x hx]) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [show (x₁ - a) * ((U - L) / 2) ^ 2 = (b - a) * (U - L) ^ 2 / 16 by
      dsimp [x₁, h]; ring]
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) a x₂)
      (hcont_sq.intervalIntegrable (μ := volume) x₂ b)).symm
    have hnonneg : 0 ≤ ∫ x in a..x₂, (g x - c₁) ^ 2 :=
      intervalIntegral.integral_nonneg (by dsimp [x₂, h]; linarith) fun _ _ ↦ sq_nonneg _
    have hmono : (∫ x in x₂..b, ((U - L) / 2) ^ 2) ≤ ∫ x in x₂..b, (g x - c₁) ^ 2 :=
      intervalIntegral.integral_mono_on (by dsimp [x₂, h]; linarith)
        (continuous_const.intervalIntegrable (μ := volume) x₂ b)
        (hcont_sq.intervalIntegrable (μ := volume) x₂ b) fun x hx ↦ by
          rw [show (g x - c₁) ^ 2 = (c₁ - g x) ^ 2 by ring]
          exact pow_le_pow_left₀ (by linarith) (by linarith [hright x hx]) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [show (b - x₂) * ((U - L) / 2) ^ 2 = (b - a) * (U - L) ^ 2 / 16 by
      dsimp [x₂, h]; ring]

private lemma log_div_le_of_rpow_ge_local {x B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hge : B ^ (4 : ℝ) ≤ x ^ (3 : ℝ)) : Real.log x / x ≤ 4 / B := by
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
    rw [Real.log_rpow hx] at h1; linarith
  have hB_le : B ≤ x ^ (3 / 4 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hB.le, ← Real.rpow_mul hx.le] at h2; norm_num at h2; exact h2
  have hrew : x ^ (1 / 4 : ℝ) / x = (x ^ (3 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hx.le, div_eq_mul_inv, show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hx]; congr 1; norm_num
  have hdiv : Real.log x / x ≤ 4 * (x ^ (3 / 4 : ℝ))⁻¹ :=
    (div_le_div_of_nonneg_right hlog hx.le).trans_eq (by rw [mul_div_assoc, hrew])
  linarith [inv_anti₀ hB hB_le, show 4 * B⁻¹ = 4 / B by rw [div_eq_mul_inv]]

private lemma example_counterexample_params {m : ℕ} (hm1000 : 1000 ≤ m) :
    let N : ℕ := 8 * m
    let ε₁ : ℝ := (1 / 3 : ℝ) * ((N : ℝ)⁻¹) ^ 2
    let ε₂ : ℝ := (1 / 3 : ℝ) * (N : ℝ)⁻¹
    InExampleParamRange ε₁ ε₂ ∧
      mu0 2 1 ε₁ ε₂ = (N : ℝ) ∧
      IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4)
        (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ := by
  intro N ε₁ ε₂
  have hN8000 : 8000 ≤ N := by dsimp [N]; omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNi_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hNi_le : (N : ℝ)⁻¹ ≤ 1 / 1000 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1000) (by exact_mod_cast (by omega : 1000 ≤ N))).trans_eq
      (by norm_num)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε₁_le : ε₁ ≤ (10 : ℝ) ^ (-6 : ℤ) := by
    have hsq : ((N : ℝ)⁻¹) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hNi_pos.le hNi_le 2
    dsimp [ε₁]; linarith [show (1 / 3 : ℝ) * (1 / 1000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (-6 : ℤ) by norm_num]
  have hε₂_le : ε₂ ≤ (10 : ℝ) ^ (-3 : ℤ) := by
    dsimp [ε₂]; linarith [show (1 / 3 : ℝ) * (1 / 1000 : ℝ) ≤ (10 : ℝ) ^ (-3 : ℤ) by norm_num]
  have hR : InExampleParamRange ε₁ ε₂ :=
    inExampleParamRange_iff.mpr ⟨hε₁_pos, hε₁_le, hε₂_pos, hε₂_le⟩
  have hmu0 : mu0 2 1 ε₁ ε₂ = (N : ℝ) := by
    rw [mu0_def]
    have hrad : (ε₂ * 2) ^ 2 + 4 * ε₁ * 1 = ((4 / 3 : ℝ) * (N : ℝ)⁻¹) ^ 2 := by
      dsimp [ε₁, ε₂]; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    dsimp [ε₁, ε₂]; field_simp [hNpos.ne']; ring
  refine ⟨hR, hmu0, ?_⟩
  rw [maxB_exampleCoeffs, isBakhvalovMeshParams_iff]
  have hsε_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
  have hsε_le : Real.sqrt ε₁ ≤ 1 / 1000 :=
    (Real.sqrt_le_sqrt (hε₁_le.trans_eq (by norm_num :
      (10 : ℝ) ^ (-6 : ℤ) = (1 / 1000 : ℝ) ^ 2))).trans_eq (Real.sqrt_sq (by norm_num))
  have hm01 : mu0 2 1 ε₁ ε₂ ≤ mu1 1 1 ε₁ ε₂ :=
    mu0_le_mu1 hε₁_pos hε₂_pos.le zero_lt_one (by norm_num) zero_lt_one
  have h400_mu0 : (400 : ℝ) ≤ mu0 2 1 ε₁ ε₂ := by
    rw [hmu0]; exact_mod_cast (by omega : 400 ≤ N)
  have hm0_pos : 0 < mu0 2 1 ε₁ ε₂ := by linarith
  have hm1_pos : 0 < mu1 1 1 ε₁ ε₂ := hm0_pos.trans_le hm01
  have hsigX : ∀ μ : ℝ, (400 : ℝ) ≤ μ → sigmaX 2 (1 / 2) μ ≤ 1 / 4 := fun μ hμ ↦ by
    rw [sigmaX_def, show (2 : ℝ) / ((1 / 2) * μ) * Real.log μ = 4 * (Real.log μ / μ) by ring]
    linarith [log_div_le_of_rpow_ge_local (by linarith) (by norm_num : (0 : ℝ) < 64)
      ((by norm_num : (64 : ℝ) ^ (4 : ℝ) ≤ (400 : ℝ) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hμ (by norm_num)))]
  have hsigY : sigmaY 2 (1 / 4) ε₁ ≤ 1 / 4 := by
    rw [sigmaY_eq_sigmaX, sigmaX_def,
      show (2 : ℝ) / ((1 / 4) * (Real.sqrt ε₁)⁻¹) * Real.log (Real.sqrt ε₁)⁻¹ =
        8 * (Real.log (Real.sqrt ε₁)⁻¹ / (Real.sqrt ε₁)⁻¹) by ring]
    linarith [log_div_le_of_rpow_ge_local (inv_pos.mpr hsε_pos) (by norm_num : (0 : ℝ) < 128)
      ((by norm_num : (128 : ℝ) ^ (4 : ℝ) ≤ (1000 : ℝ) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) (by linarith [inv_anti₀ hsε_pos hsε_le]) (by norm_num)))]
  exact ⟨by omega, ⟨2 * m, by dsimp [N]; omega⟩, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, hε₁_pos, by linarith, hm0_pos, hm1_pos, inv_anti₀ hm0_pos hm01,
    by rw [hmu0], hsigX _ h400_mu0, hsigX _ (h400_mu0.trans hm01), hsigY⟩

private lemma exp_neg_N_bakhvalovX_eighth_ge {m : ℕ} (hm : 1 ≤ m) (mu1Val : ℝ) :
    let N : ℕ := 8 * m
    (1 / 16 : ℝ) ≤ Real.exp (-(N : ℝ) * bakhvalovX N 2 (1 / 2) (N : ℝ) mu1Val m) := by
  intro N
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; omega)
  have hdiv : (m : ℝ) / (N : ℝ) = 1 / 8 := by dsimp [N]; push_cast; field_simp [hm_pos.ne']
  set d : ℝ := 1 - 4 * (1 - (N : ℝ)⁻¹) * ((m : ℝ) / (N : ℝ))
  have hd_half : (1 / 2 : ℝ) ≤ d := by
    dsimp [d]; rw [hdiv]; linarith [inv_pos.mpr hN_pos]
  have hd_pos : 0 < d := by linarith
  rw [bakhvalovX_eq_left (by dsimp [N]; omega : m ≤ N / 4), phiBakhvalov0_def]
  change (1 / 16 : ℝ) ≤ Real.exp (-(N : ℝ) * ((2 / ((1 / 2) * (N : ℝ))) * -Real.log d))
  have harg : -(N : ℝ) * ((2 / ((1 / 2) * (N : ℝ))) * -Real.log d) =
      (4 : ℕ) * Real.log d := by push_cast; field_simp [hN_pos.ne']; ring
  rw [harg, Real.exp_nat_mul, Real.exp_log hd_pos]
  exact (by norm_num : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4).trans_le
    (pow_le_pow_left₀ (by norm_num) hd_half 4)

/-- Genuine-carrier counterexample refuting the printed first display
  `‖(E₁₀ - E₁₀^I)_x‖ ≤ C μ₀ N^{-(k+1)}` of Lemma 9 (`\label{interpolation-H-nome}`, line 1687 of
  `arXiv:2011.12718v1`): for fixed smooth coercive PDE coefficients `exampleCoeffs` and standing
  mesh/regime parameters (`k = 1`, `τ = 2`, `p = 1/2`, `k₀ = 1/4`, `δ = 1/4`, `λ = β = γ = 1`,
  `C_u = 1`), and for every real constant `C`, there exist `N` and `(ε₁, ε₂) ∈ InExampleParamRange`
  satisfying all standing BVP, Assumption 1, and Bakhvalov-mesh hypotheses such that the `E₁₀`
  layer component of `exampleDecomp ε₁ ε₂` strictly violates `C μ₀ N^{-(k+1)}`. -/
theorem counterexample_lemma9_printed_e10_bound :
    ∃ (M : TwoParamCoeffs) (k : ℕ) (tau p k0 delta lam beta gamma C_u : ℝ),
      ContDiff ℝ ⊤ M.b ∧ ContDiff ℝ ⊤ M.c ∧
      1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) ≤ tau ∧ 0 < p ∧ p < 1 ∧ 0 < delta ∧
      0 < lam ∧ 0 < beta ∧ 0 < gamma ∧ 0 ≤ C_u ∧
      ∀ C : ℝ, ∃ (N : ℕ) (ε₁ ε₂ : ℝ) (f u : ℝ × ℝ → ℝ) (d : NineTermDecomp),
        InExampleParamRange ε₁ ε₂ ∧
        0 < ε₂ ∧
        M.IsCoerciveCoeffs lam beta gamma ε₂ ∧
        IsZeroAtCorners f ∧
        M.IsClassicalSolution ε₁ ε₂ f u ∧
        IsAssumption1Regime M p k0 beta delta ε₂ ∧
        d.IsAssumption1 M u k p lam beta ε₁ ε₂ delta C_u ∧
        IsBakhvalovMeshParams N k tau p delta
          (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ ∧
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E10 ∧
        IsExpLeftBounded d.E10 k p (mu0 M.maxB beta ε₁ ε₂) C_u ∧
        C * (mu0 M.maxB beta ε₁ ε₂) * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) <
          l2Norm (partialDerivX
            (fun q ↦ d.E10 q - (M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂).lagrangeInterp k
              d.E10 q)) := by
  refine ⟨exampleCoeffs, 1, 2, 1 / 2, 1 / 4, 1 / 4, 1, 1, 1, 1,
    contDiff_exampleB, contDiff_exampleC, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_le_one, fun C ↦ ?_⟩
  set Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set m : ℕ := max 1000 (Nat.ceil (2097152 * Cpos ^ 2) + 1)
  have hm1000 : 1000 ≤ m := le_max_left _ _
  set N : ℕ := 8 * m
  set ε₁ : ℝ := (1 / 3 : ℝ) * ((N : ℝ)⁻¹) ^ 2
  set ε₂ : ℝ := (1 / 3 : ℝ) * (N : ℝ)⁻¹
  have hparams : InExampleParamRange ε₁ ε₂ ∧ mu0 2 1 ε₁ ε₂ = (N : ℝ) ∧
      IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4)
        (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ :=
    example_counterexample_params hm1000
  rcases hparams with ⟨hR, hmu0, hpar⟩
  rcases hR.full_benchmark_verification 1 with ⟨hco, hcorn, hsol, hreg, hassump⟩
  have hsm10 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (exampleDecomp ε₁ ε₂).E10 :=
    (smoothComponents_exampleDecomp 1 ε₁ ε₂).2.1
  have hbnd10 : IsExpLeftBounded (exampleDecomp ε₁ ε₂).E10 1 (1 / 2)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) 1 :=
    (NineTermDecomp.hasComponentBounds_iff.mp
      (NineTermDecomp.isAssumption1_iff.mp hassump).2.2).2.1
  refine ⟨N, ε₁, ε₂, exampleRHS ε₁ ε₂, exampleExactSol ε₁ ε₂, exampleDecomp ε₁ ε₂,
    hR, hR.eps2_pos, hco, hcorn, hsol, hreg, hassump, hpar, hsm10, hbnd10, ?_⟩
  set T : TensorMesh := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4) (N : ℝ) (mu1 1 1 ε₁ ε₂) ε₁ := by
    dsimp [T]; rw [TwoParamCoeffs.bakhvalovMesh_def, maxB_exampleCoeffs, hmu0]
  have hparN : IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4) (N : ℝ) (mu1 1 1 ε₁ ε₂) ε₁ := by
    simpa only [maxB_exampleCoeffs, hmu0] using hpar
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hparN
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; omega)
  set A₀ : ℝ := (1 / 4 : ℝ) * (1 + Real.exp (-1 / Real.sqrt ε₁))
  have hA₀_ge : (1 / 4 : ℝ) ≤ A₀ := by dsimp [A₀]; linarith [Real.exp_pos (-1 / Real.sqrt ε₁)]
  have hA₀_pos : 0 < A₀ := by linarith
  set f1 : ℝ → ℝ := fun x ↦ -A₀ * Real.exp (-(N : ℝ) * x)
  have hE10_eq : (exampleDecomp ε₁ ε₂).E10 = fun q : ℝ × ℝ ↦ f1 q.1 := by
    have hproj : (exampleDecomp ε₁ ε₂).E10 =
        fun q : ℝ × ℝ ↦ exampleX10 ε₁ ε₂ q.1 * exampleYS ε₁ q.2 := rfl
    rw [hproj]; ext q
    rw [exampleX10_def, exampleYS_apply, hmu0]; dsimp [f1, A₀]; ring
  have hderiv_f1 : ∀ x : ℝ, deriv f1 x = A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * x) := fun x ↦ by
    dsimp [f1]
    exact (((((hasDerivAt_id' x).const_mul (-(N : ℝ))).exp).const_mul (-A₀)).congr_deriv
      (by ring)).deriv
  have hdX_E10 : ∀ p : ℝ × ℝ,
      partialDerivX (exampleDecomp ε₁ ε₂).E10 p = A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * p.1) :=
    fun p ↦ by rw [hE10_eq, partialDerivX_def, hderiv_f1]
  have hcell_ge : ∀ i < m, ∀ j < N,
      (1 / 262144 : ℝ) * ((N : ℝ)⁻¹) ^ 2 * T.hy j ≤
        l2NormSqOn (T.rect i j) (partialDerivX
          (fun q ↦ (exampleDecomp ε₁ ε₂).E10 q - T.lagrangeInterp 1 (exampleDecomp ε₁ ε₂).E10 q)) :=
    fun i him j hjN ↦ by
      have hiN : i < T.N := by rw [hTN]; dsimp [N]; omega
      have hjTN : j < T.N := by rw [hTN]; exact hjN
      have hx_lt : T.x i < T.x (i + 1) := hT.x_lt_x (lt_add_one i) hiN
      have hy_lt : T.y j < T.y (j + 1) := hT.y_lt_y (lt_add_one j) hjTN
      obtain ⟨c₁, hc₁⟩ :=
        partialDerivX_lagrangeInterp2D_one_fst (ay := T.y j) (by_ := T.y (j + 1)) hx_lt f1
      rw [cell_dx_err_eq_local hT le_rfl hiN hjTN (hsm10.of_le (by norm_num))]
      have hcongr : l2NormSqOn (rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1)))
          (fun p ↦ partialDerivX (exampleDecomp ε₁ ε₂).E10 p -
            partialDerivX (lagrangeInterp2D 1 (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1))
              (exampleDecomp ε₁ ε₂).E10) p) =
          T.hy j * ∫ x in T.x i..T.x (i + 1),
            (A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * x) - c₁) ^ 2 := by
        have hfn : (fun p : ℝ × ℝ ↦ partialDerivX (exampleDecomp ε₁ ε₂).E10 p -
            partialDerivX (lagrangeInterp2D 1 (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1))
              (exampleDecomp ε₁ ε₂).E10) p) =
            fun p : ℝ × ℝ ↦ A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * p.1) - c₁ := by
          ext p; rw [hdX_E10 p, hE10_eq, hc₁ p]
        have hint : IntegrableOn
            (fun p : ℝ × ℝ ↦ (A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * p.1) - c₁) ^ 2)
            (rectSet (T.x i) (T.x (i + 1)) (T.y j) (T.y (j + 1))) :=
          (((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_fst))).sub continuous_const).pow
            2).continuousOn.integrableOn_compact (isCompact_rectSet _ _ _ _)
        rw [hfn, l2NormSqOn_def, setIntegral_rectSet_eq_iterated hx_lt.le hy_lt.le hint]
        simp only [intervalIntegral.integral_const, smul_eq_mul, ← TensorMesh.hy_def]
        rw [intervalIntegral.integral_const_mul]
      rw [hcongr]
      set h := T.x (i + 1) - T.x i
      have hh_eq : h = T.hx i := (TensorMesh.hx_def T i).symm
      have hh_ge : ((N : ℝ)⁻¹) ^ 2 ≤ h := by
        rw [hh_eq, hT_eq]
        have h0 := hx_zero_ge hparN
        have hmono := hx_mono_left hparN (Nat.zero_le i) (by dsimp [N]; omega)
        have h14 : ((N : ℝ)⁻¹) ^ 2 ≤
            (7 * 2 / (2 * (1 / 2 : ℝ))) * ((N : ℝ) : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
          rw [sq]; nlinarith [mul_nonneg (inv_nonneg.mpr hNpos.le) (inv_nonneg.mpr hNpos.le)]
        exact h14.trans (h0.trans hmono)
      set x₁ := T.x i + h / 4
      set x₂ := T.x i + 3 * h / 4
      set g : ℝ → ℝ := fun x ↦ A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * x)
      have hg_anti : ∀ u v : ℝ, u ≤ v → g v ≤ g u := fun u v huv ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      have hosc := oscillation_sq_integral_ge hx_lt
        (hg_anti x₁ x₂ (by dsimp [x₁, x₂]; linarith [sub_pos.mpr hx_lt]))
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        (fun x hx ↦ hg_anti x x₁ hx.2) (fun x hx ↦ hg_anti x₂ x hx.1) c₁
      have hexp_b : (1 / 16 : ℝ) ≤ Real.exp (-(N : ℝ) * T.x (i + 1)) := by
        have hxm : T.x (i + 1) ≤ T.x m := hT.x_le_x (by omega) (by rw [hTN]; dsimp [N]; omega)
        have hxm_eq : T.x m = bakhvalovX N 2 (1 / 2) (N : ℝ) (mu1 1 1 ε₁ ε₂) m := by
          rw [hT_eq, bakhvalovMesh_x]
        exact (exp_neg_N_bakhvalovX_eighth_ge (by omega : 1 ≤ m) (mu1 1 1 ε₁ ε₂)).trans
          (hxm_eq ▸ Real.exp_le_exp.mpr (by nlinarith))
      have hgap : (1 / 128 : ℝ) ≤ g x₁ - g x₂ := by
        have hdiff : g x₁ - g x₂ =
            A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * x₂) * (Real.exp ((N : ℝ) * (h / 2)) - 1) := by
          dsimp [g, x₁, x₂]
          rw [show -(N : ℝ) * (T.x i + h / 4) = -(N : ℝ) * (T.x i + 3 * h / 4) + (N : ℝ) * (h / 2)
            by ring, Real.exp_add]
          ring
        have hexp_x2 : (1 / 16 : ℝ) ≤ Real.exp (-(N : ℝ) * x₂) :=
          hexp_b.trans (Real.exp_le_exp.mpr
            (by dsimp [x₂, h]; nlinarith [sub_pos.mpr hx_lt]))
        have hexp_h : (N : ℝ) * (h / 2) ≤ Real.exp ((N : ℝ) * (h / 2)) - 1 := by
          linarith [Real.add_one_le_exp ((N : ℝ) * (h / 2))]
        have hNh : 1 ≤ (N : ℝ) ^ 2 * h := by
          have h1 := mul_le_mul_of_nonneg_left hh_ge (sq_nonneg (N : ℝ))
          rwa [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hNpos.ne')] at h1
        have hp1 : (1 / 64 : ℝ) * (N : ℝ) ≤ A₀ * (N : ℝ) * Real.exp (-(N : ℝ) * x₂) := by
          have := mul_le_mul hA₀_ge hexp_x2 (by norm_num) hA₀_pos.le
          nlinarith
        have hp2 := mul_le_mul hp1 hexp_h (by positivity) (by positivity)
        rw [hdiff]
        exact (by nlinarith : (1 / 128 : ℝ) ≤ ((1 / 64 : ℝ) * (N : ℝ)) * ((N : ℝ) * (h / 2))).trans
          hp2
      have hint_ge : (1 / 262144 : ℝ) * ((N : ℝ)⁻¹) ^ 2 ≤ ∫ x in T.x i..T.x (i + 1),
          (g x - c₁) ^ 2 := by
        have hsq_gap : (1 / 128 : ℝ) ^ 2 ≤ (g x₁ - g x₂) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hgap 2
        have hprod := mul_le_mul hh_ge hsq_gap (by norm_num) (sub_pos.mpr hx_lt).le
        exact (by linarith : (1 / 262144 : ℝ) * ((N : ℝ)⁻¹) ^ 2 ≤
          ((N : ℝ)⁻¹) ^ 2 * (1 / 128 : ℝ) ^ 2 / 16).trans
          ((div_le_div_of_nonneg_right hprod (by norm_num)).trans hosc)
      exact (mul_comm _ (T.hy j)).trans_le
        (mul_le_mul_of_nonneg_left hint_ge (hT.hy_pos hjTN).le)
  set e := fun q ↦ (exampleDecomp ε₁ ε₂).E10 q - T.lagrangeInterp 1 (exampleDecomp ε₁ ε₂).E10 q
  have hcol : ∀ i ∈ Finset.range m,
      (1 / 262144 : ℝ) * ((N : ℝ)⁻¹) ^ 2 ≤
        ∑ j ∈ Finset.range T.N, l2NormSqOn (T.rect i j) (partialDerivX e) := fun i hi ↦ by
    have him := Finset.mem_range.mp hi
    have hle := Finset.sum_le_sum fun j hj ↦
      hcell_ge i him j (hTN ▸ Finset.mem_range.mp hj)
    rwa [← Finset.mul_sum, hT.sum_hy_eq_one, mul_one] at hle
  have hl2Sq_ge : (1 / 2097152 : ℝ) * (N : ℝ)⁻¹ ≤ l2NormSq (partialDerivX e) := by
    rw [(interp_err_cell_sums hT le_rfl hsm10).2.1]
    have hsub : Finset.range m ⊆ Finset.range T.N := by
      rw [hTN]; exact Finset.range_mono (by dsimp [N]; omega)
    have h1 := (Finset.sum_le_sum hcol).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ l2NormSqOn_nonneg _ _)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hm_eq : (m : ℝ) * ((1 / 262144 : ℝ) * ((N : ℝ)⁻¹) ^ 2) =
        (1 / 2097152 : ℝ) * (N : ℝ)⁻¹ := by
      have hNm : (N : ℝ) = 8 * (m : ℝ) := by dsimp [N]; push_cast; ring
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hNm]; field_simp [hm_ne]; ring
    exact hm_eq.symm.trans_le h1
  have hm_gt : 2097152 * Cpos ^ 2 < (N : ℝ) := by
    have h1 : 2097152 * Cpos ^ 2 ≤ (Nat.ceil (2097152 * Cpos ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2097152 * Cpos ^ 2) + 1 ≤ N := by
      have : Nat.ceil (2097152 * Cpos ^ 2) + 1 ≤ m := le_max_right _ _
      dsimp [N]; omega
    have h3 : ((Nat.ceil (2097152 * Cpos ^ 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have hsq_lt : (Cpos * (N : ℝ)⁻¹) ^ 2 < l2NormSq (partialDerivX e) := by
    have hmul := mul_lt_mul_of_pos_right hm_gt
      (by positivity : 0 < (1 / 2097152 : ℝ) * ((N : ℝ)⁻¹) ^ 2)
    have hlhs : (2097152 * Cpos ^ 2) * ((1 / 2097152 : ℝ) * ((N : ℝ)⁻¹) ^ 2) =
        (Cpos * (N : ℝ)⁻¹) ^ 2 := by ring
    have hrhs : (N : ℝ) * ((1 / 2097152 : ℝ) * ((N : ℝ)⁻¹) ^ 2) =
        (1 / 2097152 : ℝ) * (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul.trans_le hl2Sq_ge
  have hrhs_eq : C * (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) ≤
      Cpos * (N : ℝ)⁻¹ := by
    rw [maxB_exampleCoeffs, hmu0, Real.rpow_neg hNpos.le, Real.rpow_natCast]
    have hrew : C * (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = C * (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (inv_nonneg.mpr hNpos.le)
  have hlt_norm : Cpos * (N : ℝ)⁻¹ < l2Norm (partialDerivX e) := by
    rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def,
      ← Real.sqrt_sq (by positivity : 0 ≤ Cpos * (N : ℝ)⁻¹)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact hrhs_eq.trans_lt hlt_norm

end PrintedE10Counterexample

end Papers.arxiv_2011_12718
end
