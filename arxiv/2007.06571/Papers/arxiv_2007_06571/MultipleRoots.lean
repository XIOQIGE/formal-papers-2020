module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, "Inverse Cubic
   Iteration", arXiv:2007.06571v1, https://arxiv.org/abs/2007.06571v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_06571.LocalConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Inverse Cubic Iteration: Multiple Roots, Coincident Residuals, and Higher-Order Remarks

Formalization of Sections 7--8 of Robert M. Corless, *"Inverse Cubic Iteration"*
(`arXiv:2007.06571v1`), covering:

1. **Double-root Q-linear convergence and residual-ratio blowup (Section 7)**:
   - `doubleRootTwo`: the paper's benchmark `f(x) = (x - 2) ^ 2` with double root `r = 2`;
   - `iciOrbit_sub_const_eq`: translation equivariance of `iciOrbit` along non-coincident residual
     steps;
   - `doubleRootTwo_iciOrbit_linear_convergence`: on `𝕜 ∈ {ℝ, ℂ}`, starting from any `x₀ ≠ 2`,
     `iciOrbit` never hits `2`, satisfies `(2 / 5) ≤ ‖x (n + 1) - 2‖ / ‖x n - 2‖` and
     `‖x (n + 1) - 2‖ ≤ (1 / 2) * ‖x n - 2‖` for every `n : ℕ`, and converges to `2` Q-linearly;
   - `doubleRootTwo_half_error_bounds`: explicit Q-linear envelope
     `(3 / 2) * (2 / 5) ^ n ≤ |x n - 2| ≤ (3 / 2) * (1 / 2) ^ n` from `x₀ = 1 / 2`;
   - `doubleRootTwo_residual_ratio_tendsto_atTop`: divergence of `y_{k+2} / (y_{k+1} * y_k) ^ 2`
     to `+∞` as `k → ∞`.
2. **Coincident-residual singularity, guarded non-degeneracy, and inverse quintic order
   (Section 8)**:
   - `iciWeight_denom_eq_zero_of_eq`: vanishing of the ICI weight denominators `(f x₀ - f x₁) ^ 2`
     and `f x₁ - f x₀` whenever `f x₀ = f x₁` (such as `x₀ = x₁ = r` upon convergence);
   - `guardedIciStep_root_stop`, `guardedIciStep_coincident_newton_fallback`, and
     `exists_ball_guardedIciOrbit_nondegenerate`: exact root termination and non-vanishing
     denominators on every active step near a simple root;
   - `inverseQuinticOrder`, `inverseQuinticOrder_sq`, `inverseQuinticOrder_decimal_bounds`:
     order `(3 + √21) / 2 ≈ 3.79` of the two-step inverse quintic Hermite generalization.

## Main declarations

- `doubleRootTwo`, `doubleRootTwo_def`, `iciOrbit_sub_const_eq`,
  `doubleRootTwo_iciOrbit_linear_convergence`, `doubleRootTwo_half_error_bounds`,
  `doubleRootTwo_residual_ratio_tendsto_atTop`
- `iciWeight_denom_eq_zero_of_eq`, `guardedIciStep_root_stop`,
  `guardedIciStep_coincident_newton_fallback`, `exists_ball_guardedIciOrbit_nondegenerate`
- `inverseQuinticOrder`, `inverseQuinticOrder_def`, `inverseQuinticOrder_sq`,
  `inverseQuinticOrder_decimal_bounds`

## Source correspondence

- `InverseCubicIteration.tex`, Section 7 (Multiple roots and
  infinite derivatives) and Section 8 (Where to, next).

## Formalization Notes

See `README.md#formalization-notes` (Section 5) and `ErrataWitnesses.lean`
(`erratum_doubleRootTwo_ten_iterations`) for the Section 7 ten-iteration error estimate on
`doubleRootTwo` from `x₀ = 0.5`.
-/

@[expose] public section

open Filter Metric Topology
open scoped Real
open NumericalAnalysis.NonlinearEquations

namespace Papers.arxiv_2007_06571

/-! ### 1. Double-Root Q-Linear Convergence and Residual Blowup (Section 7) -/

/-- Double-root quadratic benchmark `f(x) = (x - 2) ^ 2` from Section 7. -/
def doubleRootTwo {𝕜 : Type*} [Ring 𝕜] (x : 𝕜) : 𝕜 :=
  (x - 2) ^ 2

/-- Definitional unfolding of `doubleRootTwo`. -/
theorem doubleRootTwo_def {𝕜 : Type*} [Ring 𝕜] (x : 𝕜) :
    doubleRootTwo x = (x - 2) ^ 2 :=
  rfl

private lemma newtonScalarStep_sub_const {𝕜 : Type*} [Field 𝕜] (g g' : 𝕜 → 𝕜) (r x : 𝕜) :
    newtonScalarStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x - r =
      newtonScalarStep g g' (x - r) := by
  simp only [newtonScalarStep_apply]
  ring

private lemma secantScalarStep_sub_const {𝕜 : Type*} [Field 𝕜] (g : 𝕜 → 𝕜) (r x₀ x₁ : 𝕜) :
    secantScalarStep (fun z ↦ g (z - r)) x₀ x₁ - r =
      secantScalarStep g (x₀ - r) (x₁ - r) := by
  simp only [secantScalarStep_apply]
  have h1 : x₁ - x₀ = (x₁ - r) - (x₀ - r) := by ring
  rw [h1]
  ring

private lemma iciStep_sub_const {𝕜 : Type*} [Field 𝕜] (g g' : 𝕜 → 𝕜) (r x₀ x₁ : 𝕜)
    (hy : g (x₀ - r) ≠ g (x₁ - r)) :
    iciStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₀ x₁ - r =
      iciStep g g' (x₀ - r) (x₁ - r) := by
  have hw := iciWeightLeft_add_right_add_secant (K := 𝕜) hy
  rw [iciStep_def, iciStep_def]
  calc
    iciWeightLeft (g (x₀ - r)) (g (x₁ - r)) *
        newtonScalarStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₀ +
      iciWeightRight (g (x₀ - r)) (g (x₁ - r)) *
        newtonScalarStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₁ +
      iciWeightSecant (g (x₀ - r)) (g (x₁ - r)) *
        secantScalarStep (fun z ↦ g (z - r)) x₀ x₁ - r
      = iciWeightLeft (g (x₀ - r)) (g (x₁ - r)) *
          (newtonScalarStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₀ - r) +
        iciWeightRight (g (x₀ - r)) (g (x₁ - r)) *
          (newtonScalarStep (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₁ - r) +
        iciWeightSecant (g (x₀ - r)) (g (x₁ - r)) *
          (secantScalarStep (fun z ↦ g (z - r)) x₀ x₁ - r) := by
            linear_combination r * hw
    _ = iciWeightLeft (g (x₀ - r)) (g (x₁ - r)) * newtonScalarStep g g' (x₀ - r) +
        iciWeightRight (g (x₀ - r)) (g (x₁ - r)) * newtonScalarStep g g' (x₁ - r) +
        iciWeightSecant (g (x₀ - r)) (g (x₁ - r)) * secantScalarStep g (x₀ - r) (x₁ - r) := by
          rw [newtonScalarStep_sub_const, newtonScalarStep_sub_const, secantScalarStep_sub_const]

/-- Translation equivariance of `iciOrbit` along non-coincident residual steps:
`iciOrbit (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₀ n - r = iciOrbit g g' (x₀ - r) n`
whenever `g (iciOrbit g g' (x₀ - r) k) ≠ g (iciOrbit g g' (x₀ - r) (k + 1))` for all `k`. -/
theorem iciOrbit_sub_const_eq {𝕜 : Type*} [Field 𝕜] (g g' : 𝕜 → 𝕜) (r x₀ : 𝕜)
    (hy : ∀ k : ℕ, g (iciOrbit g g' (x₀ - r) k) ≠ g (iciOrbit g g' (x₀ - r) (k + 1))) (n : ℕ) :
    iciOrbit (fun z ↦ g (z - r)) (fun z ↦ g' (z - r)) x₀ n - r =
      iciOrbit g g' (x₀ - r) n := by
  rw [iciOrbit_def, iciOrbit_def]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [iciPairOrbit_one]
    exact newtonScalarStep_sub_const g g' r x₀
  | more k ih0 ih1 =>
    simp only [iciPairOrbit_succ_succ]
    rw [iciStep_sub_const g g' r _ _ (by rw [ih0, ih1]; exact hy k), ih0, ih1]

private lemma doubleRootZero_iciOrbit_bounds {𝕜 : Type*} [RCLike 𝕜] {x₀ : 𝕜} (hx₀ : x₀ ≠ 0) :
    let f : 𝕜 → 𝕜 := fun x ↦ x ^ 2
    let x := iciOrbit f (deriv f) x₀
    (∀ n : ℕ, x n ≠ 0) ∧
    (∀ n : ℕ, (2 / 5 : ℝ) ≤ ‖x (n + 1)‖ / ‖x n‖) ∧
    (∀ n : ℕ, ‖x (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖x n‖) ∧
    Tendsto x atTop (𝓝 0) := by
  intro f x
  have hderiv : ∀ z : 𝕜, deriv f z = 2 * z := by
    intro z
    simp [f]
  have hnewt : ∀ z : 𝕜, z ≠ 0 → newtonScalarStep f (deriv f) z = z / 2 := by
    intro z hz
    rw [newtonScalarStep_apply, hderiv]
    simp only [f]
    field_simp [hz]
    ring
  have hstep_sq : ∀ a b : 𝕜, a ≠ 0 → b ≠ 0 → a ^ 2 ≠ b ^ 2 →
      iciStep f (deriv f) a b =
        a * b * (a ^ 2 + 3 * a * b + b ^ 2) / (2 * (a + b) ^ 3) := by
    intro a b ha hb hab
    have hapb : a + b ≠ 0 := by
      intro h
      apply hab
      calc
        a ^ 2 = a * (a + b) - (a + b) * b + b ^ 2 := by ring
        _ = b ^ 2 := by rw [h, mul_zero, zero_mul, sub_zero, zero_add]
    rw [iciStep_eq_invCubicHermiteZero f (deriv f) hab
      (by simp [hderiv, ha]) (by simp [hderiv, hb]), invCubicHermiteZero_def, hderiv, hderiv]
    simp only [f]
    field_simp [ha, hb, hapb]
    ring
  let rseq : ℕ → ℝ := Nat.rec (1 / 2) fun _ r ↦ (1 + 3 * r + r ^ 2) / (2 * (1 + r) ^ 3)
  have hr_bounds : ∀ n : ℕ, (2 / 5 : ℝ) ≤ rseq n ∧ rseq n ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num [rseq]
    | succ k ih =>
      rcases ih with ⟨hlo, hhi⟩
      change (2 / 5 : ℝ) ≤ (1 + 3 * rseq k + rseq k ^ 2) / (2 * (1 + rseq k) ^ 3) ∧
        (1 + 3 * rseq k + rseq k ^ 2) / (2 * (1 + rseq k) ^ 3) ≤ 1 / 2
      have hden : 0 < 2 * (1 + rseq k) ^ 3 := by positivity
      have hr_nn : 0 ≤ rseq k := by linarith
      have hr2 : rseq k ^ 2 ≤ (1 / 2) * rseq k := by nlinarith
      have hr3 : rseq k ^ 3 ≤ (1 / 4) * rseq k := by nlinarith
      have hr2_nn : 0 ≤ rseq k ^ 2 := sq_nonneg (rseq k)
      have hr3_nn : 0 ≤ rseq k ^ 3 := pow_nonneg hr_nn 3
      have hexp : 2 * (1 + rseq k) ^ 3 = 2 + 6 * rseq k + 6 * rseq k ^ 2 + 2 * rseq k ^ 3 := by
        ring
      rw [le_div_iff₀ hden, div_le_iff₀ hden, hexp]
      constructor <;> linarith
  let φ : ℝ →+* 𝕜 := algebraMap ℝ 𝕜
  have hx_formula : ∀ n : ℕ, x n ≠ 0 ∧ x (n + 1) = φ (rseq n) * x n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx₀, ?_⟩
      change newtonScalarStep f (deriv f) x₀ = φ (1 / 2) * x₀
      rw [hnewt x₀ hx₀, map_div₀ φ 1 2, map_one φ, map_ofNat φ 2]
      ring
    | succ k ih =>
      rcases ih with ⟨hxk_ne, hxk1⟩
      have hrk_pos : (0 : ℝ) < rseq k := by linarith [(hr_bounds k).1]
      have hrk_ne : φ (rseq k) ≠ 0 := by
        simpa only [φ, RCLike.algebraMap_eq_ofReal] using RCLike.ofReal_ne_zero.mpr hrk_pos.ne'
      have hxk1_ne : x (k + 1) ≠ 0 := by
        rw [hxk1]
        exact mul_ne_zero hrk_ne hxk_ne
      refine ⟨hxk1_ne, ?_⟩
      have hrk_lt : rseq k ^ 2 < 1 := by
        have hle := (hr_bounds k).2
        nlinarith [(hr_bounds k).1]
      have hsq_ne : x k ^ 2 ≠ x (k + 1) ^ 2 := by
        rw [hxk1, mul_pow]
        intro heq
        have h1 : x k ^ 2 * (1 - φ (rseq k) ^ 2) = 0 := by linear_combination heq
        have h2 : (1 : ℝ) - rseq k ^ 2 = 0 := by
          rcases mul_eq_zero.mp h1 with hxk0 | hr1
          · exact False.elim (hxk_ne (sq_eq_zero_iff.mp hxk0))
          · have hreal : φ (1 - rseq k ^ 2) = 0 := by
              rw [map_sub φ, map_one φ, map_pow φ]
              exact hr1
            exact RCLike.ofReal_eq_zero.mp
              (by simpa only [φ, RCLike.algebraMap_eq_ofReal] using hreal)
        linarith
      have hstep_val := hstep_sq (x k) (x (k + 1)) hxk_ne hxk1_ne hsq_ne
      have hden1 : (0 : ℝ) < 1 + rseq k := by linarith [(hr_bounds k).1]
      have hd1 : 1 + φ (rseq k) ≠ 0 := by
        have h1 : φ (1 + rseq k) ≠ 0 := by
          simpa only [φ, RCLike.algebraMap_eq_ofReal] using
            RCLike.ofReal_ne_zero.mpr hden1.ne'
        simpa only [map_add φ, map_one φ] using h1
      have hnext_eq : x (k + 1 + 1) = iciStep f (deriv f) (x k) (x (k + 1)) := rfl
      have hr_cast : φ (rseq (k + 1)) =
          (1 + 3 * φ (rseq k) + φ (rseq k) ^ 2) / (2 * (1 + φ (rseq k)) ^ 3) := by
        have hdef : rseq (k + 1) = (1 + 3 * rseq k + rseq k ^ 2) / (2 * (1 + rseq k) ^ 3) := rfl
        rw [hdef, map_div₀ φ, map_add φ, map_add φ, map_mul φ, map_pow φ, map_mul φ, map_pow φ,
          map_add φ, map_one φ, map_ofNat φ 3, map_ofNat φ 2]
      rw [hnext_eq, hstep_val, hxk1, hr_cast]
      field_simp [hxk_ne, hd1]
  have hne_all : ∀ n : ℕ, x n ≠ 0 := fun n ↦ (hx_formula n).1
  have hnorm_phi : ∀ r : ℝ, 0 ≤ r → ‖φ r‖ = r := by
    intro r hr
    simpa only [φ, RCLike.algebraMap_eq_ofReal, abs_of_nonneg hr] using RCLike.norm_ofReal r
  have hratio_ge : ∀ n : ℕ, (2 / 5 : ℝ) ≤ ‖x (n + 1)‖ / ‖x n‖ := by
    intro n
    have hnx : 0 < ‖x n‖ := norm_pos_iff.mpr (hne_all n)
    have hrn_nn : 0 ≤ rseq n := by linarith [(hr_bounds n).1]
    rw [le_div_iff₀ hnx, (hx_formula n).2, norm_mul, hnorm_phi (rseq n) hrn_nn]
    exact mul_le_mul_of_nonneg_right (hr_bounds n).1 hnx.le
  have hratio_le : ∀ n : ℕ, ‖x (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖x n‖ := by
    intro n
    have hrn_nn : 0 ≤ rseq n := by linarith [(hr_bounds n).1]
    rw [(hx_formula n).2, norm_mul, hnorm_phi (rseq n) hrn_nn]
    exact mul_le_mul_of_nonneg_right (hr_bounds n).2 (norm_nonneg _)
  have hnorm_le : ∀ n : ℕ, ‖x n‖ ≤ (1 / 2 : ℝ) ^ n * ‖x 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc
        ‖x (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖x k‖ := hratio_le k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x 0‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x 0‖ := by ring
  have htend : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hnorm_le
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul tendsto_const_nhds
  exact ⟨hne_all, hratio_ge, hratio_le, htend⟩

private lemma deriv_doubleRootTwo {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    deriv (doubleRootTwo : 𝕜 → 𝕜) z = 2 * (z - 2) := by
  have h : HasDerivAt (doubleRootTwo : 𝕜 → 𝕜) (2 * (z - 2)) z := by
    convert ((hasDerivAt_id z).sub_const (2 : 𝕜)).pow 2 using 1
    · rfl
    · simp only [id_eq]; ring
  exact h.deriv

/-- Multiple-root behavior on `doubleRootTwo x = (x - 2) ^ 2` (`𝕜 ∈ {ℝ, ℂ}`):
starting from any `x₀ ≠ 2`, the iterates never hit `2`, converge only Q-linearly with step
error ratios in `[2 / 5, 1 / 2]`, and satisfy `x_n → 2`. -/
theorem doubleRootTwo_iciOrbit_linear_convergence {𝕜 : Type*} [RCLike 𝕜] {x₀ : 𝕜}
    (hx₀ : x₀ ≠ 2) :
    let x := iciOrbit (doubleRootTwo : 𝕜 → 𝕜) (deriv doubleRootTwo) x₀
    (∀ n : ℕ, x n ≠ 2) ∧
    (∀ n : ℕ, (2 / 5 : ℝ) ≤ ‖x (n + 1) - 2‖ / ‖x n - 2‖) ∧
    (∀ n : ℕ, ‖x (n + 1) - 2‖ ≤ (1 / 2 : ℝ) * ‖x n - 2‖) ∧
    Tendsto x atTop (𝓝 2) := by
  intro x
  have hne0 : x₀ - 2 ≠ 0 := sub_ne_zero.mpr hx₀
  have hbase := doubleRootZero_iciOrbit_bounds hne0
  have hderiv_sq : deriv (fun z : 𝕜 ↦ z ^ 2) = fun z ↦ 2 * z := by
    ext z
    simp
  have hderiv_dbl : deriv (doubleRootTwo : 𝕜 → 𝕜) = fun z ↦ 2 * (z - 2) := by
    ext z
    exact deriv_doubleRootTwo z
  rcases hbase with ⟨hb_ne, hb_lo, hb_hi, hb_tend⟩
  have hy_sq : ∀ k : ℕ,
      (fun z : 𝕜 ↦ z ^ 2) (iciOrbit (fun z : 𝕜 ↦ z ^ 2) (fun z : 𝕜 ↦ 2 * z) (x₀ - 2) k) ≠
        (fun z : 𝕜 ↦ z ^ 2)
          (iciOrbit (fun z : 𝕜 ↦ z ^ 2) (fun z : 𝕜 ↦ 2 * z) (x₀ - 2) (k + 1)) := by
    intro k heq
    dsimp only at heq
    have hu_eq : iciOrbit (fun z : 𝕜 ↦ z ^ 2) (fun z : 𝕜 ↦ 2 * z) (x₀ - 2) =
        iciOrbit (fun z : 𝕜 ↦ z ^ 2) (deriv fun z : 𝕜 ↦ z ^ 2) (x₀ - 2) := by
      rw [hderiv_sq]
    rw [hu_eq] at heq
    set u := iciOrbit (fun z : 𝕜 ↦ z ^ 2) (deriv fun z : 𝕜 ↦ z ^ 2) (x₀ - 2)
    have hnorm_sq : ‖u k‖ ^ 2 = ‖u (k + 1)‖ ^ 2 := by
      rw [← norm_pow, ← norm_pow, heq]
    have hpos : 0 < ‖u k‖ := norm_pos_iff.mpr (hb_ne k)
    have hlt : ‖u (k + 1)‖ < ‖u k‖ := (hb_hi k).trans_lt (by linarith)
    have hsq_lt : ‖u (k + 1)‖ ^ 2 < ‖u k‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
    linarith
  have htrans : ∀ n : ℕ, x n - 2 = iciOrbit (fun z : 𝕜 ↦ z ^ 2) (deriv fun z : 𝕜 ↦ z ^ 2)
      (x₀ - 2) n := by
    intro n
    dsimp only [x]
    rw [hderiv_dbl, hderiv_sq]
    exact iciOrbit_sub_const_eq (fun z : 𝕜 ↦ z ^ 2) (fun z : 𝕜 ↦ 2 * z) 2 x₀ hy_sq n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rw [← sub_ne_zero, htrans n]
    exact hb_ne n
  · intro n
    rw [htrans (n + 1), htrans n]
    exact hb_lo n
  · intro n
    rw [htrans (n + 1), htrans n]
    exact hb_hi n
  · have hsub : Tendsto (fun n ↦ x n - 2) atTop (𝓝 0) := by
      simpa only [htrans] using hb_tend
    simpa using hsub.add (tendsto_const_nhds (x := (2 : 𝕜)))

/-- Exact Q-linear envelope `(3 / 2) * (2 / 5) ^ n ≤ |x_n - 2| ≤ (3 / 2) * (1 / 2) ^ n` for
`doubleRootTwo x = (x - 2) ^ 2` initialized at starting guess `x₀ = 1 / 2`. -/
theorem doubleRootTwo_half_error_bounds (n : ℕ) :
    let x := iciOrbit (doubleRootTwo : ℝ → ℝ) (deriv doubleRootTwo) (1 / 2 : ℝ)
    (3 / 2 : ℝ) * (2 / 5 : ℝ) ^ n ≤ |x n - 2| ∧ |x n - 2| ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  intro x
  obtain ⟨hne, hlo, hhi, -⟩ :=
    doubleRootTwo_iciOrbit_linear_convergence (x₀ := (1 / 2 : ℝ)) (by norm_num)
  induction n with
  | zero =>
    have h0 : x 0 = 1 / 2 := iciOrbit_zero _ _ _
    rw [h0]
    norm_num
  | succ k ih =>
    have hpos : 0 < |x k - 2| := abs_pos.mpr (sub_ne_zero.mpr (hne k))
    have hstep_lo : (2 / 5 : ℝ) * |x k - 2| ≤ |x (k + 1) - 2| := by
      have hk : (2 / 5 : ℝ) ≤ ‖x (k + 1) - 2‖ / ‖x k - 2‖ := hlo k
      rw [Real.norm_eq_abs, Real.norm_eq_abs, le_div_iff₀ hpos] at hk
      exact hk
    have hstep_hi : |x (k + 1) - 2| ≤ (1 / 2 : ℝ) * |x k - 2| := by
      have hk : ‖x (k + 1) - 2‖ ≤ (1 / 2 : ℝ) * ‖x k - 2‖ := hhi k
      simpa [Real.norm_eq_abs] using hk
    constructor
    · rw [pow_succ']
      calc
        (3 / 2 : ℝ) * ((2 / 5 : ℝ) * (2 / 5 : ℝ) ^ k)
          = (2 / 5 : ℝ) * ((3 / 2 : ℝ) * (2 / 5 : ℝ) ^ k) := by ring
        _ ≤ (2 / 5 : ℝ) * |x k - 2| := mul_le_mul_of_nonneg_left ih.1 (by norm_num)
        _ ≤ |x (k + 1) - 2| := hstep_lo
    · rw [pow_succ']
      calc
        |x (k + 1) - 2| ≤ (1 / 2 : ℝ) * |x k - 2| := hstep_hi
        _ ≤ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (3 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by ring

/-- Divergence of the normalized residual ratio `y_k / (y_{k-1} * y_{k-2}) ^ 2` to `+∞`
on the double-root benchmark `doubleRootTwo x = (x - 2) ^ 2` for any `x₀ ≠ 2`. -/
theorem doubleRootTwo_residual_ratio_tendsto_atTop {x₀ : ℝ} (hx₀ : x₀ ≠ 2) :
    let x := iciOrbit (doubleRootTwo : ℝ → ℝ) (deriv doubleRootTwo) x₀
    let y : ℕ → ℝ := fun k ↦ doubleRootTwo (x k)
    Tendsto (fun k ↦ y (k + 2) / (y (k + 1) * y k) ^ 2) atTop atTop := by
  intro x y
  obtain ⟨hne, hlo, hhi, htend⟩ := doubleRootTwo_iciOrbit_linear_convergence hx₀
  have hlower : ∀ k : ℕ, (16 / 25 : ℝ) / (x k - 2) ^ 6 ≤ y (k + 2) / (y (k + 1) * y k) ^ 2 := by
    intro k
    have hk0 : x k - 2 ≠ 0 := sub_ne_zero.mpr (hne k)
    have hk1 : x (k + 1) - 2 ≠ 0 := sub_ne_zero.mpr (hne (k + 1))
    have hk2 : x (k + 2) - 2 ≠ 0 := sub_ne_zero.mpr (hne (k + 2))
    have ha0 : 0 < |x k - 2| := abs_pos.mpr hk0
    have ha1 : 0 < |x (k + 1) - 2| := abs_pos.mpr hk1
    have hr1_lo : (2 / 5 : ℝ) ≤ |x (k + 1) - 2| / |x k - 2| := by
      have hk : (2 / 5 : ℝ) ≤ ‖x (k + 1) - 2‖ / ‖x k - 2‖ := hlo k
      simpa [Real.norm_eq_abs] using hk
    have hr1_hi : |x (k + 1) - 2| / |x k - 2| ≤ 1 / 2 := by
      have hk : ‖x (k + 1) - 2‖ ≤ (1 / 2 : ℝ) * ‖x k - 2‖ := hhi k
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hk
      exact (div_le_iff₀ ha0).mpr hk
    have hr2_lo : (2 / 5 : ℝ) ≤ |x (k + 2) - 2| / |x (k + 1) - 2| := by
      have hk : (2 / 5 : ℝ) ≤ ‖x (k + 2) - 2‖ / ‖x (k + 1) - 2‖ := hlo (k + 1)
      simpa [Real.norm_eq_abs] using hk
    have hrew : y (k + 2) / (y (k + 1) * y k) ^ 2 =
        (|x (k + 2) - 2| / |x (k + 1) - 2|) ^ 2 /
          ((|x (k + 1) - 2| / |x k - 2|) ^ 2 * (x k - 2) ^ 6) := by
      simp only [y, doubleRootTwo_def]
      rw [div_pow, div_pow, sq_abs, sq_abs, sq_abs]
      field_simp [hk0, hk1, hk2]
    rw [hrew]
    have hnum_ge : (4 / 25 : ℝ) ≤ (|x (k + 2) - 2| / |x (k + 1) - 2|) ^ 2 := by
      nlinarith
    have hden_le : (|x (k + 1) - 2| / |x k - 2|) ^ 2 * (x k - 2) ^ 6 ≤
        (1 / 4 : ℝ) * (x k - 2) ^ 6 := by
      have hsq : (|x (k + 1) - 2| / |x k - 2|) ^ 2 ≤ 1 / 4 := by
        nlinarith [div_nonneg ha1.le ha0.le]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hden_pos : 0 < (|x (k + 1) - 2| / |x k - 2|) ^ 2 * (x k - 2) ^ 6 := by
      have hr1_pos : 0 < |x (k + 1) - 2| / |x k - 2| := by linarith
      positivity
    have hconst_eq : (16 / 25 : ℝ) / (x k - 2) ^ 6 =
        (4 / 25 : ℝ) / ((1 / 4 : ℝ) * (x k - 2) ^ 6) := by
      field_simp [hk0]
      norm_num
    rw [hconst_eq]
    exact div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
  have hsub_zero : Tendsto (fun k ↦ x k - 2) atTop (𝓝 0) := by
    simpa using htend.sub (tendsto_const_nhds (x := (2 : ℝ)))
  have hpow_zero : Tendsto (fun k ↦ (x k - 2) ^ 6) atTop (𝓝 0) := by
    simpa using hsub_zero.pow 6
  have hpow_nhds : Tendsto (fun k ↦ (x k - 2) ^ 6) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hpow_zero, Eventually.of_forall fun k ↦ ?_⟩
    have hk0 : x k - 2 ≠ 0 := sub_ne_zero.mpr (hne k)
    change 0 < (x k - 2) ^ 6
    positivity
  have hinv_top : Tendsto (fun k ↦ ((x k - 2) ^ 6)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_nhds
  have hbound_top : Tendsto (fun k ↦ (16 / 25 : ℝ) / (x k - 2) ^ 6) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16 / 25) hinv_top
  exact tendsto_atTop_mono hlower hbound_top

/-! ### 2. Coincident-Residual Singularity, Guarded Non-Degeneracy, and Inverse Quintic Order -/

/-- Whenever consecutive residuals coincide (`f x₀ = f x₁`, in particular `x₀ = x₁ = r` upon
convergence), both denominators `(f x₀ - f x₁) ^ 2` and `f x₁ - f x₀` appearing in the unguarded
`iciStep` formula vanish, necessitating stopping criteria such as `guardedIciStep`. -/
theorem iciWeight_denom_eq_zero_of_eq {K : Type*} [Ring K] (f : K → K) {x₀ x₁ : K}
    (hy : f x₀ = f x₁) :
    (f x₀ - f x₁) ^ 2 = 0 ∧ f x₁ - f x₀ = 0 := by
  simp [hy]

/-- Exact root termination of `guardedIciStep`: once `f x₁ = 0`, `guardedIciStep` returns `x₁`
without evaluating the `0 / 0` ICI weight denominators. -/
theorem guardedIciStep_root_stop {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K)
    {x₁ : K} (h1 : f x₁ = 0) :
    guardedIciStep f f' x₀ x₁ = x₁ := by
  simp [guardedIciStep_def, h1]

/-- Newton fallback of `guardedIciStep`: if `f x₁ ≠ 0` and consecutive iterates coincide
(`x₀ = x₁`), `guardedIciStep` falls back to `newtonScalarStep f f' x₁` rather than dividing by
`f x₀ - f x₁ = 0`. -/
theorem guardedIciStep_coincident_newton_fallback {K : Type*} [Field K] [DecidableEq K]
    (f f' : K → K) {x₀ x₁ : K} (h1 : f x₁ ≠ 0) (hx : x₀ = x₁) :
    guardedIciStep f f' x₀ x₁ = newtonScalarStep f f' x₁ := by
  simp [guardedIciStep_def, h1, hx]

/-- Non-degeneracy of active steps in `guardedIciOrbit`: near any simple root `r` of a `C^4`
function `f : 𝕜 → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`), there exists `δ > 0` such that for every `x₀ ∈ ball r δ` and
every `n : ℕ`, either `guardedIciOrbit f (deriv f) x₀ (n + 1) = r` (exact root termination) or
`f (guardedIciOrbit f (deriv f) x₀ n) ≠ f (guardedIciOrbit f (deriv f) x₀ (n + 1))` (the unguarded
ICI denominator is strictly nonzero). -/
theorem exists_ball_guardedIciOrbit_nondegenerate {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∀ ⦃x₀ : 𝕜⦄, x₀ ∈ ball r δ → ∀ n : ℕ,
      guardedIciOrbit f (deriv f) x₀ (n + 1) = r ∨
      f (guardedIciOrbit f (deriv f) x₀ n) ≠ f (guardedIciOrbit f (deriv f) x₀ (n + 1)) := by
  obtain ⟨δ₀, hδ₀_pos, C, hC_pos, hinj₀, hguard⟩ :=
    exists_ball_guardedIciPairOrbit_converges hf hfr hf'
  obtain ⟨s, hs, hf_on⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ₁, hδ₁_pos, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hf1_on : ContDiffOn 𝕜 1 f (ball r δ₁) := (hf_on.mono hsub).of_le (by decide)
  have hf'_cont : ContinuousAt (deriv f) r := by
    have hc1 : ContinuousOn (iteratedDeriv 1 f) (ball r δ₁) :=
      (hf1_on.continuousOn_iteratedDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
        fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_ball hx).symm
    simpa [iteratedDeriv_one] using hc1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₁_pos))
  obtain ⟨δ₂, hδ₂_pos, hf'_ne⟩ := Metric.eventually_nhds_iff_ball.mp (hf'_cont.eventually_ne hf')
  have hnewt_cont : ContinuousAt (newtonScalarStep f (deriv f)) r := by
    have hfun : newtonScalarStep f (deriv f) = fun x ↦ x - f x / deriv f x := rfl
    rw [hfun]
    exact continuousAt_id.sub ((hf.differentiableAt (by decide)).continuousAt.div hf'_cont hf')
  have hnewt_r : newtonScalarStep f (deriv f) r = r := by
    simp [newtonScalarStep_apply, hfr]
  obtain ⟨δ_newt, hδ_newt_pos, hnewt_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp (hnewt_r ▸ hnewt_cont.tendsto) δ₀ hδ₀_pos
  let δ : ℝ := min δ₀ (min δ_newt δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hδ_newt_pos hδ₂_pos)
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  refine ⟨δ, hδ_pos, fun x₀ hx₀ n ↦ ?_⟩
  have hx₀_0 : x₀ ∈ ball r δ₀ := ball_subset_ball hδ_le0 hx₀
  have hx₀_newt : dist x₀ r < δ_newt :=
    (mem_ball.mp hx₀).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₀_2 : x₀ ∈ ball r δ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx₀
  have hx₁_0 : newtonScalarStep f (deriv f) x₀ ∈ ball r δ₀ := by
    simpa [mem_ball] using hnewt_ball hx₀_newt
  have hinit : x₀ ≠ newtonScalarStep f (deriv f) x₀ ∨ newtonScalarStep f (deriv f) x₀ = r := by
    by_cases hxr : x₀ = r
    · exact Or.inr (hxr ▸ hnewt_r)
    · left
      intro heq
      have hfx_ne : f x₀ ≠ 0 := fun hfz ↦
        hxr (hinj₀ x₀ hx₀_0 r (mem_ball_self hδ₀_pos) (hfz.trans hfr.symm))
      have hsub : f x₀ / deriv f x₀ = 0 := by
        have : x₀ - f x₀ / deriv f x₀ = x₀ := heq.symm
        linear_combination -this
      rcases div_eq_zero_iff.mp hsub with hfx | hdfx
      · exact hfx_ne hfx
      · exact hf'_ne x₀ hx₀_2 hdfx
  obtain ⟨-, hinv, -, -⟩ := hguard hx₀_0 hx₁_0 hinit
  rcases (hinv n).2 with hne | hr1
  · right
    intro hfeq
    exact hne (hinj₀ _ (hinv n).1 _ (hinv (n + 1)).1 hfeq)
  · exact Or.inl hr1

/-- Theoretical convergence order `(3 + √21) / 2 ≈ 3.79` for a two-step inverse quintic Hermite
iteration using derivatives up to order `2` (positive root of `λ ^ 2 - 3 * λ - 3 = 0`). -/
noncomputable def inverseQuinticOrder : ℝ :=
  (3 + √21) / 2

/-- Definitional unfolding of `inverseQuinticOrder`. -/
theorem inverseQuinticOrder_def :
    inverseQuinticOrder = (3 + √21) / 2 :=
  rfl

/-- Characteristic quadratic identity `inverseQuinticOrder ^ 2 = 3 * (inverseQuinticOrder + 1)`. -/
theorem inverseQuinticOrder_sq :
    inverseQuinticOrder ^ 2 = 3 * (inverseQuinticOrder + 1) := by
  rw [inverseQuinticOrder_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Decimal enclosure `3.79 < inverseQuinticOrder < 3.80`. -/
theorem inverseQuinticOrder_decimal_bounds :
    (379 : ℝ) / 100 < inverseQuinticOrder ∧ inverseQuinticOrder < (380 : ℝ) / 100 := by
  have hlo : (458 : ℝ) / 100 < √21 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √21 < (460 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [inverseQuinticOrder_def]
  constructor <;> linarith

end Papers.arxiv_2007_06571
