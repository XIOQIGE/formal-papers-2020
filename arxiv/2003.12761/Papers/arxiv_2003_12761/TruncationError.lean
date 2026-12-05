module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12761.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor

/-!
# Discrete Taylor and 2D Composite Trapezoidal Truncation Bounds

Analytical truncation-error estimates supporting Lemma 2.3 and Eq. (2.15) of Avitabile, Coombes,
and Lima (`arXiv:2003.12761v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* First-order forward and backward difference-quotient remainder bounds (`O(τ)`).
* Second-order truncation bound (`O(h_ξ^2)`) for the ghost-point Neumann finite-difference
  Laplacian `diffXiXi` at both interior nodes and Neumann boundaries `ξ = ±L_ξ`, together with a
  counterexample showing `O(h_ξ)` boundary degradation when `∂_ξ³ g(±L_ξ) ≠ 0`.
* Second-derivative product-composition bounds and parametric differentiation under the integral
  sign yielding the `O(h_x^2 + h_ξ^2)` 2D composite trapezoidal quadrature error bound on
  `[-L_x, L_x] × [-L_ξ, L_ξ]`.

## Main declarations

* `Papers.arxiv_2003_12761.abs_diffQuot_sub_deriv_le`,
  `Papers.arxiv_2003_12761.abs_forwardDiff_sub_deriv_le`,
  `Papers.arxiv_2003_12761.abs_backwardDiff_sub_deriv_le`,
  `Papers.arxiv_2003_12761.abs_diffXiXi_sub_secondDeriv_le`,
  `Papers.arxiv_2003_12761.diffXiXi_boundary_order_one_counterexample`: first-order time-step and
  second-order ghost-point Neumann Laplacian truncation bounds and boundary-compatibility witness.
* `Papers.arxiv_2003_12761.hasDerivAt_mul_comp_second`,
  `Papers.arxiv_2003_12761.hasDerivAt_integral_Icc_second`,
  `Papers.arxiv_2003_12761.abs_double_integral_sub_trapezoidal_le`: 2D composite trapezoidal
  quadrature error bound `O(h_x^2 + h_ξ^2)`.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`), Section 2.5:

* Lines 637–645, Eq. (2.15): `abs_forwardDiff_sub_deriv_le`,
  `abs_backwardDiff_sub_deriv_le`, `abs_diffXiXi_sub_secondDeriv_le`,
  `abs_double_integral_sub_trapezoidal_le`.

## Formalization notes

* At the Neumann boundaries `ξ = ±L_ξ`, the one-sided ghost-point stencil
  `2 (g(±L_ξ ∓ h_ξ) - g(±L_ξ)) / h_ξ^2` of Eq. (2.9) attains `O(h_ξ^2)` accuracy under the
  third-derivative compatibility condition `∂_ξ³ g(±L_ξ) = 0`. Without it, `g(ξ) = ξ^3 - 3 ξ`
  satisfies `g'(±1) = 0` yet incurs exact `O(h_ξ)` boundary error `2 h_ξ`
  (`diffXiXi_boundary_order_one_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open Filter MeasureTheory Set
open scoped BigOperators Interval Matrix Topology

/-! ### 1. Discrete Taylor Remainder Bounds -/

section DiscreteTaylor

private lemma iteratedDerivWithin_uIcc_eq {g : ℝ → ℝ} {x₀ x : ℝ} (hx : x₀ ≠ x) {m : ℕ}
    (hd : ∀ k < m, ∀ z ∈ uIcc x₀ x, DifferentiableAt ℝ (iteratedDeriv k g) z) :
    ∀ k ≤ m, ∀ z ∈ uIcc x₀ x, iteratedDerivWithin k g (uIcc x₀ x) z = iteratedDeriv k g z := by
  have hu := uniqueDiffOn_uIcc hx
  intro k hk
  induction k with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro z hz
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy ↦ ih (by omega) y hy)
      (ih (by omega) z hz), (hd j (by omega) z hz).derivWithin (hu z hz)]
    exact (congr_fun iteratedDeriv_succ z).symm

/-- Two-sided first-order difference-quotient remainder bound:
`|(f (t + d) - f t) / d - deriv f t| ≤ (M_tt / 2) * |d|` for `d ≠ 0`. -/
theorem abs_diffQuot_sub_deriv_le {f : ℝ → ℝ} {t d M_tt : ℝ} (hd_ne : d ≠ 0)
    (hf : ContDiffOn ℝ 2 f (uIcc t (t + d)))
    (hd : ∀ s ∈ uIcc t (t + d), DifferentiableAt ℝ f s)
    (hM : ∀ s ∈ uIoo t (t + d), |iteratedDeriv 2 f s| ≤ M_tt) :
    |(f (t + d) - f t) / d - deriv f t| ≤ (M_tt / 2) * |d| := by
  have hx : t ≠ t + d := fun h ↦ hd_ne (by linarith)
  have hu := uniqueDiffOn_uIcc hx
  obtain ⟨s', hs', hrem⟩ := taylor_mean_remainder_lagrange (n := 1) hx
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    ((hf.differentiableOn_iteratedDerivWithin (by norm_num) hu).mono Ioo_subset_Icc_self)
  have hd1 := iteratedDerivWithin_uIcc_eq hx
    (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact hd)
    1 le_rfl t left_mem_uIcc
  rw [iteratedDeriv_one] at hd1
  have hd2 : iteratedDerivWithin 2 f (uIcc t (t + d)) s' = iteratedDeriv 2 f s' :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt (Icc_mem_nhds hs'.1 hs'.2))
      ⟨hs'.1.le, hs'.2.le⟩
  rw [taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2] at hrem
  simp only [Nat.factorial, Nat.cast_one, mul_one, smul_eq_mul, add_sub_cancel_left] at hrem
  have hdiff : (f (t + d) - f t) / d - deriv f t = iteratedDeriv 2 f s' * d / 2 := by
    have hrem' : f (t + d) - f t - d * deriv f t = iteratedDeriv 2 f s' * d ^ 2 / 2 := by
      linarith [hrem, show ((1 : ℝ) + 1) * (1 * 1) = 2 by ring]
    field_simp [hd_ne] at hrem' ⊢; linarith
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := hM s' hs'; nlinarith [abs_pos.mpr hd_ne]

/-- Forward Euler time-derivative remainder bound
`|(f (t + τ) - f t) / τ - deriv f t| ≤ (M_tt / 2) * τ`. -/
theorem abs_forwardDiff_sub_deriv_le {f : ℝ → ℝ} {t τ M_tt : ℝ} (hτ : 0 < τ)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t (t + τ)))
    (hd : ∀ s ∈ Set.Icc t (t + τ), DifferentiableAt ℝ f s)
    (hM : ∀ s ∈ Set.Ioo t (t + τ), |iteratedDeriv 2 f s| ≤ M_tt) :
    |(f (t + τ) - f t) / τ - deriv f t| ≤ (M_tt / 2) * τ := by
  simpa [abs_of_pos hτ] using abs_diffQuot_sub_deriv_le hτ.ne'
    ((uIcc_of_le (by linarith : t ≤ t + τ)).symm ▸ hf)
    ((uIcc_of_le (by linarith : t ≤ t + τ)).symm ▸ hd)
    ((uIoo_of_le (by linarith : t ≤ t + τ)).symm ▸ hM)

/-- Backward Euler time-derivative remainder bound
`|(f t - f (t - τ)) / τ - deriv f t| ≤ (M_tt / 2) * τ`. -/
theorem abs_backwardDiff_sub_deriv_le {f : ℝ → ℝ} {t τ M_tt : ℝ} (hτ : 0 < τ)
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t - τ) t))
    (hd : ∀ s ∈ Set.Icc (t - τ) t, DifferentiableAt ℝ f s)
    (hM : ∀ s ∈ Set.Ioo (t - τ) t, |iteratedDeriv 2 f s| ≤ M_tt) :
    |(f t - f (t - τ)) / τ - deriv f t| ≤ (M_tt / 2) * τ := by
  have heq : t + -τ = t - τ := by ring
  have h := abs_diffQuot_sub_deriv_le (neg_ne_zero.mpr hτ.ne')
    ((heq ▸ uIcc_of_ge (by linarith : t - τ ≤ t)).symm ▸ hf)
    ((heq ▸ uIcc_of_ge (by linarith : t - τ ≤ t)).symm ▸ hd)
    ((heq ▸ uIoo_of_ge (by linarith : t - τ ≤ t)).symm ▸ hM)
  rw [show (f (t + -τ) - f t) / -τ = (f t - f (t - τ)) / τ by
    rw [heq]; field_simp [hτ.ne']; ring, abs_neg, abs_of_pos hτ] at h
  exact h

private lemma taylor_order3_step {g : ℝ → ℝ} {L_ξ x₀ d : ℝ} (hd_ne : d ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc (-L_ξ) L_ξ) (hx : x₀ + d ∈ Set.Icc (-L_ξ) L_ξ)
    (hg : ContDiffOn ℝ 4 g (Set.Icc (-L_ξ) L_ξ))
    (hdiff : ∀ k ≤ 2, ∀ z ∈ Set.Icc (-L_ξ) L_ξ, DifferentiableAt ℝ (iteratedDeriv k g) z) :
    ∃ η ∈ Set.Icc (-L_ξ) L_ξ,
      g (x₀ + d) = g x₀ + d * deriv g x₀ + (d ^ 2 / 2) * iteratedDeriv 2 g x₀ +
        (d ^ 3 / 6) * iteratedDeriv 3 g x₀ + (d ^ 4 / 24) * iteratedDeriv 4 g η := by
  have hx_ne : x₀ ≠ x₀ + d := fun h ↦ hd_ne (by linarith)
  have hsub : uIcc x₀ (x₀ + d) ⊆ Set.Icc (-L_ξ) L_ξ := uIcc_subset_Icc hx₀ hx
  have hu := uniqueDiffOn_uIcc hx_ne
  obtain ⟨η, hη, hrem⟩ := taylor_mean_remainder_lagrange (n := 3) hx_ne
    ((hg.mono hsub).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))
    (((hg.mono hsub).differentiableOn_iteratedDerivWithin (by norm_num) hu).mono
      Ioo_subset_Icc_self)
  have hle3 := iteratedDerivWithin_uIcc_eq hx_ne (m := 3)
    (fun k hk z hz ↦ hdiff k (by omega) z (hsub hz))
  have hd1 := hle3 1 (by omega) x₀ left_mem_uIcc; rw [iteratedDeriv_one] at hd1
  have hd4 : iteratedDerivWithin 4 g (uIcc x₀ (x₀ + d)) η = iteratedDeriv 4 g η :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hg.mono hsub).contDiffAt (Icc_mem_nhds hη.1 hη.2))
      ⟨hη.1.le, hη.2.le⟩
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    hd1, hle3 2 (by omega) x₀ left_mem_uIcc, hle3 3 le_rfl x₀ left_mem_uIcc, hd4] at hrem
  refine ⟨η, hsub ⟨hη.1.le, hη.2.le⟩, ?_⟩
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, smul_eq_mul, add_sub_cancel_left] at hrem
  linarith [hrem, show ((1 : ℝ) + 1) * (1 * 1) = 2 by ring,
    show ((1 + 1 : ℝ) + 1) * (((1 : ℝ) + 1) * (1 * 1)) = 6 by ring,
    show (((1 + 1 : ℝ) + 1) + 1) * (((1 + 1 : ℝ) + 1) * (((1 : ℝ) + 1) * (1 * 1))) = 24 by ring]

private lemma taylor_neumann_boundary_bound {g : ℝ → ℝ} {L_ξ x₀ d M_4 : ℝ}
    (hd_ne : d ≠ 0) (hx₀ : x₀ ∈ Set.Icc (-L_ξ) L_ξ) (hx : x₀ + d ∈ Set.Icc (-L_ξ) L_ξ)
    (hg : ContDiffOn ℝ 4 g (Set.Icc (-L_ξ) L_ξ))
    (hdiff : ∀ k ≤ 2, ∀ z ∈ Set.Icc (-L_ξ) L_ξ, DifferentiableAt ℝ (iteratedDeriv k g) z)
    (hM4 : ∀ z ∈ Set.Icc (-L_ξ) L_ξ, |iteratedDeriv 4 g z| ≤ M_4)
    (hbc1 : deriv g x₀ = 0) (hbc3 : iteratedDeriv 3 g x₀ = 0) :
    |(d ^ 2)⁻¹ * (2 * g (x₀ + d) - 2 * g x₀) - iteratedDeriv 2 g x₀| ≤ (M_4 / 12) * d ^ 2 := by
  obtain ⟨η, hη, htay⟩ := taylor_order3_step hd_ne hx₀ hx hg hdiff
  rw [hbc1, hbc3] at htay
  have hrem : (d ^ 2)⁻¹ * (2 * g (x₀ + d) - 2 * g x₀) - iteratedDeriv 2 g x₀ =
      (d ^ 2 / 12) * iteratedDeriv 4 g η := by
    have h1 : 2 * g (x₀ + d) - 2 * g x₀ =
        d ^ 2 * iteratedDeriv 2 g x₀ + (d ^ 4 / 12) * iteratedDeriv 4 g η := by linarith
    rw [h1]; field_simp [hd_ne]; ring
  rw [hrem, abs_mul, abs_of_pos (div_pos (sq_pos_of_ne_zero hd_ne) (by norm_num))]
  nlinarith [hM4 η hη, sq_pos_of_ne_zero hd_ne]

/-- Second-order truncation error bound for `diffXiXi L_ξ n_ξ` at interior and Neumann nodes. -/
theorem abs_diffXiXi_sub_secondDeriv_le {g : ℝ → ℝ} {L_ξ M_4 : ℝ} {n_ξ : ℕ}
    (hLξ : 0 < L_ξ) (hnξ : 2 ≤ n_ξ)
    (hg : ContDiffOn ℝ 4 g (Set.Icc (-L_ξ) L_ξ))
    (hdiff : ∀ k ≤ 2, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, DifferentiableAt ℝ (iteratedDeriv k g) ξ)
    (hM4 : ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, |iteratedDeriv 4 g ξ| ≤ M_4)
    (hbc1_l : deriv g (-L_ξ) = 0) (hbc1_r : deriv g L_ξ = 0)
    (hbc3_l : iteratedDeriv 3 g (-L_ξ) = 0) (hbc3_r : iteratedDeriv 3 g L_ξ = 0)
    (i : Fin n_ξ) :
    |(diffXiXi L_ξ n_ξ *ᵥ fun k ↦ g (gridXi L_ξ n_ξ k)) i -
        iteratedDeriv 2 g (gridXi L_ξ n_ξ i)| ≤ (M_4 / 12) * stepXi L_ξ n_ξ ^ 2 := by
  have : NeZero n_ξ := ⟨by omega⟩
  set h : ℝ := stepXi L_ξ n_ξ
  have hh_pos : 0 < h := stepXi_pos hLξ hnξ; have hh_ne : h ≠ 0 := hh_pos.ne'
  rw [diffXiXi_def, Matrix.smul_mulVec]; simp only [Pi.smul_apply, smul_eq_mul, h]
  by_cases hi0 : i.1 = 0
  · have hxi : gridXi L_ξ n_ξ i = -L_ξ := (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ gridXi_zero L_ξ n_ξ
    have hxi1 : gridXi L_ξ n_ξ ⟨1, by omega⟩ = -L_ξ + h := by simp [gridXi_def, h]
    rw [neumannGhostDelta_mulVec_zero hnξ _ hi0, hxi, hxi1,
      show -2 * g (-L_ξ) + 2 * g (-L_ξ + h) = 2 * g (-L_ξ + h) - 2 * g (-L_ξ) by ring]
    exact taylor_neumann_boundary_bound hh_ne (left_mem_Icc.mpr (by linarith))
      (hxi1 ▸ gridXi_mem_Icc hLξ hnξ ⟨1, by omega⟩) hg hdiff hM4 hbc1_l hbc3_l
  · by_cases hilast : i.1 + 1 = n_ξ
    · have hxi : gridXi L_ξ n_ξ i = L_ξ :=
        (Fin.ext (by dsimp; omega) : i = ⟨n_ξ - 1, by omega⟩) ▸ gridXi_last L_ξ hnξ
      have hxip : gridXi L_ξ n_ξ ⟨n_ξ - 2, by omega⟩ = L_ξ + (-h) := by
        have hcast : ((n_ξ - 2 : ℕ) : ℝ) + 1 = ((n_ξ - 1 : ℕ) : ℝ) := by
          rw [show n_ξ - 1 = (n_ξ - 2) + 1 by omega]; push_cast; ring
        have h1 : gridXi L_ξ n_ξ ⟨n_ξ - 2, by omega⟩ + h = gridXi L_ξ n_ξ ⟨n_ξ - 1, by omega⟩ := by
          simp only [gridXi_def, h]; rw [← hcast]; ring
        linarith [gridXi_last L_ξ hnξ]
      rw [neumannGhostDelta_mulVec_last hnξ _ hilast, hxi, hxip,
        show (h ^ 2)⁻¹ = ((-h) ^ 2)⁻¹ by ring]
      simpa using taylor_neumann_boundary_bound (neg_ne_zero.mpr hh_ne)
        (right_mem_Icc.mpr (by linarith))
        (hxip ▸ gridXi_mem_Icc hLξ hnξ ⟨n_ξ - 2, by omega⟩) hg hdiff hM4 hbc1_r hbc3_r
    · have hi_gt : 0 < i.1 := Nat.pos_of_ne_zero hi0
      set x₀ : ℝ := gridXi L_ξ n_ξ i
      have hcast : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
        rw [Nat.cast_sub hi_gt, Nat.cast_one, sub_add_cancel]
      have hxim : gridXi L_ξ n_ξ ⟨i.1 - 1, by omega⟩ = x₀ + (-h) := by
        simp only [x₀, gridXi_def, h]; rw [← hcast]; ring
      have hxip : gridXi L_ξ n_ξ ⟨i.1 + 1, by omega⟩ = x₀ + h := by
        simp only [x₀, gridXi_def, h, Nat.cast_add, Nat.cast_one]; ring
      rw [neumannGhostDelta_mulVec_interior hnξ _ hi_gt (lt_of_le_of_ne i.isLt hilast), hxim, hxip]
      obtain ⟨ηp, hηp, htayp⟩ := taylor_order3_step hh_ne (gridXi_mem_Icc hLξ hnξ i)
        (hxip ▸ gridXi_mem_Icc hLξ hnξ ⟨i.1 + 1, by omega⟩) hg hdiff
      obtain ⟨ηm, hηm, htaym⟩ := taylor_order3_step (neg_ne_zero.mpr hh_ne)
        (gridXi_mem_Icc hLξ hnξ i)
        (hxim ▸ gridXi_mem_Icc hLξ hnξ ⟨i.1 - 1, by omega⟩) hg hdiff
      have hrem : (h ^ 2)⁻¹ * (g (x₀ + -h) - 2 * g x₀ + g (x₀ + h)) - iteratedDeriv 2 g x₀ =
          (h ^ 2 / 24) * (iteratedDeriv 4 g ηp + iteratedDeriv 4 g ηm) := by
        have h1 : g (x₀ + -h) - 2 * g x₀ + g (x₀ + h) =
            h ^ 2 * iteratedDeriv 2 g x₀ +
              (h ^ 4 / 24) * (iteratedDeriv 4 g ηp + iteratedDeriv 4 g ηm) := by
          linarith [htayp, htaym, show (-h) ^ 2 = h ^ 2 by ring,
            show (-h) ^ 3 = -(h ^ 3) by ring, show (-h) ^ 4 = h ^ 4 by ring]
        rw [h1]; field_simp [hh_ne]; ring
      rw [hrem, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hh_pos) (by norm_num))]
      have habs_sum : |iteratedDeriv 4 g ηp + iteratedDeriv 4 g ηm| ≤ 2 * M_4 :=
        (abs_add_le _ _).trans (by linarith [hM4 ηp hηp, hM4 ηm hηm])
      nlinarith [sq_pos_of_pos hh_pos]

/-- Sharpness witness for third-derivative Neumann boundary compatibility: `g(ξ) = ξ^3 - 3 ξ`
satisfies `g'(-1) = g'(1) = 0` and `g''(-1) = -6`, yet the ghost-point stencil `diffXiXi 1 n_ξ`
at `ξ = -1` incurs exact `O(h_ξ)` truncation error `2 * stepXi 1 n_ξ` whenever `2 ≤ n_ξ`. -/
theorem diffXiXi_boundary_order_one_counterexample {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) :
    let g : ℝ → ℝ := fun ξ ↦ ξ ^ 3 - 3 * ξ
    deriv g (-1) = 0 ∧ deriv g 1 = 0 ∧
      (diffXiXi 1 n_ξ *ᵥ fun k ↦ g (gridXi 1 n_ξ k)) ⟨0, by omega⟩ - (-6) =
        2 * stepXi 1 n_ξ := by
  intro g
  have hd : ∀ x : ℝ, HasDerivAt g (3 * x ^ 2 - 3) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).mul ((hasDerivAt_id x).mul (hasDerivAt_id x))).sub
      ((hasDerivAt_id x).const_mul 3)
    convert h1 using 1
    · funext y; simp [g]; ring
    · simp; ring
  refine ⟨by rw [(hd (-1)).deriv]; norm_num, by rw [(hd 1).deriv]; norm_num, ?_⟩
  have hne : stepXi 1 n_ξ ≠ 0 := (stepXi_pos zero_lt_one hnξ).ne'
  rw [diffXiXi_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    neumannGhostDelta_mulVec_zero hnξ _ rfl]
  simp only [g, gridXi_def, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  field_simp [hne]
  ring

end DiscreteTaylor

/-! ### 2. 2D Composite Trapezoidal Quadrature Error & Product-Chain Bounds -/

section CompositeTrapezoidal2D

/-- Second-derivative formula and uniform bound for `s ↦ w s * S (v s)`. -/
theorem hasDerivAt_mul_comp_second {w w1 w2 S S1 S2 v v1 v2 : ℝ → ℝ}
    {s M_w M_w1 M_w2 C_S M_S1 M_S2 M_v1 M_v2 : ℝ}
    (hM_w : 0 ≤ M_w) (hM_w1 : 0 ≤ M_w1) (hM_S1 : 0 ≤ M_S1) (hM_S2 : 0 ≤ M_S2)
    (hw1 : HasDerivAt w (w1 s) s) (hw2 : HasDerivAt w1 (w2 s) s)
    (hS1 : HasDerivAt S (S1 (v s)) (v s)) (hS2 : HasDerivAt S1 (S2 (v s)) (v s))
    (hv1 : HasDerivAt v (v1 s) s) (hv2 : HasDerivAt v1 (v2 s) s)
    (bw0 : |w s| ≤ M_w) (bw1 : |w1 s| ≤ M_w1) (bw2 : |w2 s| ≤ M_w2)
    (bS0 : |S (v s)| ≤ C_S) (bS1 : |S1 (v s)| ≤ M_S1) (bS2 : |S2 (v s)| ≤ M_S2)
    (bv1 : |v1 s| ≤ M_v1) (bv2 : |v2 s| ≤ M_v2) :
    HasDerivAt (fun x ↦ w x * S (v x)) (w1 s * S (v s) + w s * (S1 (v s) * v1 s)) s ∧
      HasDerivAt (fun x ↦ w1 x * S (v x) + w x * (S1 (v x) * v1 x))
        (w2 s * S (v s) + 2 * (w1 s * (S1 (v s) * v1 s)) +
          w s * (S2 (v s) * v1 s ^ 2 + S1 (v s) * v2 s)) s ∧
      |w2 s * S (v s) + 2 * (w1 s * (S1 (v s) * v1 s)) +
          w s * (S2 (v s) * v1 s ^ 2 + S1 (v s) * v2 s)| ≤
        M_w2 * C_S + 2 * (M_w1 * (M_S1 * M_v1)) + M_w * (M_S2 * M_v1 ^ 2 + M_S1 * M_v2) := by
  refine ⟨(hw1.mul (hS1.comp s hv1)).congr_deriv (by simp only [Function.comp_apply]),
    ((hw2.mul (hS1.comp s hv1)).add (hw1.mul ((hS2.comp s hv1).mul hv2))).congr_deriv
      (by simp only [Function.comp_apply, Pi.mul_apply]; ring), ?_⟩
  have h1 : |w2 s * S (v s)| ≤ M_w2 * C_S := by
    rw [abs_mul]; exact mul_le_mul bw2 bS0 (abs_nonneg _) ((abs_nonneg _).trans bw2)
  have h2 : |2 * (w1 s * (S1 (v s) * v1 s))| ≤ 2 * (M_w1 * (M_S1 * M_v1)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]; gcongr
  have h3 : |w s * (S2 (v s) * v1 s ^ 2 + S1 (v s) * v2 s)| ≤
      M_w * (M_S2 * M_v1 ^ 2 + M_S1 * M_v2) := by
    rw [abs_mul]
    refine mul_le_mul bw0 ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hM_w
    · rw [abs_mul, abs_pow]
      exact mul_le_mul bS2 (pow_le_pow_left₀ (abs_nonneg _) bv1 2) (by positivity) hM_S2
    · rw [abs_mul]; exact mul_le_mul bS1 bv2 (abs_nonneg _) hM_S1
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-- Continuity of `y ↦ ∫ η in (-L_ξ)..L_ξ, G y η` on `Set.Icc (-L_x) L_x` by dominated
convergence. -/
theorem continuousOn_integral_Icc {G : ℝ → ℝ → ℝ} {L_x L_ξ M : ℝ} (hLξ : 0 < L_ξ)
    (hGc : ∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (G y) (Set.Icc (-L_ξ) L_ξ))
    (hGy : ∀ η ∈ Set.Icc (-L_ξ) L_ξ, ContinuousOn (fun y ↦ G y η) (Set.Icc (-L_x) L_x))
    (hGb : ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |G y η| ≤ M) :
    ContinuousOn (fun y ↦ ∫ η in (-L_ξ)..L_ξ, G y η) (Set.Icc (-L_x) L_x) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-L_ξ) L_ξ)
  have hae : ∀ᵐ η ∂μ, η ∈ Set.Icc (-L_ξ) L_ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη; exact Set.Ioc_subset_Icc_self hη
  rw [show (fun y ↦ ∫ η in (-L_ξ)..L_ξ, G y η) = fun y ↦ ∫ η, G y η ∂μ from
    funext fun y ↦ intervalIntegral.integral_of_le (by linarith)]
  refine continuousOn_of_dominated
    (fun y hy ↦ ((hGc y hy).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun y hy ↦ by filter_upwards [hae] with η hη; simpa [Real.norm_eq_abs] using hGb y hy η hη)
    (integrable_const M) (by filter_upwards [hae] with η hη; exact hGy η hη)

/-- Differentiating `y ↦ ∫ η in (-L_ξ)..L_ξ, F y η` twice on `Set.Icc (-L_x) L_x`. -/
theorem hasDerivAt_integral_Icc_second {F F1 F2 : ℝ → ℝ → ℝ} {L_x L_ξ M_1 M_2 : ℝ}
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ)
    (hF_cont : ∀ y : ℝ, ContinuousOn (F y) (Set.Icc (-L_ξ) L_ξ))
    (hF1_cont : ∀ y : ℝ, ContinuousOn (F1 y) (Set.Icc (-L_ξ) L_ξ))
    (hF2_cont_eta : ∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (F2 y) (Set.Icc (-L_ξ) L_ξ))
    (hF2_cont_y : ∀ η ∈ Set.Icc (-L_ξ) L_ξ, ContinuousOn (fun y ↦ F2 y η) (Set.Icc (-L_x) L_x))
    (hd1 : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, HasDerivAt (fun z ↦ F z η) (F1 y η) y)
    (hd2 : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, HasDerivAt (fun z ↦ F1 z η) (F2 y η) y)
    (hb1 : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |F1 y η| ≤ M_1)
    (hb2 : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |F2 y η| ≤ M_2) :
    (∀ y ∈ Set.Icc (-L_x) L_x,
      HasDerivAt (fun z ↦ ∫ η in (-L_ξ)..L_ξ, F z η) (∫ η in (-L_ξ)..L_ξ, F1 y η) y) ∧
    (∀ y ∈ Set.Icc (-L_x) L_x,
      HasDerivAt (fun z ↦ ∫ η in (-L_ξ)..L_ξ, F1 z η) (∫ η in (-L_ξ)..L_ξ, F2 y η) y) ∧
    IntervalIntegrable (fun y ↦ ∫ η in (-L_ξ)..L_ξ, F2 y η) volume (-L_x) L_x ∧
    (∀ y ∈ Set.Icc (-L_x) L_x, |∫ η in (-L_ξ)..L_ξ, F2 y η| ≤ (2 * L_ξ) * M_2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-L_ξ) L_ξ)
  have hle : -L_ξ ≤ L_ξ := by linarith
  have hae : ∀ᵐ η ∂μ, η ∈ Set.Icc (-L_ξ) L_ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη; exact Set.Ioc_subset_Icc_self hη
  have hder : ∀ (G G' : ℝ → ℝ → ℝ) (M : ℝ),
      (∀ y : ℝ, ContinuousOn (G y) (Set.Icc (-L_ξ) L_ξ)) →
      (∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (G' y) (Set.Icc (-L_ξ) L_ξ)) →
      (∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, HasDerivAt (fun z ↦ G z η) (G' y η) y) →
      (∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |G' y η| ≤ M) →
      ∀ y ∈ Set.Icc (-L_x) L_x,
        HasDerivAt (fun z ↦ ∫ η in (-L_ξ)..L_ξ, G z η) (∫ η in (-L_ξ)..L_ξ, G' y η) y := by
    intro G G' M hGc hG'c hGd hGb y hy
    rw [show (fun z ↦ ∫ η in (-L_ξ)..L_ξ, G z η) = fun z ↦ ∫ η, G z η ∂μ from
      funext fun z ↦ intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun z ↦
        ((hGc z).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hGc y).intervalIntegrable_of_Icc hle).1
      (((hG'c y hy).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [hae] with η hη z _; simpa [Real.norm_eq_abs] using hGb z η hη)
      (integrable_const M) (by filter_upwards [hae] with η hη z _; exact hGd z η hη)).2
  refine ⟨hder F F1 M_1 hF_cont (fun y _ ↦ hF1_cont y) hd1 hb1,
    hder F1 F2 M_2 hF1_cont hF2_cont_eta hd2 hb2,
    (continuousOn_integral_Icc hLξ hF2_cont_eta hF2_cont_y
      (fun y _ η hη ↦ hb2 y η hη)).intervalIntegrable_of_Icc (by linarith), fun y hy ↦ ?_⟩
  calc |∫ η in (-L_ξ)..L_ξ, F2 y η|
      ≤ ∫ η in (-L_ξ)..L_ξ, |F2 y η| := intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ _η in (-L_ξ)..L_ξ, M_2 :=
        intervalIntegral.integral_mono_on hle
          ((hF2_cont_eta y hy).abs.intervalIntegrable_of_Icc hle)
          intervalIntegrable_const (fun η hη ↦ hb2 y η hη)
    _ = (2 * L_ξ) * M_2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- 2D composite trapezoidal quadrature error bound `O(h_x^2 + h_ξ^2)`
on `[-L_x, L_x] × [-L_ξ, L_ξ]`. -/
theorem abs_double_integral_sub_trapezoidal_le {F F_y1 F_y2 F_eta1 F_eta2 : ℝ → ℝ → ℝ}
    {L_x L_ξ M_y1 M_y2 M_eta2 : ℝ} {n_x n_ξ : ℕ}
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ)
    (hM_y2 : 0 ≤ M_y2) (hM_eta2 : 0 ≤ M_eta2)
    (hper : ∀ η ∈ Set.Icc (-L_ξ) L_ξ, F (-L_x + 2 * L_x) η = F (-L_x) η)
    (hF_cont : ∀ y : ℝ, ContinuousOn (F y) (Set.Icc (-L_ξ) L_ξ))
    (hFy1_cont : ∀ y : ℝ, ContinuousOn (F_y1 y) (Set.Icc (-L_ξ) L_ξ))
    (hFy2_cont_eta : ∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (F_y2 y) (Set.Icc (-L_ξ) L_ξ))
    (hFy2_cont_y : ∀ η ∈ Set.Icc (-L_ξ) L_ξ, ContinuousOn (fun y ↦ F_y2 y η) (Set.Icc (-L_x) L_x))
    (hFeta2_cont : ∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (F_eta2 y) (Set.Icc (-L_ξ) L_ξ))
    (hdy : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      HasDerivAt (fun z ↦ F z η) (F_y1 y η) y ∧ HasDerivAt (fun z ↦ F_y1 z η) (F_y2 y η) y)
    (hdeta : ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      HasDerivAt (fun z ↦ F y z) (F_eta1 y η) η ∧ HasDerivAt (fun z ↦ F_eta1 y z) (F_eta2 y η) η)
    (hby : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |F_y1 y η| ≤ M_y1 ∧ |F_y2 y η| ≤ M_y2)
    (hbeta : ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |F_eta2 y η| ≤ M_eta2) :
    |(∫ y in (-L_x)..L_x, ∫ η in (-L_ξ)..L_ξ, F y η) -
        ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
          F (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
            weightX L_x n_x j' * weightXi L_ξ n_ξ i'| ≤
      (4 * L_x * L_ξ * M_y2 / 3) * stepX L_x n_x ^ 2 +
        (4 * L_x * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2 := by
  let Iξ : ℝ → ℝ := fun y ↦ ∫ η in (-L_ξ)..L_ξ, F y η
  let Qξ : ℝ → ℝ := fun y ↦ intervalIntegral.compositeTrapezoidal (F y) (-L_ξ) L_ξ (n_ξ - 1)
  have hsum_eq :
      (∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
        F (gridX L_x n_x j') (gridXi L_ξ n_ξ i') * weightX L_x n_x j' * weightXi L_ξ n_ξ i') =
      ∑ j' : Fin n_x, weightX L_x n_x j' * Qξ (gridX L_x n_x j') := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_; dsimp [Qξ]
    rw [← sum_weightXi_mul_eq_compositeTrapezoidal (F (gridX L_x n_x j')) L_ξ hnξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  obtain ⟨hdI1, hdI2, hI2_int, hI2_bound⟩ := hasDerivAt_integral_Icc_second hLx hLξ
    hF_cont hFy1_cont hFy2_cont_eta hFy2_cont_y
    (fun y η hη ↦ (hdy y η hη).1) (fun y η hη ↦ (hdy y η hη).2)
    (fun y η hη ↦ (hby y η hη).1) (fun y η hη ↦ (hby y η hη).2)
  have hterm1 : |(∫ y in (-L_x)..L_x, Iξ y) -
      ∑ j' : Fin n_x, weightX L_x n_x j' * Iξ (gridX L_x n_x j')| ≤
      (4 * L_x * L_ξ * M_y2 / 3) * stepX L_x n_x ^ 2 := by
    rw [sum_weightX_mul_eq_compositeTrapezoidal Iξ L_x hnx
      (intervalIntegral.integral_congr fun η hη ↦
        hper η (uIcc_of_le (a := -L_ξ) (b := L_ξ) (by linarith) ▸ hη))]
    have hnx_ne : (n_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
    have hnn : 0 ≤ L_x * L_ξ * M_y2 * stepX L_x n_x ^ 2 := by positivity
    calc |(∫ y in (-L_x)..L_x, Iξ y) - intervalIntegral.compositeTrapezoidal Iξ (-L_x) L_x n_x|
        ≤ (2 * L_ξ * M_y2) * (L_x - -L_x) ^ 3 / (12 * (n_x : ℝ) ^ 2) :=
          intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
            (by linarith : -L_x ≤ L_x) hnx hdI1 hdI2 hI2_int hI2_bound
      _ = (L_x * L_ξ * M_y2 / 3) * stepX L_x n_x ^ 2 := by
          simp only [stepX_def]; field_simp [hnx_ne]; ring
      _ ≤ (4 * L_x * L_ξ * M_y2 / 3) * stepX L_x n_x ^ 2 := by linarith
  have hterm2_pt : ∀ y ∈ Set.Icc (-L_x) L_x,
      |Iξ y - Qξ y| ≤ (2 * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2 := by
    intro y hy; have hm_pos : 0 < n_ξ - 1 := by omega
    have hm_ne : ((n_ξ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hnn : 0 ≤ L_ξ * M_eta2 * stepXi L_ξ n_ξ ^ 2 := by positivity
    calc |Iξ y - Qξ y|
        ≤ M_eta2 * (L_ξ - -L_ξ) ^ 3 / (12 * ((n_ξ - 1 : ℕ) : ℝ) ^ 2) :=
          intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
            (by linarith : -L_ξ ≤ L_ξ) hm_pos
            (fun η hη ↦ (hdeta y hy η hη).1) (fun η hη ↦ (hdeta y hy η hη).2)
            ((hFeta2_cont y hy).intervalIntegrable_of_Icc (by linarith)) (hbeta y hy)
      _ = (L_ξ * M_eta2 / 6) * stepXi L_ξ n_ξ ^ 2 := by
          simp only [stepXi_def]; field_simp [hm_ne]; ring
      _ ≤ (2 * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2 := by linarith
  have hterm2 : |(∑ j' : Fin n_x, weightX L_x n_x j' * Iξ (gridX L_x n_x j')) -
      ∑ j' : Fin n_x, weightX L_x n_x j' * Qξ (gridX L_x n_x j')| ≤
      (4 * L_x * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j' : Fin n_x,
            (weightX L_x n_x j' * Iξ (gridX L_x n_x j') -
              weightX L_x n_x j' * Qξ (gridX L_x n_x j'))|
        ≤ ∑ j' : Fin n_x,
            |weightX L_x n_x j' * Iξ (gridX L_x n_x j') -
              weightX L_x n_x j' * Qξ (gridX L_x n_x j')| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j' : Fin n_x,
            weightX L_x n_x j' * ((2 * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2) := by
          refine Finset.sum_le_sum fun j' _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_pos (weightX_pos hLx hnx j')]
          exact mul_le_mul_of_nonneg_left (hterm2_pt _ (gridX_mem_Icc hLx j'))
            (weightX_pos hLx hnx j').le
      _ = (4 * L_x * L_ξ * M_eta2 / 3) * stepXi L_ξ n_ξ ^ 2 := by
          rw [← Finset.sum_mul, sum_weightX_eq L_x hnx]; ring
  rw [hsum_eq, show (∫ y in (-L_x)..L_x, Iξ y) -
      ∑ j' : Fin n_x, weightX L_x n_x j' * Qξ (gridX L_x n_x j') =
      ((∫ y in (-L_x)..L_x, Iξ y) - ∑ j' : Fin n_x, weightX L_x n_x j' * Iξ (gridX L_x n_x j')) +
      ((∑ j' : Fin n_x, weightX L_x n_x j' * Iξ (gridX L_x n_x j')) -
        ∑ j' : Fin n_x, weightX L_x n_x j' * Qξ (gridX L_x n_x j')) by ring]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

end CompositeTrapezoidal2D

end Papers.arxiv_2003_12761
