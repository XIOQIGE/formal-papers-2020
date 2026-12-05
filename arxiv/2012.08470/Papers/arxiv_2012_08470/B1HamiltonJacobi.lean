module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Osetrin, Evgeny Osetrin, Altair
   Filippov, "Exact models of pure radiation in R2 gravity for spatially homogeneous wave-like
   Shapovalov spacetimes type II", arXiv:2012.08470, https://arxiv.org/abs/2012.08470v1, DOI:
   https://doi.org/10.1063/5.0054684. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_08470.B1Geometry
public import Papers.arxiv_2012_08470.WaveSeparation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Model Type B1: Hamilton–Jacobi Action, Proper Time, and Eikonal

This module formalizes the antiderivatives, separated Hamilton–Jacobi complete integral `S`,
proper time `τ`, parameter derivatives `∂S/∂λ_a`, and separated eikonal function `Ψ` of
Subsection 2.1 of `arXiv:2012.08470` for the spatially homogeneous wave-like Shapovalov type II
model **B1** on `b1Domain α` with metric `b1Metric α β`.

## Main declarations

- `Papers.arxiv_2012_08470.b1AntiderivG`, `hasDerivAt_b1AntiderivG`, `b1AntiderivGZero`,
  `hasDerivAt_b1AntiderivGZero`, `tendsto_b1AntiderivG_beta_zero`: wave-profile antiderivatives for
  `α β ≠ 0` and `β = 0` (`α ≠ 0`), with the smooth `β → 0` limit.
- `Papers.arxiv_2012_08470.b1Action`, `b1Action_eq_repaired`, `eikonalNorm_b1Action`,
  `b1ActionZero`, `eikonalNorm_b1ActionZero`, `hasDerivAt_b1Action_lam₁`,
  `hasDerivAt_b1Action_lam₂`, `hasDerivAt_b1Action_lam₃`, `b1PrintedAction`,
  `eikonalNorm_b1PrintedAction_eq`, `b1_printed_eq18_counterexample`: repaired complete action `S`
  (`4 α β λ₁`), parameter derivatives, and counterexample to printed Eq. (18) (`2 α β λ₁`).
- `Papers.arxiv_2012_08470.b1ProperTime`, `eikonalNorm_b1ProperTime`,
  `eikonalNorm_b1Action_div_m`, `b1PrintedProperTime`, `eikonalNorm_b1PrintedProperTime_eq`,
  `b1_printed_eq19_counterexample`: repaired proper time `τ` and counterexample to printed Eq. (19).
- `Papers.arxiv_2012_08470.b1Eikonal`, `b1Eikonal_eq_repaired`, `eikonalNorm_b1Eikonal`,
  `b1EikonalZero`, `eikonalNorm_b1EikonalZero`, `b1PrintedEikonal`,
  `eikonalNorm_b1PrintedEikonal_eq`, `b1_printed_eq23_counterexample`: repaired eikonal `Ψ`
  (`-λ₃²`, `4 α β λ₁`) and counterexample to printed Eq. (23).

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Subsection 2.1 Equations
  (18)–(23) (lines 233–302, 334–345).

## Formalization notes

- Printed Eq. (18) (lines 239–251) and Eq. (19) (lines 263–275) write `2 α β λ₁` instead of
  `4 α β λ₁` in the denominator of the `λ₂²` term, yielding Hamilton–Jacobi / proper-time norms
  `m² - (x³)² λ₂² / f(x⁰)` and `1 - (x³)² λ₂² / f(x⁰)` instead of `m²` and `1`;
  `b1_printed_eq18_counterexample` and `b1_printed_eq19_counterexample` refute them on
  `b1Metric 1 (1/2)`.
- Printed Eq. (20) (lines 281–286) and Eq. (21) (lines 289–292) inherit the missing factor of `2`
  from Eq. (18), writing `2 α β λ₁²` and `α β λ₁` instead of `4 α β λ₁²` and `2 α β λ₁`.
- Printed Eq. (23) (lines 335–344) writes `+λ₃² / (2 λ₁)` instead of `-λ₃² / (2 λ₁)` and
  `2 α β λ₁` instead of `4 α β λ₁`, giving `g(∇Ψ, ∇Ψ) = (x³)² (2 λ₃² - λ₂² / f(x⁰))`;
  `b1_printed_eq23_counterexample` refutes it on `b1Metric 1 (1/2)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

private theorem sub_pos_of_abs_lt_hj {α t : ℝ} (ht : |α| < t) : 0 < t - α :=
  sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)

private theorem add_pos_of_abs_lt_hj {α t : ℝ} (ht : |α| < t) : 0 < t + α := by
  linarith [lt_of_le_of_lt (neg_le_abs α) ht]

/-! ### 1. B1 Wave-Profile Antiderivatives (`α β ≠ 0`, `β = 0`, and Smooth Limit) -/

/-- Wave-profile antiderivative `G(t) = (t - α)^β (t + α)^(-β) / (2 α β)` for model B1
(`α β ≠ 0`, `|α| < t`). -/
def b1AntiderivG (α β t : ℝ) : ℝ :=
  ((t - α) ^ β * (t + α) ^ (-β)) / (2 * α * β)

theorem b1AntiderivG_def (α β t : ℝ) :
    b1AntiderivG α β t = ((t - α) ^ β * (t + α) ^ (-β)) / (2 * α * β) := by
  rw [b1AntiderivG]

@[simp] theorem b1AntiderivG_apply (α β t : ℝ) :
    b1AntiderivG α β t = ((t - α) ^ β * (t + α) ^ (-β)) / (2 * α * β) := by
  rw [b1AntiderivG]

theorem b1AntiderivG_ne_zero {α β t : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ht : |α| < t) :
    b1AntiderivG α β t ≠ 0 := by
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  rw [b1AntiderivG_apply]
  exact div_ne_zero
    (mul_ne_zero (Real.rpow_pos_of_pos hm β).ne' (Real.rpow_pos_of_pos hp (-β)).ne')
    (mul_ne_zero (mul_ne_zero two_ne_zero hα) hβ)

/-- Smoothness (`C^∞`) of `b1AntiderivG α β` on `(|α|, ∞)`. -/
theorem contDiffOn_b1AntiderivG (α β : ℝ) : ContDiffOn ℝ ∞ (b1AntiderivG α β) (Ioi |α|) := by
  intro t (ht : |α| < t)
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  have hr : ContDiffAt ℝ ∞ (fun s : ℝ ↦ ((s - α) ^ β * (s + α) ^ (-β)) / (2 * α * β)) t :=
    (((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne hm.ne').mul
      ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hp.ne')).div_const (2 * α * β)
  exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b1AntiderivG_apply α β s).symm)).contDiffWithinAt

/-- Derivative `G'(t) = 1 / b1Profile α β t` on `|α| < t` when `α ≠ 0` and `β ≠ 0`. -/
theorem hasDerivAt_b1AntiderivG {α β t : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (ht : |α| < t) :
    HasDerivAt (b1AntiderivG α β) (1 / b1Profile α β t) t := by
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  have d1 := ((hasDerivAt_id t).sub_const α).rpow_const (p := β) (Or.inl hm.ne')
  have d2 := ((hasDerivAt_id t).add_const α).rpow_const (p := -β) (Or.inl hp.ne')
  refine (((d1.mul d2).div_const (2 * α * β)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b1AntiderivG_apply α β s).symm)).congr_deriv ?_
  dsimp only [id_eq]
  have hr1 : (t - α) ^ β = (t - α) ^ (β - 1) * (t - α) := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hr2 : (t + α) ^ (-β) = (t + α) ^ (-β - 1) * (t + α) := by
    rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  have hr3 : (t - α) ^ (β - 1) = 1 / (t - α) ^ (1 - β) := by
    rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hm.le, one_div]
  have hr4 : (t + α) ^ (-β - 1) = 1 / (t + α) ^ (1 + β) := by
    rw [show -β - 1 = -(1 + β) by ring, Real.rpow_neg hp.le, one_div]
  rw [b1Profile_apply, hr1, hr2, hr3, hr4]
  have hp1 : (t - α) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hp2 : (t + α) ^ (1 + β) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  field_simp [hα, hβ, hm.ne', hp.ne', hp1, hp2]
  ring

/-- Logarithmic wave-profile antiderivative `G₀(t) = log ((t - α) / (t + α)) / (2 α)` for the
degenerate parameter `β = 0` (`α ≠ 0`, `|α| < t`). -/
def b1AntiderivGZero (α t : ℝ) : ℝ :=
  Real.log ((t - α) / (t + α)) / (2 * α)

theorem b1AntiderivGZero_def (α t : ℝ) :
    b1AntiderivGZero α t = Real.log ((t - α) / (t + α)) / (2 * α) := by
  rw [b1AntiderivGZero]

@[simp] theorem b1AntiderivGZero_apply (α t : ℝ) :
    b1AntiderivGZero α t = Real.log ((t - α) / (t + α)) / (2 * α) := by
  rw [b1AntiderivGZero]

theorem b1AntiderivGZero_ne_zero {α t : ℝ} (hα : α ≠ 0) (ht : |α| < t) :
    b1AntiderivGZero α t ≠ 0 := by
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  have hq : 0 < (t - α) / (t + α) := div_pos hm hp
  have hne1 : (t - α) / (t + α) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hp.ne'] at h
    exact hα (by linarith)
  rw [b1AntiderivGZero_apply]
  exact div_ne_zero ((Real.log_ne_zero_of_pos_of_ne_one hq hne1)) (mul_ne_zero two_ne_zero hα)

/-- Smoothness (`C^∞`) of `b1AntiderivGZero α` on `(|α|, ∞)`. -/
theorem contDiffOn_b1AntiderivGZero (α : ℝ) : ContDiffOn ℝ ∞ (b1AntiderivGZero α) (Ioi |α|) := by
  intro t (ht : |α| < t)
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  have hq : (t - α) / (t + α) ≠ 0 := (div_pos hm hp).ne'
  have hr : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.log ((s - α) / (s + α)) / (2 * α)) t :=
    (((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      hp.ne').log hq).div_const (2 * α)
  exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b1AntiderivGZero_apply α s).symm)).contDiffWithinAt

/-- Derivative `G₀'(t) = 1 / b1Profile α 0 t` on `|α| < t` when `α ≠ 0`. -/
theorem hasDerivAt_b1AntiderivGZero {α t : ℝ} (hα : α ≠ 0) (ht : |α| < t) :
    HasDerivAt (b1AntiderivGZero α) (1 / b1Profile α 0 t) t := by
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  have hq_pos : 0 < (t - α) / (t + α) := div_pos hm hp
  have hd_sub := (hasDerivAt_id t).sub_const α
  have hd_add := (hasDerivAt_id t).add_const α
  have hd_q := hd_sub.div hd_add hp.ne'
  have hd_log := hd_q.log hq_pos.ne'
  refine ((hd_log.div_const (2 * α)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b1AntiderivGZero_apply α s).symm)).congr_deriv ?_
  dsimp only [id_eq, Pi.div_apply]
  rw [b1Profile_eq_of_beta_eq_zero]
  field_simp [hα, hm.ne', hp.ne', (sub_ne_zero.mpr (by nlinarith : t ^ 2 ≠ α ^ 2))]
  ring

/-- Smooth `β → 0` limit of the normalized B1 antiderivative:
`((t - α)^β (t + α)^(-β) - 1) / (2 α β) → log((t - α)/(t + α)) / (2 α)` as `β → 0`. -/
theorem tendsto_b1AntiderivG_beta_zero {α t : ℝ} (hα : α ≠ 0) (ht : |α| < t) :
    Tendsto (fun β ↦ b1AntiderivG α β t - 1 / (2 * α * β)) (𝓝[≠] 0)
      (𝓝 (b1AntiderivGZero α t)) := by
  have hm : 0 < t - α := sub_pos_of_abs_lt_hj ht
  have hp : 0 < t + α := add_pos_of_abs_lt_hj ht
  let u : ℝ := (t - α) / (t + α)
  have hu : 0 < u := div_pos hm hp
  have hdr : HasDerivAt (fun β : ℝ ↦ u ^ β) (Real.log u) 0 := by
    have hexp : (fun β : ℝ ↦ u ^ β) = fun β ↦ Real.exp (Real.log u * β) :=
      funext fun β ↦ Real.rpow_def_of_pos hu β
    have hlin : HasDerivAt (fun β : ℝ ↦ Real.log u * β) (Real.log u) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.log u)
    rw [hexp]; simpa [mul_zero, Real.exp_zero] using hlin.exp
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hdr).div_const (2 * α)
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun β (hβ : β ≠ 0) ↦ ?_)
  have hpow : u ^ β = (t - α) ^ β * (t + α) ^ (-β) := by
    rw [Real.div_rpow hm.le hp.le, div_eq_mul_inv, Real.rpow_neg hp.le]
  simp only [slope_def_field, sub_zero, Real.rpow_zero, b1AntiderivG_apply, ← hpow]
  field_simp [hα, hβ]

/-! ### 2. Hamilton–Jacobi Action `S`, Derivatives `∂S/∂λ_a`, and Counterexample to Eq. (18) -/

/-- Repaired separated test-particle Hamilton–Jacobi action `S` (`4 α β λ₁`) for model B1
(`α β λ₁ ≠ 0`). -/
def b1Action (α β m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedAction (b1AntiderivG α β) m lam₁ lam₂ lam₃ F₀ x

theorem b1Action_def (α β m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1Action α β m lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedAction (b1AntiderivG α β) m lam₁ lam₂ lam₃ F₀ x := by
  rw [b1Action]

/-- Explicit repaired coordinate form of `b1Action`. -/
theorem b1Action_eq_repaired (α β m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1Action α β m lam₁ lam₂ lam₃ F₀ x =
      (lam₃ / (2 * lam₁)) * x 0 -
        (lam₂ ^ 2 / (4 * α * β * lam₁)) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) +
        lam₁ * x 1 + lam₂ * x 2 + m * Real.log (x 3) +
        Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2) -
        m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2)) + F₀ := by
  rw [b1Action_def, waveSeparatedAction_def, waveRadialS₃_def, b1AntiderivG_apply]; ring

/-- `b1Action` solves the Hamilton–Jacobi PDE `g(∇S, ∇S) = m²` on `b1Metric α β` for `α ≠ 0`,
`β ≠ 0`, `m > 0`, and `λ₁ ≠ 0`. -/
theorem eikonalNorm_b1Action {α β m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1Action α β m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = m ^ 2 := by
  rw [b1Metric_def]
  exact eikonalNorm_waveSeparatedAction _ _ _ hm hlam₁ x
    (hasDerivAt_b1AntiderivG hα hβ (mem_b1Domain.mp x.2).1) hx3 hD

/-- Separated Hamilton–Jacobi action `S₀` for the degenerate exponent `β = 0` (`α ≠ 0`). -/
def b1ActionZero (α m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedAction (b1AntiderivGZero α) m lam₁ lam₂ lam₃ F₀ x

theorem b1ActionZero_def (α m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1ActionZero α m lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedAction (b1AntiderivGZero α) m lam₁ lam₂ lam₃ F₀ x := by
  rw [b1ActionZero]

/-- `b1ActionZero` solves the Hamilton–Jacobi PDE `g(∇S₀, ∇S₀) = m²` on `b1Metric α 0`. -/
theorem eikonalNorm_b1ActionZero {α m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α 0).eikonalNorm
        (fun y : b1Domain α ↦ b1ActionZero α m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = m ^ 2 := by
  rw [b1Metric_def]
  exact eikonalNorm_waveSeparatedAction _ _ _ hm hlam₁ x
    (hasDerivAt_b1AntiderivGZero hα (mem_b1Domain.mp x.2).1) hx3 hD

/-- Repaired derivative of `b1Action` with respect to `λ₁` (`∂S/∂λ₁`, denominator `4 α β λ₁²`). -/
theorem hasDerivAt_b1Action_lam₁ {α β m lam₁ lam₂ lam₃ c₁ : ℝ} {F : ℝ → ℝ}
    (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₁ lam₁) (x : Fin 4 → ℝ) :
    HasDerivAt (fun l₁ ↦ b1Action α β m l₁ lam₂ lam₃ (F l₁) x)
      (lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁) lam₁ := by
  have hd := hasDerivAt_waveSeparatedAction_lam₁ (G := b1AntiderivG α β) (m := m) (lam₂ := lam₂)
    (lam₃ := lam₃) hlam₁ hF x
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun l₁ ↦
    (b1Action_def α β m l₁ lam₂ lam₃ (F l₁) x).symm)).congr_deriv ?_
  rw [b1AntiderivG_apply]; ring

/-- Repaired derivative of `b1Action` with respect to `λ₂` (`∂S/∂λ₂`, denominator `2 α β λ₁`). -/
theorem hasDerivAt_b1Action_lam₂ {α β m lam₁ lam₂ lam₃ c₂ : ℝ} {F : ℝ → ℝ}
    (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₂ lam₂) (x : Fin 4 → ℝ) :
    HasDerivAt (fun l₂ ↦ b1Action α β m lam₁ l₂ lam₃ (F l₂) x)
      (-lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) + x 2 + c₂) lam₂ := by
  have hd := hasDerivAt_waveSeparatedAction_lam₂ (G := b1AntiderivG α β) (m := m) (lam₁ := lam₁)
    (lam₃ := lam₃) hlam₁ hF x
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun l₂ ↦
    (b1Action_def α β m lam₁ l₂ lam₃ (F l₂) x).symm)).congr_deriv ?_
  rw [b1AntiderivG_apply]; ring

/-- Derivative of `b1Action` with respect to `λ₃` (`∂S/∂λ₃`, matching Eq. (22)). -/
theorem hasDerivAt_b1Action_lam₃ {α β m lam₁ lam₂ lam₃ c₃ : ℝ} {F : ℝ → ℝ}
    (hm : 0 < m) (x : Fin 4 → ℝ) (hD : 0 < m ^ 2 - lam₃ * (x 3) ^ 2)
    (hF : HasDerivAt F c₃ lam₃) :
    HasDerivAt (fun l₃ ↦ b1Action α β m lam₁ lam₂ l₃ (F l₃) x)
      (x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃)
      lam₃ :=
  (hasDerivAt_waveSeparatedAction_lam₃ (G := b1AntiderivG α β) (lam₁ := lam₁) (lam₂ := lam₂)
    hm x hD hF).congr_of_eventuallyEq (Eventually.of_forall fun l₃ ↦
      (b1Action_def α β m lam₁ lam₂ l₃ (F l₃) x).symm)

/-- Printed Hamilton–Jacobi action expression from Eq. (18) with the factor-of-2 error
`2 α β λ₁`. -/
def b1PrintedAction (α β m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedAction (fun t ↦ 2 * b1AntiderivG α β t) m lam₁ lam₂ lam₃ F₀ x

theorem b1PrintedAction_def (α β m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1PrintedAction α β m lam₁ lam₂ lam₃ F₀ x =
      (lam₃ / (2 * lam₁)) * x 0 -
        (lam₂ ^ 2 / (2 * α * β * lam₁)) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) +
        lam₁ * x 1 + lam₂ * x 2 + m * Real.log (x 3) +
        Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2) -
        m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2)) + F₀ := by
  rw [b1PrintedAction, waveSeparatedAction_def, waveRadialS₃_def, b1AntiderivG_apply]; ring

/-- Exact Hamilton–Jacobi norm `m² - (x³)² λ₂² / f(x⁰)` of the printed Eq. (18) expression. -/
theorem eikonalNorm_b1PrintedAction_eq {α β m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedAction α β m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x =
      m ^ 2 - ((x : Fin 4 → ℝ) 3) ^ 2 * lam₂ ^ 2 / b1Profile α β ((x : Fin 4 → ℝ) 0) := by
  have hG2 : HasDerivAt (fun t ↦ 2 * b1AntiderivG α β t)
      (2 / b1Profile α β (x.1 0)) (x.1 0) := by
    refine ((hasDerivAt_b1AntiderivG hα hβ (mem_b1Domain.mp x.2).1).const_mul 2).congr_deriv ?_
    ring
  have hS₀ : HasDerivAt (fun t : ℝ ↦ (lam₃ * t - lam₂ ^ 2 * (2 * b1AntiderivG α β t)) / (2 * lam₁))
      ((lam₃ - 2 * lam₂ ^ 2 / b1Profile α β (x.1 0)) / (2 * lam₁)) (x.1 0) := by
    have h1 := ((hasDerivAt_id (x.1 0)).const_mul lam₃).sub (hG2.const_mul (lam₂ ^ 2))
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_; ring
  have hproj0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (waveCoordProj 0) x.1 :=
    (waveCoordProj 0).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply 0 z).symm)
  have hproj3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 3) (waveCoordProj 3) x.1 :=
    (waveCoordProj 3).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply 3 z).symm)
  have d0 := hS₀.comp_hasFDerivAt x.1 hproj0
  have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • waveCoordProj 1) x.1 := by
    simpa using (waveCoordProj 1).hasFDerivAt.const_mul lam₁
  have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • waveCoordProj 2) x.1 := by
    simpa using (waveCoordProj 2).hasFDerivAt.const_mul lam₂
  have d3 := (hasDerivAt_waveRadialS₃_z hm hx3 hD).comp_hasFDerivAt x.1 hproj3
  have hfd : HasFDerivAt (b1PrintedAction α β m lam₁ lam₂ lam₃ F₀)
      (((lam₃ - 2 * lam₂ ^ 2 / b1Profile α β (x.1 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 +
        (Real.sqrt (m ^ 2 - lam₃ * (x.1 3) ^ 2) / x.1 3) • waveCoordProj 3) x.1 :=
    ((((d0.add d1).add d2).add d3).add_const F₀).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change b1PrintedAction α β m lam₁ lam₂ lam₃ F₀ y =
          (lam₃ * y 0 - lam₂ ^ 2 * (2 * b1AntiderivG α β (y 0))) / (2 * lam₁) +
            lam₁ * y 1 + lam₂ * y 2 + waveRadialS₃ m lam₃ (y 3) + F₀
        rw [b1PrintedAction, waveSeparatedAction_def])
  rw [b1Metric_def, eikonalNorm_waveMetric_eq, hfd.fderiv]
  simp only [add_apply, smul_apply, waveCoordProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
  have hsq : Real.sqrt (m ^ 2 - (x.1 3) ^ 2 * lam₃) ^ 2 = m ^ 2 - lam₃ * (x.1 3) ^ 2 := by
    rw [mul_comm ((x.1 3) ^ 2) lam₃]; exact Real.sq_sqrt hD.le
  have hf_ne : b1Profile α β ((x : Fin 4 → ℝ) 0) ≠ 0 :=
    (b1Profile_pos (mem_b1Domain.mp x.2).1).ne'
  field_simp [hlam₁, hx3.ne', hf_ne]
  rw [hsq]; ring

/-- **Genuine-carrier counterexample to printed Eq. (18)**: on `b1Metric 1 (1/2)` (satisfying
`α ≠ 0`, `-1 < β < 1`, non-conformally flat Petrov type N radiation solution) at `(2, 0, 0, 1)`,
`b1PrintedAction` fails `g(∇S, ∇S) = m²` for `(m, λ₁, λ₂, λ₃, F₀) = (1, 1, 1, 0, 0)`. -/
theorem b1_printed_eq18_counterexample :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 1]
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedAction α β 1 1 1 0 0 (y : Fin 4 → ℝ))
        ⟨x, by rw [mem_b1Domain]; norm_num [x, α]⟩ ≠ 1 ^ 2 := by
  intro α β x
  have hx : x ∈ b1Domain α := by rw [mem_b1Domain]; norm_num [x, α]
  refine ⟨by norm_num [α], by norm_num [β], by norm_num [β], ?_⟩
  have he := eikonalNorm_b1PrintedAction_eq (α := α) (β := β) (m := 1) (lam₁ := 1)
    (lam₂ := 1) (lam₃ := 0) (F₀ := 0) (by norm_num [α]) (by norm_num [β]) one_pos one_ne_zero
    ⟨x, hx⟩ (by simp [x]) (by norm_num [x])
  have hf_pos : 0 < b1Profile α β (x 0) := b1Profile_pos (mem_b1Domain.mp hx).1
  rw [he]
  intro h1
  have hdiv : ((x 3) ^ 2 * (1 : ℝ) ^ 2 / b1Profile α β (x 0)) = 0 := by linarith
  have hpos : 0 < (x 3) ^ 2 * (1 : ℝ) ^ 2 / b1Profile α β (x 0) :=
    div_pos (by simp [x]) hf_pos
  linarith

/-! ### 3. Repaired Proper Time and Counterexample to Eq. (19) -/

/-- Repaired unit-mass (`m = 1`) proper-time integral `τ = S` for model B1 (`α β λ₁ ≠ 0`). -/
def b1ProperTime (α β lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  b1Action α β 1 lam₁ lam₂ lam₃ 0 x

theorem b1ProperTime_def (α β lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) :
    b1ProperTime α β lam₁ lam₂ lam₃ x = b1Action α β 1 lam₁ lam₂ lam₃ 0 x := by
  rw [b1ProperTime]

/-- The repaired proper-time integral `b1ProperTime` satisfies unit eikonal norm `1` on
`b1Metric α β` for `α ≠ 0`, `β ≠ 0`, `λ₁ ≠ 0`. -/
theorem eikonalNorm_b1ProperTime {α β lam₁ lam₂ lam₃ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < 1 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1ProperTime α β lam₁ lam₂ lam₃ (y : Fin 4 → ℝ)) x = 1 := by
  simpa [b1ProperTime_def] using eikonalNorm_b1Action (α := α) (β := β) (m := 1) (lam₁ := lam₁)
    (lam₂ := lam₂) (lam₃ := lam₃) (F₀ := 0) hα hβ one_pos hlam₁ x hx3 (by simpa using hD)

/-- Rescaled action `b1Action / m` also has unit eikonal norm `1` on `b1Metric α β`. -/
theorem eikonalNorm_b1Action_div_m {α β m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1Action α β m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) x = 1 := by
  have heq : (fun y : b1Domain α ↦ b1Action α β m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) =
      fun y : b1Domain α ↦
        waveSeparatedActionBranch 1 (b1AntiderivG α β) m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m :=
    funext fun y ↦ by rw [b1Action_def, waveSeparatedAction_def, waveSeparatedActionBranch_def,
      one_mul]
  rw [b1Metric_def, heq]
  exact eikonalNorm_waveSeparatedActionBranch_div_m (σ := 1) _ _ _ (by norm_num) hm hlam₁ x
    (hasDerivAt_b1AntiderivG hα hβ (mem_b1Domain.mp x.2).1) hx3 hD

/-- Printed unit-mass proper-time expression from Eq. (19) with the factor-of-2 error `2 α β λ₁`. -/
def b1PrintedProperTime (α β lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  b1PrintedAction α β 1 lam₁ lam₂ lam₃ 0 x

theorem b1PrintedProperTime_def (α β lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) :
    b1PrintedProperTime α β lam₁ lam₂ lam₃ x =
      lam₃ * x 0 / (2 * lam₁) -
        lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) +
        lam₁ * x 1 + lam₂ * x 2 + Real.sqrt (1 - lam₃ * (x 3) ^ 2) + Real.log (x 3) -
        Real.log (1 + Real.sqrt (1 - lam₃ * (x 3) ^ 2)) := by
  rw [b1PrintedProperTime, b1PrintedAction_def]; simp only [one_pow, one_mul, add_zero]; ring

/-- Exact eikonal norm `1 - (x³)² λ₂² / f(x⁰)` of the printed Eq. (19) expression. -/
theorem eikonalNorm_b1PrintedProperTime_eq {α β lam₁ lam₂ lam₃ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < 1 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedProperTime α β lam₁ lam₂ lam₃ (y : Fin 4 → ℝ)) x =
      1 - ((x : Fin 4 → ℝ) 3) ^ 2 * lam₂ ^ 2 / b1Profile α β ((x : Fin 4 → ℝ) 0) := by
  simpa [b1PrintedProperTime] using eikonalNorm_b1PrintedAction_eq hα hβ one_pos hlam₁ x hx3
    (by simpa using hD)

/-- **Genuine-carrier counterexample to printed Eq. (19)**: on `b1Metric 1 (1/2)` at `(2, 0, 0, 1)`,
`b1PrintedProperTime 1 (1/2) 1 1 0` has eikonal norm `≠ 1`. -/
theorem b1_printed_eq19_counterexample :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 1]
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedProperTime α β 1 1 0 (y : Fin 4 → ℝ))
        ⟨x, by rw [mem_b1Domain]; norm_num [x, α]⟩ ≠ 1 := by
  simpa [b1PrintedProperTime] using b1_printed_eq18_counterexample

/-! ### 4. Repaired Eikonal Function and Counterexample to Eq. (23) -/

/-- Repaired separated eikonal function `Ψ` (`-λ₃²`, `4 α β λ₁`) for model B1 (`α β λ₁ ≠ 0`). -/
def b1Eikonal (α β lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedEikonal (b1AntiderivG α β) lam₁ lam₂ lam₃ F₀ x

theorem b1Eikonal_def (α β lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1Eikonal α β lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedEikonal (b1AntiderivG α β) lam₁ lam₂ lam₃ F₀ x := by
  rw [b1Eikonal]

/-- Explicit repaired coordinate form of `b1Eikonal`. -/
theorem b1Eikonal_eq_repaired (α β lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1Eikonal α β lam₁ lam₂ lam₃ F₀ x =
      -(lam₃ ^ 2 / (2 * lam₁)) * x 0 -
        (lam₂ ^ 2 / (4 * α * β * lam₁)) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) +
        lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀ := by
  rw [b1Eikonal_def, waveSeparatedEikonal_def, b1AntiderivG_apply]; ring

/-- `b1Eikonal` solves the eikonal PDE `g(∇Ψ, ∇Ψ) = 0` everywhere on `b1Domain α` for `α ≠ 0`,
`β ≠ 0`, and `λ₁ ≠ 0`. -/
theorem eikonalNorm_b1Eikonal {α β lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1Eikonal α β lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = 0 := by
  rw [b1Metric_def]
  exact eikonalNorm_waveSeparatedEikonal _ _ _ hlam₁ x
    (hasDerivAt_b1AntiderivG hα hβ (mem_b1Domain.mp x.2).1)

/-- Separated eikonal function `Ψ₀` for the degenerate exponent `β = 0` (`α ≠ 0`). -/
def b1EikonalZero (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedEikonal (b1AntiderivGZero α) lam₁ lam₂ lam₃ F₀ x

theorem b1EikonalZero_def (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1EikonalZero α lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedEikonal (b1AntiderivGZero α) lam₁ lam₂ lam₃ F₀ x := by
  rw [b1EikonalZero]

/-- `b1EikonalZero` solves the eikonal PDE `g(∇Ψ₀, ∇Ψ₀) = 0` everywhere on `b1Metric α 0`. -/
theorem eikonalNorm_b1EikonalZero {α lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α) :
    (b1Metric α 0).eikonalNorm
        (fun y : b1Domain α ↦ b1EikonalZero α lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = 0 := by
  rw [b1Metric_def]
  exact eikonalNorm_waveSeparatedEikonal _ _ _ hlam₁ x
    (hasDerivAt_b1AntiderivGZero hα (mem_b1Domain.mp x.2).1)

/-- Printed eikonal expression from Eq. (23) with both errors (`+λ₃²` sign and `2 α β λ₁`). -/
def b1PrintedEikonal (α β lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (lam₃ ^ 2 / (2 * lam₁)) * x 0 -
    (lam₂ ^ 2 / (2 * α * β * lam₁)) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) +
    lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀

theorem b1PrintedEikonal_def (α β lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b1PrintedEikonal α β lam₁ lam₂ lam₃ F₀ x =
      (lam₃ ^ 2 / (2 * lam₁)) * x 0 -
        (lam₂ ^ 2 / (2 * α * β * lam₁)) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) +
        lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀ := by
  rw [b1PrintedEikonal]

/-- Exact eikonal norm `(x³)² (2 λ₃² - λ₂² / f(x⁰))` of the printed Eq. (23) expression. -/
theorem eikonalNorm_b1PrintedEikonal_eq {α β lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hlam₁ : lam₁ ≠ 0) (x : b1Domain α) :
    (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedEikonal α β lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x =
      ((x : Fin 4 → ℝ) 3) ^ 2 * (2 * lam₃ ^ 2 - lam₂ ^ 2 / b1Profile α β ((x : Fin 4 → ℝ) 0)) := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hG2 : HasDerivAt (fun t ↦ 2 * b1AntiderivG α β t)
      (2 / b1Profile α β (x.1 0)) (x.1 0) := by
    refine ((hasDerivAt_b1AntiderivG hα hβ hx0).const_mul 2).congr_deriv ?_; ring
  have hΨ₀ : HasDerivAt
      (fun t : ℝ ↦ (lam₃ ^ 2 * t - lam₂ ^ 2 * (2 * b1AntiderivG α β t)) / (2 * lam₁))
      ((lam₃ ^ 2 - 2 * lam₂ ^ 2 / b1Profile α β (x.1 0)) / (2 * lam₁)) (x.1 0) := by
    have h1 := ((hasDerivAt_id (x.1 0)).const_mul (lam₃ ^ 2)).sub (hG2.const_mul (lam₂ ^ 2))
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_; ring
  have hproj0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (waveCoordProj 0) x.1 :=
    (waveCoordProj 0).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply 0 z).symm)
  have d0 := hΨ₀.comp_hasFDerivAt x.1 hproj0
  have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • waveCoordProj 1) x.1 := by
    simpa using (waveCoordProj 1).hasFDerivAt.const_mul lam₁
  have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • waveCoordProj 2) x.1 := by
    simpa using (waveCoordProj 2).hasFDerivAt.const_mul lam₂
  have d3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₃ * y 3) (lam₃ • waveCoordProj 3) x.1 := by
    simpa using (waveCoordProj 3).hasFDerivAt.const_mul lam₃
  have hfd : HasFDerivAt (b1PrintedEikonal α β lam₁ lam₂ lam₃ F₀)
      (((lam₃ ^ 2 - 2 * lam₂ ^ 2 / b1Profile α β (x.1 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 + lam₃ • waveCoordProj 3) x.1 :=
    ((((d0.add d1).add d2).add d3).add_const F₀).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change b1PrintedEikonal α β lam₁ lam₂ lam₃ F₀ y =
          (lam₃ ^ 2 * y 0 - lam₂ ^ 2 * (2 * b1AntiderivG α β (y 0))) / (2 * lam₁) +
            lam₁ * y 1 + lam₂ * y 2 + lam₃ * y 3 + F₀
        rw [b1PrintedEikonal_def, b1AntiderivG_apply]
        ring)
  rw [b1Metric_def, eikonalNorm_waveMetric_eq, hfd.fderiv]
  simp only [add_apply, smul_apply, waveCoordProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
  have hf_ne : b1Profile α β ((x : Fin 4 → ℝ) 0) ≠ 0 := (b1Profile_pos hx0).ne'
  field_simp [hlam₁, hf_ne]; ring

/-- **Genuine-carrier counterexample to printed Eq. (23)**: on `b1Metric 1 (1/2)` at
`(2, 0, 0, 1)` with `(λ₁, λ₂, λ₃, F₀) = (1, 0, 1, 0)`, `b1PrintedEikonal` has eikonal norm
`2 ≠ 0` (and with `(1, 1, 0, 0)` it has negative eikonal norm `-1 / f(2) ≠ 0`). -/
theorem b1_printed_eq23_counterexample :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![2, 0, 0, 1]
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (b1Metric α β).eikonalNorm
        (fun y : b1Domain α ↦ b1PrintedEikonal α β 1 0 1 0 (y : Fin 4 → ℝ))
        ⟨x, by rw [mem_b1Domain]; norm_num [x, α]⟩ = 2 := by
  intro α β x
  have hx : x ∈ b1Domain α := by rw [mem_b1Domain]; norm_num [x, α]
  refine ⟨by norm_num [α], by norm_num [β], by norm_num [β], ?_⟩
  rw [eikonalNorm_b1PrintedEikonal_eq (by norm_num [α]) (by norm_num [β]) one_ne_zero ⟨x, hx⟩]
  simp [x]

end Papers.arxiv_2012_08470

end
