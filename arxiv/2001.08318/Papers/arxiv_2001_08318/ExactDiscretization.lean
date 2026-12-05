module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esteban Jiménez-Rodríguez,
   Rodrigo Aldana-López, Juan D. Sánchez-Torres, David Gómez-Gutiérrez, and
   Alexander G. Loukianov, "Consistent Discretization of a Class of Predefined-Time Stable
   Systems", arXiv:2001.08318v1, https://arxiv.org/abs/2001.08318 (2020-01-22). Original paper
   copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2001_08318.ContinuousSystem

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Discretization of Predefined-Time Stable Class-$\mathcal{K}^1$ Systems

This module formalizes Section 3 of `arXiv:2001.08318v1`:

1. **Direct exact discretization (Eqs. (4)–(7))**:
   - `Papers.arxiv_2001_08318.exactDiscreteStep` and
     `Papers.arxiv_2001_08318.exactDiscreteSeq`: explicit discrete-time update
     $x_{k+1} = \kappa^{-1}(\max\{\kappa(|x_k|)^{1-\rho_2} - h/\rho_1, 0\}^{1/(1-\rho_2)})
     \,\mathrm{sgn}_0(x_k)$,
     its representation via `ODE.signumResolvent` and `ODE.signedClassKOnePow`, equivalence with
     the set-valued implicit inclusion
     `signedClassKOnePow κ ρ₂ x ∈ shiftedSignumSet κ ρ₂ (h / ρ₁) x'`, and global monotonicity of
     `exactDiscreteStep κ ρ₁ ρ₂ h` on $\mathbb{R}$.
2. **Exact sample-point equivalence and uniform settling-time bound**:
   - `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_ptsysClosedSol` (Theorem 6):
     $x_k = x(k h)$ for every $k \in \mathbb{N}$ and
     $x^0 \in \mathbb{R}$, bridged to global forward Filippov solutions via
     `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_filippovSol`.
   - `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_zero_of_ceil_le` (Corollary 7):
     $x_k = 0$ for every $k \ge \lceil \rho_1 / h \rceil$.
3. **Parallel with implicit Euler discretization (Eq. (8)) and numerical chattering**:
   - `Papers.arxiv_2001_08318.transformedSetField` and
     `Papers.arxiv_2001_08318.isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`: transformed
     Filippov differential inclusion $\dot{w} \in -(1 / \rho_1)\,\mathrm{sgn}(w)$ satisfied by
     $w(t) = y_{\rho_2}(x(t))$.
   - `Papers.arxiv_2001_08318.isImplicitEulerTransformedStep_signedClassKOnePow_iff`: exact
     equivalence between implicit Euler discretization
     $w_{k+1} \in w_k - (h / \rho_1)\,\mathrm{sgn}(w_{k+1})$ and `exactDiscreteStep` in original
     coordinates.
   - `Papers.arxiv_2001_08318.explicitEulerTransformedSeq_chattering`: $\mathcal{O}(h)$ numerical
     chattering of explicit Euler on $\dot{w} = -(1 / \rho_1)\,\mathrm{sgn}(w)$ (Remark 9).
4. **Arctangent discretization benchmark (Example 8)**:
   - `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_small_step`,
     `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_large_step`, and
     `Papers.arxiv_2001_08318.exampleTwoExplicitEuler_overshoot`: exact settling of the
     discretization for $\kappa(r) = (2/\pi)\arctan(r)$, $\rho_1 = 1$, $\rho_2 = 1/2$, $x^0 = 10$
     at $h = 0.02$ ($k \ge 50$) and $h = 0.0651318636497$ ($k \ge 16$), contrasted with sign
     overshoot of explicit Euler at $h = 0.0651318636497$.

## Main declarations

- `Papers.arxiv_2001_08318.exactDiscreteStep`, `Papers.arxiv_2001_08318.exactDiscreteSeq`:
  exact one-step map and discrete trajectory on $\mathbb{R}$.
- `Papers.arxiv_2001_08318.exactDiscreteStep_eq_signumResolvent`,
  `Papers.arxiv_2001_08318.exactDiscreteStep_iff_mem_shiftedSignumSet`,
  `Papers.arxiv_2001_08318.monotone_exactDiscreteStep`: resolvent representation,
  implicit-inclusion equivalence, and global monotonicity.
- `Papers.arxiv_2001_08318.ptsysClosedSol_eq_exactDiscreteStep`,
  `Papers.arxiv_2001_08318.ptsysClosedSol_add`,
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_filippovSol`,
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_zero_of_ceil_le`: sample-point equivalence and
  ceiling settling-time bound.
- `Papers.arxiv_2001_08318.transformedSetField`,
  `Papers.arxiv_2001_08318.isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.isImplicitEulerTransformedStep`,
  `Papers.arxiv_2001_08318.isImplicitEulerTransformedStep_signedClassKOnePow_iff`,
  `Papers.arxiv_2001_08318.explicitEulerTransformedSeq_chattering`: transformed implicit-Euler
  equivalence and explicit-Euler chattering witness.
- `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_small_step`,
  `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_large_step`,
  `Papers.arxiv_2001_08318.exampleTwoExplicitEuler_overshoot`: Example 8 verification.

## Source correspondence

Formalized from `arXiv:2001.08318v1` (*Consistent Discretization of a Class of Predefined-Time
Stable Systems*):

- Section 3.1, Eqs. (4)–(7):
  `Papers.arxiv_2001_08318.exactDiscreteStep`, `Papers.arxiv_2001_08318.exactDiscreteSeq`,
  `Papers.arxiv_2001_08318.exactDiscreteStep_eq_signumResolvent`,
  `Papers.arxiv_2001_08318.exactDiscreteStep_iff_mem_shiftedSignumSet`.
- Section 3.1, Theorem 6:
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_filippovSol`.
- Section 3.1, Corollary 7:
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_settling_le`,
  `Papers.arxiv_2001_08318.exactDiscreteSeq_eq_zero_of_ceil_le`.
- Section 3.1, Example 8:
  `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_small_step`,
  `Papers.arxiv_2001_08318.exampleTwoExactSeq_eq_zero_of_large_step`,
  `Papers.arxiv_2001_08318.exampleTwoExplicitEuler_overshoot`.
- Section 3.2, Eq. (8) and Remark 9:
  `Papers.arxiv_2001_08318.transformedSetField`,
  `Papers.arxiv_2001_08318.isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`,
  `Papers.arxiv_2001_08318.isImplicitEulerTransformedStep`,
  `Papers.arxiv_2001_08318.isImplicitEulerTransformedStep_signedClassKOnePow_iff`,
  `Papers.arxiv_2001_08318.explicitEulerTransformedSeq_chattering`.

## Formalization notes

None.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Topology InnerProductSpace
open ODE

namespace Papers.arxiv_2001_08318

/-! ## 1. Exact Discretization Map, Resolvent Representation, and Monotonicity -/

section ExactStep

/-- Explicit exact discretization step
`κ⁻¹ (max (κ |x| ^ (1 - ρ₂) - h / ρ₁) 0 ^ (1 / (1 - ρ₂))) * scalarSgn x` on `ℝ`. -/
noncomputable def exactDiscreteStep (κ : ℝ → ℝ) (ρ₁ ρ₂ h x : ℝ) : ℝ :=
  classKOneInv κ (max (κ |x| ^ (1 - ρ₂) - h / ρ₁) 0 ^ (1 / (1 - ρ₂))) * scalarSgn x

/-- Definitional unfolding of `exactDiscreteStep`. -/
theorem exactDiscreteStep_def (κ : ℝ → ℝ) (ρ₁ ρ₂ h x : ℝ) :
    exactDiscreteStep κ ρ₁ ρ₂ h x =
      classKOneInv κ (max (κ |x| ^ (1 - ρ₂) - h / ρ₁) 0 ^ (1 / (1 - ρ₂))) * scalarSgn x := rfl

@[simp, grind =]
theorem exactDiscreteStep_zero (κ : ℝ → ℝ) (ρ₁ ρ₂ h : ℝ) :
    exactDiscreteStep κ ρ₁ ρ₂ h 0 = 0 := by
  simp [exactDiscreteStep_def]

@[simp, grind =]
theorem exactDiscreteStep_neg (κ : ℝ → ℝ) (ρ₁ ρ₂ h x : ℝ) :
    exactDiscreteStep κ ρ₁ ρ₂ h (-x) = -exactDiscreteStep κ ρ₁ ρ₂ h x := by
  simp [exactDiscreteStep_def]

/-- Evaluation of `exactDiscreteStep` at nonnegative inputs `0 ≤ x` when `0 < ρ₁`, `ρ₂ < 1`, and
`0 ≤ h`. -/
theorem exactDiscreteStep_of_nonneg {κ : ℝ → ℝ} (hκ : IsClassKOne κ) {ρ₁ ρ₂ h : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 ≤ h) {x : ℝ} (hx : 0 ≤ x) :
    exactDiscreteStep κ ρ₁ ρ₂ h x =
      classKOneInv κ (max (κ x ^ (1 - ρ₂) - h / ρ₁) 0 ^ (1 / (1 - ρ₂))) := by
  rcases hx.eq_or_lt with rfl | hpos
  · have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
    rw [exactDiscreteStep_zero, hκ.map_zero, Real.zero_rpow hp.ne', zero_sub,
      max_eq_right (neg_nonpos.mpr (div_nonneg hh hρ₁.le)),
      Real.zero_rpow (one_div_ne_zero hp.ne'), classKOneInv_zero]
  · rw [exactDiscreteStep_def, abs_of_pos hpos, scalarSgn_of_pos hpos, mul_one]

/-- Resolvent formula
`exactDiscreteStep κ ρ₁ ρ₂ h x = signumResolvent κ ρ₂ (h / ρ₁) (y_{ρ₂}(x))`. -/
theorem exactDiscreteStep_eq_signumResolvent {κ : ℝ → ℝ} (hκ : IsClassKOne κ) (ρ₁ : ℝ)
    {ρ₂ : ℝ} (hρ₂ : ρ₂ < 1) (h x : ℝ) :
    exactDiscreteStep κ ρ₁ ρ₂ h x =
      signumResolvent κ ρ₂ (h / ρ₁) (signedClassKOnePow κ ρ₂ x) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < κ |x| ^ (1 - ρ₂) := hκp.isClassK.pos (abs_pos.mpr hx.ne)
    have hy_neg : signedClassKOnePow κ ρ₂ x < 0 := by
      rw [signedClassKOnePow_def, scalarSgn_of_neg hx]; linarith
    have hy_abs : |signedClassKOnePow κ ρ₂ x| = κ |x| ^ (1 - ρ₂) := by
      rw [signedClassKOnePow_def, abs_mul, abs_of_pos hpos, scalarSgn_of_neg hx,
        abs_neg, abs_one, mul_one]
    rw [signumResolvent_def, hy_abs, scalarSgn_of_neg hy_neg, exactDiscreteStep_def,
      scalarSgn_of_neg hx]
  · simp
  · have hpos : 0 < κ |x| ^ (1 - ρ₂) := hκp.isClassK.pos (abs_pos.mpr hx.ne')
    have hy_pos : 0 < signedClassKOnePow κ ρ₂ x := by
      rw [signedClassKOnePow_def, scalarSgn_of_pos hx, mul_one]; exact hpos
    have hy_abs : |signedClassKOnePow κ ρ₂ x| = κ |x| ^ (1 - ρ₂) := by
      rw [signedClassKOnePow_def, abs_mul, abs_of_pos hpos, scalarSgn_of_pos hx, abs_one, mul_one]
    rw [signumResolvent_def, hy_abs, scalarSgn_of_pos hy_pos, exactDiscreteStep_def,
      scalarSgn_of_pos hx]

/-- Equivalence between the explicit update `x' = exactDiscreteStep κ ρ₁ ρ₂ h x`
(Eq. (7)) and the implicit set-valued relation
`y_{ρ₂}(x) ∈ Θ_{ρ₂, h/ρ₁}(x')` (Eq. (5)). -/
theorem exactDiscreteStep_iff_mem_shiftedSignumSet {κ : ℝ → ℝ} {ρ₁ ρ₂ h : ℝ}
    (hκ : IsClassKOne κ) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 < h) (x x' : ℝ) :
    x' = exactDiscreteStep κ ρ₁ ρ₂ h x ↔
      signedClassKOnePow κ ρ₂ x ∈ shiftedSignumSet κ ρ₂ (h / ρ₁) x' := by
  have hα : 0 < h / ρ₁ := div_pos hh hρ₁
  have hy_mem : signedClassKOnePow κ ρ₂ x ∈ Set.Ioo (-(h / ρ₁) - 1) (h / ρ₁ + 1) := by
    have h1 := signedClassKOnePow_mem_Ioo hκ hρ₂ x
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [exactDiscreteStep_eq_signumResolvent hκ ρ₁ hρ₂ h x,
    mem_shiftedSignumSet_iff_eq_signumResolvent hκ hρ₂ hα hy_mem]

/-- Global monotonicity of `exactDiscreteStep κ ρ₁ ρ₂ h` on `ℝ` for `IsClassKOne κ`, `0 < ρ₁`,
`ρ₂ < 1`, and `0 ≤ h`. -/
theorem monotone_exactDiscreteStep {κ : ℝ → ℝ} {ρ₁ ρ₂ h : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 ≤ h) :
    Monotone (exactDiscreteStep κ ρ₁ ρ₂ h) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  have hnonneg_mono : MonotoneOn (exactDiscreteStep κ ρ₁ ρ₂ h) (Set.Ici 0) := by
    intro a ha b hb hab
    rw [exactDiscreteStep_of_nonneg hκ hρ₁ hρ₂ hh ha, exactDiscreteStep_of_nonneg hκ hρ₁ hρ₂ hh hb,
      ← hκ.classKOneInv_rpow hp (le_max_right _ _), ← hκ.classKOneInv_rpow hp (le_max_right _ _)]
    have ha_lt : max (κ a ^ (1 - ρ₂) - h / ρ₁) 0 < 1 :=
      max_lt (by linarith [div_nonneg hh hρ₁.le, hκp.apply_lt_one ha]) zero_lt_one
    have hb_lt : max (κ b ^ (1 - ρ₂) - h / ρ₁) 0 < 1 :=
      max_lt (by linarith [div_nonneg hh hρ₁.le, hκp.apply_lt_one hb]) zero_lt_one
    exact hκp.strictMonoOn_classKOneInv.monotoneOn ⟨le_max_right _ _, ha_lt⟩
      ⟨le_max_right _ _, hb_lt⟩
      (max_le_max_right 0 (sub_le_sub_right (hκp.monotoneOn ha hb hab) _))
  have hstep_nonneg : ∀ u ≥ 0, 0 ≤ exactDiscreteStep κ ρ₁ ρ₂ h u := fun u hu ↦ by
    rw [exactDiscreteStep_of_nonneg hκ hρ₁ hρ₂ hh hu]
    exact classKOneInv_nonneg κ _
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hnonneg_mono ha (ha.trans hab) hab
  · rcases le_or_gt b 0 with hb | hb
    · have h1 := hnonneg_mono (neg_nonneg.mpr hb) (neg_nonneg.mpr ha.le) (neg_le_neg hab)
      have ha_eq : exactDiscreteStep κ ρ₁ ρ₂ h (-a) = -exactDiscreteStep κ ρ₁ ρ₂ h a :=
        exactDiscreteStep_neg κ ρ₁ ρ₂ h a
      have hb_eq : exactDiscreteStep κ ρ₁ ρ₂ h (-b) = -exactDiscreteStep κ ρ₁ ρ₂ h b :=
        exactDiscreteStep_neg κ ρ₁ ρ₂ h b
      linarith
    · have h1 := hstep_nonneg (-a) (neg_nonneg.mpr ha.le)
      have h2 := hstep_nonneg b hb.le
      rw [exactDiscreteStep_neg] at h1
      linarith

/-- Discrete-time sequence generated by iterating `exactDiscreteStep κ ρ₁ ρ₂ h` from `x₀`. -/
noncomputable def exactDiscreteSeq (κ : ℝ → ℝ) (ρ₁ ρ₂ h x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => exactDiscreteStep κ ρ₁ ρ₂ h (exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k)

@[simp]
theorem exactDiscreteSeq_zero_step (κ : ℝ → ℝ) (ρ₁ ρ₂ h x₀ : ℝ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ 0 = x₀ := rfl

@[simp]
theorem exactDiscreteSeq_succ_step (κ : ℝ → ℝ) (ρ₁ ρ₂ h x₀ : ℝ) (k : ℕ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ (k + 1) =
      exactDiscreteStep κ ρ₁ ρ₂ h (exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k) := rfl

@[simp, grind =]
theorem exactDiscreteSeq_zero_init (κ : ℝ → ℝ) (ρ₁ ρ₂ h : ℝ) (k : ℕ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp, grind =]
theorem exactDiscreteSeq_neg_init (κ : ℝ → ℝ) (ρ₁ ρ₂ h x₀ : ℝ) (k : ℕ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h (-x₀) k = -exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

end ExactStep

/-! ## 2. Exact Sample-Point Equivalence and Ceiling Settling Bound (Theorem 6 & Corollary 7) -/

section SampleEquivalence

/-- Evaluating `ptsysClosedSol` at time `h` equals `exactDiscreteStep κ ρ₁ ρ₂ h x₀`. -/
theorem ptsysClosedSol_eq_exactDiscreteStep (κ : ℝ → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : ρ₂ < 1) (x₀ h : ℝ) :
    ptsysClosedSol κ ρ₁ ρ₂ x₀ h = exactDiscreteStep κ ρ₁ ρ₂ h x₀ :=
  ptsysClosedSol_eq_max κ hρ₁ hρ₂ x₀ h

/-- Semigroup flow property `ptsysClosedSol κ ρ₁ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t₁) t₂ =
ptsysClosedSol κ ρ₁ ρ₂ x₀ (t₁ + t₂)` for `t₁, t₂ ≥ 0`. -/
theorem ptsysClosedSol_add {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ) (hρ₁ : 0 < ρ₁)
    (hρ₂ : ρ₂ < 1) (x₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ptsysClosedSol κ ρ₁ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t₁) t₂ =
      ptsysClosedSol κ ρ₁ ρ₂ x₀ (t₁ + t₂) := by
  rcases le_or_gt t₁ (ptsysSettlingFormula κ ρ₁ ρ₂ x₀) with hle | hgt
  · have hpow := apply_abs_ptsysClosedSol_rpow hκ hρ₁ hρ₂ ht₁ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ le_rfl, ptsysClosedSol_zero_init,
        ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ (by linarith)]
    · have hsgn := scalarSgn_ptsysClosedSol_of_lt hκ hρ₁ hρ₂ ht₁ hlt
      conv_lhs => rw [ptsysClosedSol_eq_max κ hρ₁ hρ₂]
      rw [hpow, hsgn, ptsysClosedSol_eq_max κ hρ₁ hρ₂ x₀ (t₁ + t₂)]
      have hlin : κ |x₀| ^ (1 - ρ₂) - t₁ / ρ₁ - t₂ / ρ₁ =
          κ |x₀| ^ (1 - ρ₂) - (t₁ + t₂) / ρ₁ := by ring
      rw [hlin]
  · rw [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ hgt.le, ptsysClosedSol_zero_init,
      ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ (by linarith)]

/-- **Theorem 6.** For every `k : ℕ` and every `x₀ : ℝ`, the discrete
iterate `exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k` agrees with the continuous-time closed-form solution
`ptsysClosedSol κ ρ₁ ρ₂ x₀ (k * h)` at sample time `t = k * h`. -/
theorem exactDiscreteSeq_eq_ptsysClosedSol {κ : ℝ → ℝ} {ρ₁ ρ₂ h : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 ≤ h) (x₀ : ℝ) (k : ℕ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k = ptsysClosedSol κ ρ₁ ρ₂ x₀ (k * h) := by
  induction k with
  | zero =>
    simp [ptsysClosedSol_zero_time hκ hρ₁ hρ₂ x₀]
  | succ k ih =>
    rw [exactDiscreteSeq_succ_step, ih, ← ptsysClosedSol_eq_exactDiscreteStep κ hρ₁ hρ₂,
      ptsysClosedSol_add hκ hρ₁ hρ₂ x₀ (mul_nonneg (Nat.cast_nonneg k) hh) hh]
    push_cast
    ring_nf

/-- Equivalence of `exactDiscreteSeq` at step `k` with any global forward Filippov solution `γ` of
`ptsysSetField κ κ' ρ₁ ρ₂` starting from `x₀` evaluated at `t = k * h`. -/
theorem exactDiscreteSeq_eq_filippovSol {κ κ' : ℝ → ℝ} {ρ₁ ρ₂ h x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 ≤ h)
    (hγ : IsAutFilippovSol (ptsysSetField κ κ' ρ₁ ρ₂) x₀ γ) (k : ℕ) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k = γ (k * h) := by
  rw [exactDiscreteSeq_eq_ptsysClosedSol hκ hρ₁ hρ₂ hh x₀ k,
    eq_ptsysClosedSol_of_isAutFilippovSol hκ hκ'_cont hderiv hκ'_pos hρ₁ hρ₂ hγ
      (mul_nonneg (Nat.cast_nonneg k) hh)]

/-- Vanishing of `exactDiscreteSeq` once `k * h ≥ ptsysSettlingFormula κ ρ₁ ρ₂ x₀`. -/
theorem exactDiscreteSeq_eq_settling_le {κ : ℝ → ℝ} {ρ₁ ρ₂ h x₀ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 ≤ h) {k : ℕ}
    (hk : ptsysSettlingFormula κ ρ₁ ρ₂ x₀ ≤ k * h) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k = 0 := by
  rw [exactDiscreteSeq_eq_ptsysClosedSol hκ hρ₁ hρ₂ hh x₀ k,
    ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ hk]

/-- **Corollary 7.** For every initial state `x₀ : ℝ` and every step `k ≥ ⌈ρ₁ / h⌉`, the exact
discretization satisfies `exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k = 0`. -/
theorem exactDiscreteSeq_eq_zero_of_ceil_le {κ : ℝ → ℝ} {ρ₁ ρ₂ h : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 < h) (x₀ : ℝ) {k : ℕ}
    (hk : Nat.ceil (ρ₁ / h) ≤ k) :
    exactDiscreteSeq κ ρ₁ ρ₂ h x₀ k = 0 := by
  have hk_real : ρ₁ / h ≤ (k : ℝ) := Nat.ceil_le.mp hk
  have hkh : ρ₁ ≤ (k : ℝ) * h := (div_le_iff₀ hh).mp hk_real
  exact exactDiscreteSeq_eq_settling_le hκ hρ₁ hρ₂ hh.le
    ((ptsysSettlingFormula_lt hκ hρ₁ hρ₂ x₀).le.trans hkh)

end SampleEquivalence

/-! ## 3. Parallel with Implicit Euler Discretization and Numerical Chattering -/

section ImplicitEulerParallel

/-- Set-valued transformed vector field `w ↦ -(1 / ρ₁) * sgn(w)` of Eq. (8). -/
noncomputable def transformedSetField (ρ₁ w : ℝ) : Set ℝ :=
  (fun η ↦ -(1 / ρ₁) * η) '' setValuedSgn w

/-- Definitional unfolding of `transformedSetField`. -/
theorem transformedSetField_def (ρ₁ w : ℝ) :
    transformedSetField ρ₁ w = (fun η ↦ -(1 / ρ₁) * η) '' setValuedSgn w := rfl

/-- Oddness symmetry for `transformedSetField`. -/
private lemma neg_mem_transformedSetField_neg_iff {ρ₁ w v : ℝ} :
    -v ∈ transformedSetField ρ₁ (-w) ↔ v ∈ transformedSetField ρ₁ w := by
  have himp : ∀ a u : ℝ, u ∈ transformedSetField ρ₁ a →
      -u ∈ transformedSetField ρ₁ (-a) := by
    rintro a _ ⟨η, hη, rfl⟩
    exact ⟨-η, neg_mem_setValuedSgn_neg hη, by ring⟩
  exact ⟨fun h ↦ by simpa using himp (-w) (-v) h, himp w v⟩

/-- Closed-form transformed trajectory `w(t) = y_{ρ₂}(ptsysClosedSol κ ρ₁ ρ₂ x₀ t)` reduces to
the piecewise-affine signum flow `max (|w₀| - t / ρ₁) 0 * scalarSgn w₀` with `w₀ = y_{ρ₂}(x₀)`. -/
theorem signedClassKOnePow_ptsysClosedSol_eq {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hκ : IsClassKOne κ)
    (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    signedClassKOnePow κ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t) =
      max (|signedClassKOnePow κ ρ₂ x₀| - t / ρ₁) 0 *
        scalarSgn (signedClassKOnePow κ ρ₂ x₀) := by
  have hp : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  have hκp : IsClassKOne (fun r ↦ κ r ^ (1 - ρ₂)) := hκ.rpow hp
  have hw_abs : |signedClassKOnePow κ ρ₂ x₀| = κ |x₀| ^ (1 - ρ₂) := by
    rcases eq_or_ne x₀ 0 with rfl | hx₀
    · simp [hκp.map_zero]
    · have hsgn : |scalarSgn x₀| = 1 := by rcases lt_or_gt_of_ne hx₀ with h | h <;> simp [h]
      rw [signedClassKOnePow_def, abs_mul, abs_of_nonneg (hκp.apply_nonneg (abs_nonneg x₀)),
        hsgn, mul_one]
  rw [hw_abs, scalarSgn_signedClassKOnePow hκ ρ₂ x₀]
  rcases le_or_gt t (ptsysSettlingFormula κ ρ₁ ρ₂ x₀) with hle | hgt
  · have hu : 0 ≤ κ |x₀| ^ (1 - ρ₂) - t / ρ₁ := by
      rw [ptsysSettlingFormula_def] at hle
      exact sub_nonneg.mpr ((div_le_iff₀ hρ₁).mpr (by linarith))
    rw [max_eq_left hu, signedClassKOnePow_def, apply_abs_ptsysClosedSol_rpow hκ hρ₁ hρ₂ ht hle]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ le_rfl, scalarSgn_zero, mul_zero,
        ptsysSettlingFormula_def, mul_div_cancel_left₀ _ hρ₁.ne', sub_self, zero_mul]
    · rw [scalarSgn_ptsysClosedSol_of_lt hκ hρ₁ hρ₂ ht hlt]
  · have hu : κ |x₀| ^ (1 - ρ₂) - t / ρ₁ ≤ 0 := by
      rw [ptsysSettlingFormula_def] at hgt
      exact sub_nonpos.mpr ((le_div_iff₀ hρ₁).mpr (by linarith))
    rw [ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ hgt.le, signedClassKOnePow_zero,
      max_eq_right hu, zero_mul]

/-- Positive-initial-state helper for `isAutFilippovSol_signedClassKOnePow_ptsysClosedSol`. -/
private lemma isAutFilippovSol_signedClassKOnePow_ptsysClosedSol_of_pos {κ : ℝ → ℝ} {ρ₁ ρ₂ x₀ : ℝ}
    (hκ : IsClassKOne κ) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hx₀ : 0 < x₀) :
    IsAutFilippovSol (transformedSetField ρ₁) (signedClassKOnePow κ ρ₂ x₀)
      (fun t ↦ signedClassKOnePow κ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t)) := by
  set w : ℝ → ℝ := fun t ↦ signedClassKOnePow κ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t)
  set T₀ : ℝ := ptsysSettlingFormula κ ρ₁ ρ₂ x₀
  have hT₀_pos : 0 < T₀ := (ptsysSettlingFormula_pos_iff hκ hρ₁ hρ₂).mpr hx₀.ne'
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (continuous_signedClassKOnePow hκ hρ₂).comp_continuousOn
      (continuousOn_ptsysClosedSol hκ hρ₁ hρ₂ x₀)
  have hw_init : w 0 = signedClassKOnePow κ ρ₂ x₀ := by
    simp [w, ptsysClosedSol_zero_time hκ hρ₁ hρ₂ x₀]
  have hsol_T₀ : IsNonautDiffInclusionSolOn (fun _ z ↦ transformedSetField ρ₁ z) 0 T₀ w := by
    rw [isNonautDiffInclusionSolOn_iff]
    refine ⟨fun _ ↦ -(1 / ρ₁), intervalIntegrable_const, fun t ht ↦ ?_, ?_⟩
    · have hw_eq : w t = signedClassKOnePow κ ρ₂ x₀ - t / ρ₁ := by
        dsimp only [w]
        rw [signedClassKOnePow_ptsysClosedSol_eq hκ hρ₁ hρ₂ x₀ ht.1,
          scalarSgn_signedClassKOnePow hκ ρ₂ x₀, scalarSgn_of_pos hx₀, mul_one,
          abs_of_pos (by
            rw [signedClassKOnePow_def, scalarSgn_of_pos hx₀, mul_one]
            exact Real.rpow_pos_of_pos (hκ.isClassK.pos (abs_pos.mpr hx₀.ne')) _)]
        have hu : 0 ≤ signedClassKOnePow κ ρ₂ x₀ - t / ρ₁ := by
          have ht_le : t ≤ ptsysSettlingFormula κ ρ₁ ρ₂ x₀ := ht.2
          rw [ptsysSettlingFormula_def] at ht_le
          rw [signedClassKOnePow_def, scalarSgn_of_pos hx₀, mul_one]
          exact sub_nonneg.mpr ((div_le_iff₀ hρ₁).mpr (by linarith))
        exact max_eq_left hu
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hw_eq, hw_init]
      ring
    · have hnull : ({0, T₀} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Icc 0 T₀)) :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (Set.Countable.measure_zero (Set.to_countable _) volume))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with s hsIcc hsne
      have hs_oo : s ∈ Set.Ioo 0 T₀ :=
        ⟨hsIcc.1.lt_of_ne' fun h0 ↦ hsne (by simp [h0]),
          hsIcc.2.lt_of_ne fun hT ↦ hsne (by simp [hT])⟩
      have hw_pos : 0 < w s := by
        have hsgn : scalarSgn (w s) = 1 := by
          dsimp only [w]
          rw [scalarSgn_signedClassKOnePow hκ ρ₂,
            scalarSgn_ptsysClosedSol_of_lt hκ hρ₁ hρ₂ hs_oo.1.le hs_oo.2, scalarSgn_of_pos hx₀]
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hneg
        · simp [h0] at hsgn
        · rw [scalarSgn_of_neg hneg] at hsgn; norm_num at hsgn
      refine ⟨1, ?_, by ring⟩
      rw [setValuedSgn_of_pos hw_pos, mem_singleton_iff]
  rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨hw_init, hw_cont, fun T hT ↦ ?_⟩
  rcases le_or_gt T T₀ with hle | hgt
  · exact hsol_T₀.mono le_rfl hT.le hle
  · have hzero_mem : (0 : ℝ) ∈ transformedSetField ρ₁ 0 := ⟨0, by simp, by ring⟩
    have hsol_zero : IsNonautDiffInclusionSolOn
        (fun _ z ↦ transformedSetField ρ₁ z) T₀ T (fun _ ↦ 0) :=
      isNonautDiffInclusionSolOn_iff.mpr ⟨fun _ ↦ 0, intervalIntegrable_const,
        fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ hzero_mem⟩
    have hw_T₀ : w T₀ = 0 := by
      simp [w, ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ (le_rfl : T₀ ≤ T₀)]
    have hcat := hsol_T₀.concat hT₀_pos.le hgt.le hsol_zero hw_T₀.symm
    have hfun_eq : (fun t ↦ if t ≤ T₀ then w t else 0) = w := by
      ext t; split_ifs with ht
      · rfl
      · push Not at ht
        simp [w, ptsysClosedSol_eq_zero_of_ge κ hρ₁ hρ₂ ht.le]
    rwa [hfun_eq] at hcat

/-- The transformed trajectory `t ↦ y_{ρ₂}(ptsysClosedSol κ ρ₁ ρ₂ x₀ t)` is a global forward
Filippov solution of the signum differential inclusion `w' ∈ -(1 / ρ₁) * sgn(w)` starting from
`y_{ρ₂}(x₀)` (Eq. (8)). -/
theorem isAutFilippovSol_signedClassKOnePow_ptsysClosedSol {κ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hκ : IsClassKOne κ) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (x₀ : ℝ) :
    IsAutFilippovSol (transformedSetField ρ₁) (signedClassKOnePow κ ρ₂ x₀)
      (fun t ↦ signedClassKOnePow κ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ x₀ t)) := by
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · have hpos := isAutFilippovSol_signedClassKOnePow_ptsysClosedSol_of_pos hκ hρ₁ hρ₂
      (neg_pos.mpr hx₀)
    rw [isAutFilippovSol_iff, isNonautDiffInclusionSolFrom_iff] at hpos ⊢
    refine ⟨by rw [ptsysClosedSol_zero_time hκ hρ₁ hρ₂ x₀], ?_,
      fun T hT ↦ isNonautDiffInclusionSolOn_iff.mpr ?_⟩
    · convert hpos.2.1.neg using 1
      ext t; dsimp; rw [ptsysClosedSol_neg_init, signedClassKOnePow_neg, neg_neg]
    · obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hpos.2.2 T hT)
      refine ⟨fun s ↦ -v s, hv.neg, fun t ht ↦ ?_, ?_⟩
      · have hr := hrep t ht
        simp only [ptsysClosedSol_neg_init, signedClassKOnePow_neg] at hr ⊢
        rw [intervalIntegral.integral_neg]; linarith
      · filter_upwards [hae] with s hs
        rw [ptsysClosedSol_neg_init, signedClassKOnePow_neg] at hs
        have hs' := neg_mem_transformedSetField_neg_iff.mpr hs
        rwa [neg_neg] at hs'
  · have hzero : (0 : ℝ) ∈ transformedSetField ρ₁ 0 := ⟨0, by simp, by ring⟩
    have hconst : (fun t : ℝ ↦ signedClassKOnePow κ ρ₂ (ptsysClosedSol κ ρ₁ ρ₂ 0 t)) =
        fun _ ↦ 0 := by
      ext t; simp
    rw [hconst, signedClassKOnePow_zero]
    exact isAutFilippovSol_zero_const_of_zero_mem hzero
  · exact isAutFilippovSol_signedClassKOnePow_ptsysClosedSol_of_pos hκ hρ₁ hρ₂ hx₀

/-- Implicit (backward) Euler relation `w' ∈ w - (h / ρ₁) * sgn(w')` for Eq. (8). -/
def isImplicitEulerTransformedStep (ρ₁ h w w' : ℝ) : Prop :=
  ∃ η ∈ setValuedSgn w', w' = w - (h / ρ₁) * η

/-- Definitional unfolding of `isImplicitEulerTransformedStep`. -/
theorem isImplicitEulerTransformedStep_def (ρ₁ h w w' : ℝ) :
    isImplicitEulerTransformedStep ρ₁ h w w' =
      (∃ η ∈ setValuedSgn w', w' = w - (h / ρ₁) * η) := rfl

@[simp, grind =]
theorem isImplicitEulerTransformedStep_iff {ρ₁ h w w' : ℝ} :
    isImplicitEulerTransformedStep ρ₁ h w w' ↔
      ∃ η ∈ setValuedSgn w', w' = w - (h / ρ₁) * η := Iff.rfl

/-- Soft-thresholding resolvent `max (|w| - α) 0 * scalarSgn w` of the scalar signum operator. -/
noncomputable def softThreshold (α w : ℝ) : ℝ :=
  max (|w| - α) 0 * scalarSgn w

/-- Definitional unfolding of `softThreshold`. -/
theorem softThreshold_def (α w : ℝ) :
    softThreshold α w = max (|w| - α) 0 * scalarSgn w := rfl

/-- Exact equivalence between the implicit Euler step `w' ∈ w - (h / ρ₁) * sgn(w')` and
soft-thresholding `w' = softThreshold (h / ρ₁) w` when `0 < ρ₁` and `0 < h`. -/
theorem isImplicitEulerTransformedStep_iff_eq_softThreshold {ρ₁ h : ℝ} (hρ₁ : 0 < ρ₁) (hh : 0 < h)
    (w w' : ℝ) :
    isImplicitEulerTransformedStep ρ₁ h w w' ↔ w' = softThreshold (h / ρ₁) w := by
  have hα : 0 < h / ρ₁ := div_pos hh hρ₁
  constructor
  · rintro ⟨η, hη, rfl⟩
    rcases lt_trichotomy (w - (h / ρ₁) * η) 0 with hlt | heq | hgt
    · rw [setValuedSgn_of_neg hlt, mem_singleton_iff] at hη; subst hη
      have hw_neg : w < -(h / ρ₁) := by linarith
      have hw0 : w < 0 := by linarith
      rw [softThreshold_def, abs_of_neg hw0, scalarSgn_of_neg hw0,
        max_eq_left (by linarith : 0 ≤ -w - h / ρ₁)]
      ring
    · rw [heq, setValuedSgn_zero, mem_Icc] at hη
      have hw_eq : w = (h / ρ₁) * η := by linarith
      have habs : |w| ≤ h / ρ₁ := by
        rw [hw_eq, abs_mul, abs_of_pos hα]
        exact mul_le_of_le_one_right hα.le (abs_le.mpr hη)
      rw [heq, softThreshold_def, max_eq_right (sub_nonpos.mpr habs), zero_mul]
    · rw [setValuedSgn_of_pos hgt, mem_singleton_iff] at hη; subst hη
      have hw_pos : h / ρ₁ < w := by linarith
      have hw0 : 0 < w := by linarith
      rw [softThreshold_def, abs_of_pos hw0, scalarSgn_of_pos hw0,
        max_eq_left (by linarith : 0 ≤ w - h / ρ₁)]
      ring
  · rintro rfl
    rcases le_or_gt |w| (h / ρ₁) with hle | hgt
    · rw [softThreshold_def, max_eq_right (sub_nonpos.mpr hle), zero_mul]
      refine ⟨w / (h / ρ₁), ?_, by rw [mul_div_cancel₀ _ hα.ne', sub_self]⟩
      rw [setValuedSgn_zero, mem_Icc, le_div_iff₀ hα, div_le_iff₀ hα]
      exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    · have hw_ne : w ≠ 0 := by rintro rfl; simp at hgt; linarith
      rcases lt_or_gt_of_ne hw_ne with hw0 | hw0
      · have hpos_sub : 0 < |w| - h / ρ₁ := sub_pos.mpr hgt
        have hneg_val : softThreshold (h / ρ₁) w < 0 := by
          rw [softThreshold_def, max_eq_left hpos_sub.le, scalarSgn_of_neg hw0]
          linarith
        refine ⟨-1, by rw [setValuedSgn_of_neg hneg_val, mem_singleton_iff], ?_⟩
        rw [softThreshold_def, max_eq_left hpos_sub.le, scalarSgn_of_neg hw0, abs_of_neg hw0]
        ring
      · have hpos_sub : 0 < |w| - h / ρ₁ := sub_pos.mpr hgt
        have hpos_val : 0 < softThreshold (h / ρ₁) w := by
          rw [softThreshold_def, max_eq_left hpos_sub.le, scalarSgn_of_pos hw0, mul_one]
          exact hpos_sub
        refine ⟨1, by rw [setValuedSgn_of_pos hpos_val, mem_singleton_iff], ?_⟩
        rw [softThreshold_def, max_eq_left hpos_sub.le, scalarSgn_of_pos hw0, abs_of_pos hw0]
        ring

/-- **Section 3.2 Equivalence.** Under the coordinate transformation `w = y_{ρ₂}(x)`, the implicit
Euler step `w' ∈ w - (h / ρ₁) * sgn(w')` holds if and only if `x' = exactDiscreteStep κ ρ₁ ρ₂ h x`.
-/
theorem isImplicitEulerTransformedStep_signedClassKOnePow_iff {κ : ℝ → ℝ} {ρ₁ ρ₂ h : ℝ}
    (hκ : IsClassKOne κ) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1) (hh : 0 < h) (x x' : ℝ) :
    isImplicitEulerTransformedStep ρ₁ h (signedClassKOnePow κ ρ₂ x)
      (signedClassKOnePow κ ρ₂ x') ↔ x' = exactDiscreteStep κ ρ₁ ρ₂ h x := by
  rw [exactDiscreteStep_iff_mem_shiftedSignumSet hκ hρ₁ hρ₂ hh x x',
    isImplicitEulerTransformedStep_iff, shiftedSignumSet_def]
  have hsgn : setValuedSgn (signedClassKOnePow κ ρ₂ x') = setValuedSgn x' := by
    rcases lt_trichotomy x' 0 with hx | rfl | hx
    · have hneg : signedClassKOnePow κ ρ₂ x' < 0 := by
        have h := scalarSgn_signedClassKOnePow hκ ρ₂ x'
        rw [scalarSgn_of_neg hx] at h
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hpos
        · rw [← h0, scalarSgn_zero] at h; norm_num at h
        · rw [scalarSgn_of_pos hpos] at h; norm_num at h
      rw [setValuedSgn_of_neg hneg, setValuedSgn_of_neg hx]
    · rw [signedClassKOnePow_zero, setValuedSgn_zero]
    · have hpos : 0 < signedClassKOnePow κ ρ₂ x' := by
        have h := scalarSgn_signedClassKOnePow hκ ρ₂ x'
        rw [scalarSgn_of_pos hx] at h
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hneg
        · simp [h0] at h
        · rw [scalarSgn_of_neg hneg] at h; norm_num at h
      rw [setValuedSgn_of_pos hpos, setValuedSgn_of_pos hx]
  rw [hsgn]
  have hmul_id : ∀ η ∈ setValuedSgn x',
      (κ |x'| ^ (1 - ρ₂) + h / ρ₁) * η = signedClassKOnePow κ ρ₂ x' + (h / ρ₁) * η := by
    intro η hη
    rcases lt_trichotomy x' 0 with hx | rfl | hx
    · rw [setValuedSgn_of_neg hx, mem_singleton_iff] at hη; subst hη
      rw [signedClassKOnePow_def, scalarSgn_of_neg hx]; ring
    · simp only [abs_zero, hκ.map_zero, Real.zero_rpow (sub_pos.mpr hρ₂).ne', zero_add,
        signedClassKOnePow_zero]
    · rw [setValuedSgn_of_pos hx, mem_singleton_iff] at hη; subst hη
      rw [signedClassKOnePow_def, scalarSgn_of_pos hx]; ring
  exact ⟨fun ⟨η, hη, heq⟩ ↦ ⟨η, hη, by linarith [hmul_id η hη]⟩,
    fun ⟨η, hη, heq⟩ ↦ ⟨η, hη, by linarith [hmul_id η hη]⟩⟩

/-- Explicit (forward) Euler step `w - (h / ρ₁) * scalarSgn w` for Eq. (8). -/
noncomputable def explicitEulerTransformedStep (ρ₁ h w : ℝ) : ℝ :=
  w - (h / ρ₁) * scalarSgn w

/-- Explicit (forward) Euler sequence for Eq. (8) starting from `w₀`. -/
noncomputable def explicitEulerTransformedSeq (ρ₁ h w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | k + 1 => explicitEulerTransformedStep ρ₁ h (explicitEulerTransformedSeq ρ₁ h w₀ k)

/-- **Remark 9 (Numerical chattering of explicit Euler).** Starting from `w₀ = h / (2 * ρ₁)` with
`0 < ρ₁` and `0 < h`, explicit Euler on `w' = -(1 / ρ₁) * sign(w)` alternates sign with constant
amplitude `h / (2 * ρ₁) = O(h)` and never settles to the origin. -/
theorem explicitEulerTransformedSeq_chattering {ρ₁ h : ℝ} (hρ₁ : 0 < ρ₁) (hh : 0 < h) (k : ℕ) :
    explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) k = (-1 : ℝ) ^ k * (h / (2 * ρ₁)) ∧
      |explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) k| = h / (2 * ρ₁) := by
  have hc_pos : 0 < h / (2 * ρ₁) := by positivity
  have heven : ∀ m : ℕ, explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) (2 * m) =
      h / (2 * ρ₁) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hs1 : explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) (2 * m + 1) =
          -(h / (2 * ρ₁)) := by
        rw [explicitEulerTransformedSeq, explicitEulerTransformedStep, ih, scalarSgn_of_pos hc_pos]
        ring
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, explicitEulerTransformedSeq,
        explicitEulerTransformedStep, hs1, scalarSgn_of_neg (neg_lt_zero.mpr hc_pos)]
      ring
  have hseq : ∀ n : ℕ,
      explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) n = (-1 : ℝ) ^ n * (h / (2 * ρ₁)) := by
    intro n
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      rw [← two_mul, heven m, pow_mul]; norm_num
    · subst hm
      have hsucc : explicitEulerTransformedSeq ρ₁ h (h / (2 * ρ₁)) (2 * m + 1) =
          -(h / (2 * ρ₁)) := by
        rw [explicitEulerTransformedSeq, explicitEulerTransformedStep, heven m,
          scalarSgn_of_pos hc_pos]
        ring
      rw [hsucc, pow_add, pow_mul]; norm_num
  refine ⟨hseq k, ?_⟩
  rw [hseq k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc_pos]

end ImplicitEulerParallel

/-! ## 4. Arctangent Discretization Benchmark (Example 8) -/

section ExampleTwo

/-- Explicit (forward) Euler step `x + h * ptsysVectorField κ κ' ρ₁ ρ₂ x` for Eq. (1). -/
noncomputable def explicitEulerPtsysStep (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ h x : ℝ) : ℝ :=
  x + h * ptsysVectorField κ κ' ρ₁ ρ₂ x

/-- Explicit (forward) Euler sequence for Eq. (1) starting from `x₀`. -/
noncomputable def explicitEulerPtsysSeq (κ κ' : ℝ → ℝ) (ρ₁ ρ₂ h x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => explicitEulerPtsysStep κ κ' ρ₁ ρ₂ h (explicitEulerPtsysSeq κ κ' ρ₁ ρ₂ h x₀ k)

/-- **Example 8 (Small step `h = 0.02`).** With `κ(r) = (2 / π) * arctan(r)`, `ρ₁ = 1`,
`ρ₂ = 1 / 2`, `x₀ = 10`, and `h = 1 / 50`, the exact discretization settles at `k ≥ 50`. -/
theorem exampleTwoExactSeq_eq_zero_of_small_step {k : ℕ} (hk : 50 ≤ k) :
    exactDiscreteSeq (arctanClassKOne 1) 1 (1 / 2) (1 / 50) 10 k = 0 := by
  refine exactDiscreteSeq_eq_zero_of_ceil_le (isClassKOne_arctanClassKOne one_pos)
    one_pos (by norm_num) (by norm_num) 10 ?_
  have hceil : Nat.ceil ((1 : ℝ) / (1 / 50)) ≤ 50 := by norm_num
  exact hceil.trans hk

/-- **Example 8 (Large step `h = 0.0651318636497`).** With `κ(r) = (2 / π) * arctan(r)`,
`ρ₁ = 1`, `ρ₂ = 1 / 2`, `x₀ = 10`, and `h = 651318636497 / 10 ^ 13`, the exact discretization
settles at `k ≥ 16`. -/
theorem exampleTwoExactSeq_eq_zero_of_large_step {k : ℕ} (hk : 16 ≤ k) :
    exactDiscreteSeq (arctanClassKOne 1) 1 (1 / 2) (651318636497 / 10 ^ 13) 10 k = 0 := by
  refine exactDiscreteSeq_eq_zero_of_ceil_le (isClassKOne_arctanClassKOne one_pos)
    one_pos (by norm_num) (by norm_num) 10 ?_
  have hceil : Nat.ceil ((1 : ℝ) / (651318636497 / 10 ^ 13)) ≤ 16 := by
    rw [Nat.ceil_le]
    norm_num
  exact hceil.trans hk

/-- **Example 8 (Explicit Euler overshoot at `h = 0.0651318636497`).** Unlike the exact
discretization (which stays strictly positive until settling at `0`), one explicit Euler step from
`x₀ = 10` with `h = 651318636497 / 10 ^ 13` overshoots across the origin to a value `< -3`. -/
theorem exampleTwoExplicitEuler_overshoot :
    explicitEulerPtsysSeq (arctanClassKOne 1) (fun r ↦ 2 / (Real.pi * (1 + r ^ 2)))
      1 (1 / 2) (651318636497 / 10 ^ 13) 10 1 < -3 := by
  simp only [explicitEulerPtsysSeq, explicitEulerPtsysStep, ptsysVectorField_def,
    arctanClassKOne_def]
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  rw [abs_of_pos h10_pos, scalarSgn_of_pos h10_pos]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hatan_ge : Real.pi / 4 ≤ Real.arctan 10 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono (by norm_num)
  have harg_gt : (4 : ℝ) < 2 * Real.pi * Real.arctan 10 := by nlinarith
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi * Real.arctan 10) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hrew : (2 / Real.pi * Real.arctan (1 * 10)) ^ (1 / 2 : ℝ) /
      (2 / (Real.pi * (1 + 10 ^ 2))) =
      (101 / 2 : ℝ) * Real.sqrt (2 * Real.pi * Real.arctan 10) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq_id : 2 / Real.pi * Real.arctan (1 * 10) =
        (Real.sqrt (2 * Real.pi * Real.arctan 10) / Real.pi) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    rw [hsq_id, Real.sqrt_sq (by positivity)]
    field_simp [Real.pi_pos.ne']
    norm_num
  rw [hrew]
  nlinarith

end ExampleTwo

end Papers.arxiv_2001_08318
