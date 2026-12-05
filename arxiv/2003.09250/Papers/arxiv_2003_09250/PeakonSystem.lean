/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.CircleKernel

/-!
# Periodic Traveling One-Peakons, `4 × 4` Two-Peakon ODE, and `(q, h, w, z)` System

Defines the traveling one-peakon wave profiles (`onePeakonWave`, `travelingPeakon`), the `4 × 4`
periodic two-peakon ODE system (Eq. (5)), the kernel factor
$L_a(q) = (1-a)\sinh^2\pi + (3a-1)\sinh^2([q]_p - \pi)$, and the reduced `(q, h, w, z)` IVP
(Eq. (6)), together with the exact algebraic reduction when `q₂ - q₁ ∉ 2πℤ`, for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.onePeakonWave`, `Papers.arxiv_2003_09250.travelingPeakon`:
  normalized and unnormalized periodic one-peakon traveling waves.
* `Papers.arxiv_2003_09250.twoPeakonQ1RHS`, `Papers.arxiv_2003_09250.twoPeakonQ2RHS`,
  `Papers.arxiv_2003_09250.twoPeakonP1RHS`, `Papers.arxiv_2003_09250.twoPeakonP2RHS`,
  `Papers.arxiv_2003_09250.IsTwoPeakonODESol`: `4 × 4` two-peakon ODE system Eq. (5).
* `Papers.arxiv_2003_09250.abKernelFactor`, `Papers.arxiv_2003_09250.abKernelFactorSmooth`:
  periodic kernel factor $L_a(q)$ and smooth polynomial counterpart on `[0, 2π)`.
* `Papers.arxiv_2003_09250.IsQHWZSol`: reduced `(q, h, w, z)` IVP Eq. (6).
* `Papers.arxiv_2003_09250.isQHWZSol_of_isTwoPeakonODESol`: exact reduction from Eq. (5)
  to Eq. (6) away from collisions `q₂ - q₁ ∈ 2πℤ`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Section 1 one-peakon formula (lines 129–135): `onePeakonWave`, `travelingPeakon`.
  * Section 2 Eq. (5) (lines 153–160): `twoPeakonQ1RHS`, `twoPeakonQ2RHS`,
    `twoPeakonP1RHS`, `twoPeakonP2RHS`, `IsTwoPeakonODESol`.
  * Section 2 Eqs. (6)–(8) (lines 164–198):
    `abKernelFactor`, `IsQHWZSol`, `twoPeakon_q_deriv`, `twoPeakon_h_deriv`, `twoPeakon_w_deriv`,
    `twoPeakon_z_deriv`, `twoPeakon_p_diff_sq_deriv`, `isQHWZSol_of_isTwoPeakonODESol`.

## Formalization notes

* The one-peakon normalization `(1 + (1 - a) * sinh² π)^(-1/2)` (line 130) requires
  `1 + (1 - a) * sinh² π > 0` (`a < 1 + sinh⁻² π`); `travelingPeakon` removes this restriction.
* See `## Formalization Notes` in `README.md` for details and counterexamples.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open scoped Real

/-- Periodic one-peakon traveling wave formula from `periodic_case.tex` (line 130):
`± √c (1 + (1 - a) sinh² π)^(-1/2) cosh([x - ct]_p - π)`. -/
def onePeakonWave (a c sgn : ℝ) (t : ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  circlePeakonProfile
    (sgn * Real.sqrt c * (1 + (1 - a) * Real.sinh Real.pi ^ 2) ^ (-(1 / 2 : ℝ))) (c * t) x

theorem onePeakonWave_def (a c sgn : ℝ) (t : ℝ) (x : AddCircle (2 * Real.pi)) :
    onePeakonWave a c sgn t x =
      circlePeakonProfile
        (sgn * Real.sqrt c * (1 + (1 - a) * Real.sinh Real.pi ^ 2) ^ (-(1 / 2 : ℝ)))
        (c * t) x :=
  (rfl)

/-- Unnormalized traveling one-peakon
`u(t, x) = p* cosh([x - (q* + p*² (1 + (1 - a) sinh² π) t)]_p - π)`, valid for all
`a, p*, q* ∈ ℝ` regardless of the sign of `1 + (1 - a) sinh² π`. -/
def travelingPeakon (a p_star q_star : ℝ) (t : ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  circlePeakonProfile p_star (q_star + p_star ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) * t) x

theorem travelingPeakon_def (a p_star q_star : ℝ) (t : ℝ) (x : AddCircle (2 * Real.pi)) :
    travelingPeakon a p_star q_star t x =
      circlePeakonProfile p_star
        (q_star + p_star ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) * t) x :=
  (rfl)

/-- Relation `p*^2 * (1 + (1 - a) * sinh² π) = c` for `onePeakonWave` when
`1 + (1 - a) * sinh² π > 0`. -/
theorem onePeakonWave_speed_eq {a c sgn : ℝ} (hc : 0 ≤ c) (hsgn : sgn ^ 2 = 1)
    (hdenom : 0 < 1 + (1 - a) * Real.sinh Real.pi ^ 2) :
    (sgn * Real.sqrt c * (1 + (1 - a) * Real.sinh Real.pi ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 *
      (1 + (1 - a) * Real.sinh Real.pi ^ 2) = c := by
  set D := 1 + (1 - a) * Real.sinh Real.pi ^ 2
  have hDpos : 0 < D := hdenom
  have hrpow : (D ^ (-(1 / 2 : ℝ))) ^ 2 = D⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    norm_num [Real.rpow_neg_one]
  calc (sgn * Real.sqrt c * D ^ (-(1 / 2 : ℝ))) ^ 2 * D
      = sgn ^ 2 * Real.sqrt c ^ 2 * ((D ^ (-(1 / 2 : ℝ))) ^ 2 * D) := by ring
    _ = 1 * c * (D⁻¹ * D) := by rw [hsgn, Real.sq_sqrt hc, hrpow]
    _ = c := by field_simp [hDpos.ne']

/-- Right-hand side for `q₁'` in Eq. (5). -/
def twoPeakonQ1RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  p₁ ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
    2 * p₁ * p₂ * Real.cosh Real.pi * peakonKernel (q₁ - q₂) +
    p₂ ^ 2 * (1 + (1 - 3 * a) * peakonDerivKernel (q₁ - q₂) ^ 2)

theorem twoPeakonQ1RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ1RHS a q₁ q₂ p₁ p₂ =
      p₁ ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
        2 * p₁ * p₂ * Real.cosh Real.pi * peakonKernel (q₁ - q₂) +
        p₂ ^ 2 * (1 + (1 - 3 * a) * peakonDerivKernel (q₁ - q₂) ^ 2) :=
  (rfl)

/-- Right-hand side for `q₂'` in Eq. (5). -/
def twoPeakonQ2RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  p₂ ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
    2 * p₁ * p₂ * Real.cosh Real.pi * peakonKernel (q₂ - q₁) +
    p₁ ^ 2 * (1 + (1 - 3 * a) * peakonDerivKernel (q₂ - q₁) ^ 2)

theorem twoPeakonQ2RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ2RHS a q₁ q₂ p₁ p₂ =
      p₂ ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
        2 * p₁ * p₂ * Real.cosh Real.pi * peakonKernel (q₂ - q₁) +
        p₁ ^ 2 * (1 + (1 - 3 * a) * peakonDerivKernel (q₂ - q₁) ^ 2) :=
  (rfl)

/-- Right-hand side for `p₁'` in Eq. (5). -/
def twoPeakonP1RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (2 - b) * p₁ * p₂ * peakonDerivKernel (q₁ - q₂) *
    (p₁ * Real.cosh Real.pi + p₂ * peakonKernel (q₁ - q₂))

theorem twoPeakonP1RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * p₁ * p₂ * peakonDerivKernel (q₁ - q₂) *
        (p₁ * Real.cosh Real.pi + p₂ * peakonKernel (q₁ - q₂)) :=
  (rfl)

/-- Right-hand side for `p₂'` in Eq. (5). -/
def twoPeakonP2RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (2 - b) * p₁ * p₂ * peakonDerivKernel (q₂ - q₁) *
    (p₂ * Real.cosh Real.pi + p₁ * peakonKernel (q₂ - q₁))

theorem twoPeakonP2RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * p₁ * p₂ * peakonDerivKernel (q₂ - q₁) *
        (p₂ * Real.cosh Real.pi + p₁ * peakonKernel (q₂ - q₁)) :=
  (rfl)

/-- Classical solution of the `4 × 4` periodic two-peakon ODE system Eq. (5) on `I ⊆ ℝ`. -/
def IsTwoPeakonODESol (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t

theorem isTwoPeakonODESol_def (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ =
      (∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t) :=
  (rfl)

theorem isTwoPeakonODESol_iff {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ} :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ ↔
      ∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t :=
  (Iff.rfl)

theorem IsTwoPeakonODESol.mono {a b : ℝ} {I J : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) (hJI : J ⊆ I) :
    IsTwoPeakonODESol a b J q₁ q₂ p₁ p₂ :=
  fun t ht ↦ h t (hJI ht)

theorem IsTwoPeakonODESol.symm {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) : IsTwoPeakonODESol a b I q₂ q₁ p₂ p₁ := by
  intro t ht
  obtain ⟨hq₁, hq₂, hp₁, hp₂⟩ := h t ht
  exact ⟨hq₂.congr_deriv (by rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def]; ring),
    hq₁.congr_deriv (by rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def]; ring),
    hp₂.congr_deriv (by rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def]; ring),
    hp₁.congr_deriv (by rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def]; ring)⟩

/-- Periodic kernel factor
$L_a(q) = (1 - a)\sinh^2\pi + (3a - 1)\sinh^2([q]_p - \pi)$ governing `q' = q₂' - q₁'`. -/
def abKernelFactor (a q : ℝ) : ℝ :=
  (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * peakonDerivKernel q ^ 2

theorem abKernelFactor_def (a q : ℝ) :
    abKernelFactor a q =
      (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * peakonDerivKernel q ^ 2 :=
  (rfl)

/-- Smooth periodic kernel polynomial
$L_a^{\mathrm{sm}}(q) = (1 - a)\sinh^2\pi + (3a - 1)\sinh^2(q - \pi)$, agreeing with
`abKernelFactor a q` on `[0, 2π)`. -/
def abKernelFactorSmooth (a q : ℝ) : ℝ :=
  (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * Real.sinh (q - Real.pi) ^ 2

theorem abKernelFactorSmooth_def (a q : ℝ) :
    abKernelFactorSmooth a q =
      (1 - a) * Real.sinh Real.pi ^ 2 + (3 * a - 1) * Real.sinh (q - Real.pi) ^ 2 :=
  (rfl)

theorem abKernelFactor_eq_smooth {a q : ℝ} (hq0 : 0 ≤ q) (hq2 : q < 2 * Real.pi) :
    abKernelFactor a q = abKernelFactorSmooth a q := by
  rw [abKernelFactor_def, abKernelFactorSmooth_def, peakonDerivKernel_def,
    periodicWrap_eq_self hq0 hq2]

@[simp]
theorem abKernelFactor_zero (a : ℝ) :
    abKernelFactor a 0 = 2 * a * Real.sinh Real.pi ^ 2 := by
  rw [abKernelFactor_def, peakonDerivKernel_def, periodicWrap_zero, zero_sub, Real.sinh_neg,
    neg_sq]
  ring

@[simp]
theorem abKernelFactor_pi (a : ℝ) :
    abKernelFactor a Real.pi = (1 - a) * Real.sinh Real.pi ^ 2 := by
  simp [abKernelFactor_def]

theorem abKernelFactor_one_third (q : ℝ) :
    abKernelFactor (1 / 3) q = (2 / 3) * Real.sinh Real.pi ^ 2 := by
  rw [abKernelFactor_def]
  ring

theorem abKernelFactorSmooth_one_third (q : ℝ) :
    abKernelFactorSmooth (1 / 3) q = (2 / 3) * Real.sinh Real.pi ^ 2 := by
  rw [abKernelFactorSmooth_def]
  ring

theorem abKernelFactor_neg (a q : ℝ) : abKernelFactor a (-q) = abKernelFactor a q := by
  by_cases h : ∃ k : ℤ, q = 2 * Real.pi * k
  · obtain ⟨k, rfl⟩ := h
    have hneg : -(2 * Real.pi * (k : ℝ)) = 2 * Real.pi * (-k : ℤ) := by push_cast; ring
    rw [abKernelFactor_def, abKernelFactor_def, peakonDerivKernel_def, peakonDerivKernel_def,
      hneg, periodicWrap_two_pi_mul_int, periodicWrap_two_pi_mul_int]
  · push Not at h
    rw [abKernelFactor_def, abKernelFactor_def, peakonDerivKernel_neg h, neg_sq]

/-- Solution of the periodic `(q, h, w, z)` initial value problem Eq. (6) on
`[0, T)`. -/
def IsQHWZSol (a b μ h₀ w₀ z₀ T : ℝ) (q h w z : ℝ → ℝ) : Prop :=
  0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt h
        ((2 - b) * w t * z t * peakonDerivKernel (q t) *
          (Real.cosh Real.pi + peakonKernel (q t))) (Set.Ico 0 T) t ∧
      HasDerivWithinAt w
        ((2 - b) * h t * z t * peakonDerivKernel (q t) *
          (Real.cosh Real.pi - peakonKernel (q t))) (Set.Ico 0 T) t ∧
      HasDerivWithinAt z
        (-(2 - b) * h t * w t * z t * peakonDerivKernel (q t) * peakonKernel (q t))
        (Set.Ico 0 T) t

theorem isQHWZSol_def (a b μ h₀ w₀ z₀ T : ℝ) (q h w z : ℝ → ℝ) :
    IsQHWZSol a b μ h₀ w₀ z₀ T q h w z =
      (0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
          HasDerivWithinAt h
            ((2 - b) * w t * z t * peakonDerivKernel (q t) *
              (Real.cosh Real.pi + peakonKernel (q t))) (Set.Ico 0 T) t ∧
          HasDerivWithinAt w
            ((2 - b) * h t * z t * peakonDerivKernel (q t) *
              (Real.cosh Real.pi - peakonKernel (q t))) (Set.Ico 0 T) t ∧
          HasDerivWithinAt z
            (-(2 - b) * h t * w t * z t * peakonDerivKernel (q t) * peakonKernel (q t))
            (Set.Ico 0 T) t) :=
  (rfl)

theorem isQHWZSol_iff {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ} :
    IsQHWZSol a b μ h₀ w₀ z₀ T q h w z ↔
      0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
          HasDerivWithinAt h
            ((2 - b) * w t * z t * peakonDerivKernel (q t) *
              (Real.cosh Real.pi + peakonKernel (q t))) (Set.Ico 0 T) t ∧
          HasDerivWithinAt w
            ((2 - b) * h t * z t * peakonDerivKernel (q t) *
              (Real.cosh Real.pi - peakonKernel (q t))) (Set.Ico 0 T) t ∧
          HasDerivWithinAt z
            (-(2 - b) * h t * w t * z t * peakonDerivKernel (q t) * peakonKernel (q t))
            (Set.Ico 0 T) t :=
  (Iff.rfl)

private lemma peakonDerivKernel_sq_neg (x : ℝ) :
    peakonDerivKernel (-x) ^ 2 = peakonDerivKernel x ^ 2 := by
  by_cases h : ∃ k : ℤ, x = 2 * Real.pi * k
  · obtain ⟨k, rfl⟩ := h
    have hneg : -(2 * Real.pi * (k : ℝ)) = 2 * Real.pi * (-k : ℤ) := by push_cast; ring
    rw [peakonDerivKernel_def, peakonDerivKernel_def, hneg, periodicWrap_two_pi_mul_int,
      periodicWrap_two_pi_mul_int]
  · push Not at h
    rw [peakonDerivKernel_neg h, neg_sq]

/-- Algebraic identity factoring `q₂' - q₁'` as `(p₂ - p₁)(p₁ + p₂) L_a(q₂ - q₁)`. -/
theorem twoPeakon_q_deriv (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ2RHS a q₁ q₂ p₁ p₂ - twoPeakonQ1RHS a q₁ q₂ p₁ p₂ =
      (p₂ - p₁) * (p₁ + p₂) * abKernelFactor a (q₂ - q₁) := by
  have hk : peakonKernel (q₁ - q₂) = peakonKernel (q₂ - q₁) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg]
  have hd : peakonDerivKernel (q₁ - q₂) ^ 2 = peakonDerivKernel (q₂ - q₁) ^ 2 := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonDerivKernel_sq_neg]
  rw [twoPeakonQ2RHS_def, twoPeakonQ1RHS_def, abKernelFactor_def, hk, hd]
  ring

private lemma peakonDerivKernel_sub_comm {q₁ q₂ : ℝ} (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) :
    peakonDerivKernel (q₁ - q₂) = -peakonDerivKernel (q₂ - q₁) := by
  rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonDerivKernel_neg hne]

/-- When `q₁ ≢ q₂ (mod 2π)`, `p₂' - p₁'` simplifies to
`(2 - b) (p₁ + p₂) (p₁ p₂) peakonDerivKernel (q₂ - q₁) (cosh π + peakonKernel (q₂ - q₁))`. -/
theorem twoPeakon_h_deriv (b : ℝ) {q₁ q₂ : ℝ} (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k)
    (p₁ p₂ : ℝ) :
    twoPeakonP2RHS b q₁ q₂ p₁ p₂ - twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * (p₁ + p₂) * (p₁ * p₂) * peakonDerivKernel (q₂ - q₁) *
        (Real.cosh Real.pi + peakonKernel (q₂ - q₁)) := by
  have hk : peakonKernel (q₁ - q₂) = peakonKernel (q₂ - q₁) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg]
  rw [twoPeakonP2RHS_def, twoPeakonP1RHS_def, hk, peakonDerivKernel_sub_comm hne]
  ring

/-- When `q₁ ≢ q₂ (mod 2π)`, `p₁' + p₂'` simplifies to
`(2 - b) (p₂ - p₁) (p₁ p₂) peakonDerivKernel (q₂ - q₁) (cosh π - peakonKernel (q₂ - q₁))`. -/
theorem twoPeakon_w_deriv (b : ℝ) {q₁ q₂ : ℝ} (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k)
    (p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ + twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * (p₂ - p₁) * (p₁ * p₂) * peakonDerivKernel (q₂ - q₁) *
        (Real.cosh Real.pi - peakonKernel (q₂ - q₁)) := by
  have hk : peakonKernel (q₁ - q₂) = peakonKernel (q₂ - q₁) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg]
  rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, hk, peakonDerivKernel_sub_comm hne]
  ring

/-- When `q₁ ≢ q₂ (mod 2π)`, `p₁' p₂ + p₁ p₂'` equals
`-(2 - b) (p₂ - p₁) (p₁ + p₂) (p₁ p₂) peakonDerivKernel (q₂ - q₁) peakonKernel (q₂ - q₁)`. -/
theorem twoPeakon_z_deriv (b : ℝ) {q₁ q₂ : ℝ} (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k)
    (p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ * p₂ + p₁ * twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      -(2 - b) * (p₂ - p₁) * (p₁ + p₂) * (p₁ * p₂) *
        peakonDerivKernel (q₂ - q₁) * peakonKernel (q₂ - q₁) := by
  have hk : peakonKernel (q₁ - q₂) = peakonKernel (q₂ - q₁) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg]
  rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, hk, peakonDerivKernel_sub_comm hne]
  ring

/-- Identity Eqs. (8) and (14): when `q₂ - q₁ ∉ 2πℤ`,
`2 p₂ p₂' - 2 p₁ p₁' = 2 (b - 2) p₁ p₂ sinh(π - [q₂ - q₁]_p) ((p₁² + p₂²) cosh π + 2 p₁ p₂ E)`. -/
theorem twoPeakon_p_diff_sq_deriv (b : ℝ) {q₁ q₂ : ℝ}
    (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) (p₁ p₂ : ℝ) :
    2 * p₂ * twoPeakonP2RHS b q₁ q₂ p₁ p₂ - 2 * p₁ * twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      2 * (b - 2) * p₁ * p₂ * Real.sinh (Real.pi - periodicWrap (q₂ - q₁)) *
        ((p₁ ^ 2 + p₂ ^ 2) * Real.cosh Real.pi +
          2 * p₁ * p₂ * peakonKernel (q₂ - q₁)) := by
  have hk : peakonKernel (q₁ - q₂) = peakonKernel (q₂ - q₁) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg]
  have hs : Real.sinh (Real.pi - periodicWrap (q₂ - q₁)) = -peakonDerivKernel (q₂ - q₁) := by
    rw [peakonDerivKernel_def, ← Real.sinh_neg]
    congr 1; ring
  rw [twoPeakonP2RHS_def, twoPeakonP1RHS_def, hk, peakonDerivKernel_sub_comm hne, hs]
  ring

/-- Any solution `(q₁, q₂, p₁, p₂)` of `IsTwoPeakonODESol` on `[0, T)` with
`q₂(t) - q₁(t) ∉ 2πℤ` induces a solution `(q₂ - q₁, p₂ - p₁, p₁ + p₂, p₁ p₂)` of `IsQHWZSol` on
`[0, T)`. -/
theorem isQHWZSol_of_isTwoPeakonODESol {a b T : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hT : 0 < T) (hode : IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂)
    (hne : ∀ t ∈ Set.Ico 0 T, ∀ k : ℤ, q₂ t - q₁ t ≠ 2 * Real.pi * k) :
    IsQHWZSol a b (q₂ 0 - q₁ 0) (p₂ 0 - p₁ 0) (p₁ 0 + p₂ 0) (p₁ 0 * p₂ 0) T
      (fun t ↦ q₂ t - q₁ t) (fun t ↦ p₂ t - p₁ t)
      (fun t ↦ p₁ t + p₂ t) (fun t ↦ p₁ t * p₂ t) := by
  refine ⟨hT, rfl, rfl, rfl, rfl, fun t ht ↦ ?_⟩
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := hode t ht
  have hnet := hne t ht
  exact ⟨(hdq₂.sub hdq₁).hasDerivWithinAt.congr_deriv (twoPeakon_q_deriv a _ _ _ _),
    (hdp₂.sub hdp₁).hasDerivWithinAt.congr_deriv (twoPeakon_h_deriv b hnet _ _),
    (hdp₁.add hdp₂).hasDerivWithinAt.congr_deriv (twoPeakon_w_deriv b hnet _ _),
    (hdp₁.mul hdp₂).hasDerivWithinAt.congr_deriv (twoPeakon_z_deriv b hnet _ _)⟩

end Papers.arxiv_2003_09250

end
