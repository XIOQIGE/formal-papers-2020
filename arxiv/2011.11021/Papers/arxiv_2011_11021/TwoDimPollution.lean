module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2011_11021.PlanarTriangles
public import Papers.arxiv_2011_11021.TwoDimTriangleRFB
public import Papers.arxiv_2011_11021.TwoDimTruncation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Plane-Wave Pollution Analysis, Pseudo-Adaptive Bubbles, and 4th-Order 2D Schemes

This module formalizes the plane-wave evaluation of the 2D hexagonal truncation error, the
repaired dimensionless pollution coefficients $C_1$ and $C_2$, the pseudo-adaptive bubble
method ($\mu = 1, 27/4, 6.8, 5.4$), hexagonal $6\theta$ directional symmetry, and the
fourth-order 7-point plane-wave finite difference scheme ($\alpha_2 = c^2 h^2 / 16$) from
Adem Kaya, *Application of adapted-bubbles to the Helmholtz equation with large wave numbers
in 2d* (`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11021.hexAngularPoly6_eq`, `hexTaylorReduced2D_planeWave2DCosSin`,
  `hexStencil2D_planeWave2DCosSin_sub_isBigO`: closed-form evaluation on plane-wave solutions
  and trigonometric truncation identities as $h \to 0$ ($h \neq 0$).
- `Papers.arxiv_2011_11021.pollutionCoeffC1`, `pollutionCoeffC2`, `printedCoeffC2`,
  `planeWave_lastSixTerms_eq_pollutionCoeffs`, `erratum3_c2_denom_counterexample`: repaired
  dimensionless pollution coefficients $C_1$ and $C_2$ together with a genuine counterexample on
  an equilateral domain showing the missing $h^2$ factor in the printed $C_2$ denominator.
- `Papers.arxiv_2011_11021.pseudoAdaptiveAlpha2`, `pseudoAdaptiveAlpha2_galerkin_eq`,
  `pollutionCoeffC1_rfb_bounds`, `pollutionCoeffC1_pseudoAdaptive_27_div_4_tendsto_zero`,
  `pollutionCoeffC1_pseudoAdaptive_68_div_10_bound`,
  `pollutionCoeffC_pseudoAdaptive_54_div_10_bounds`, `pollutionCoeffC2_add_pi_div_three`:
  pseudo-adaptive bubble scaling $\mu$ and quantitative pollution mitigation across $\mu = 1$,
  $27/4$, $6.8$, and $5.4$, plus hexagonal $\pi/3$ periodicity.
- `Papers.arxiv_2011_11021.fourthOrderAlpha2`, `pollutionCoeffC1_fourthOrder`,
  `pollutionCoeffC2_fourthOrder_lt`, `hexStencil2D_fourthOrder_planeWave_bound`,
  `hexStencil2D_fourthOrder_planeWave_isBigO`, `joint_intended_domain_2d_witness`:
  fourth-order 7-point plane-wave finite-difference scheme ($\alpha_2 = c^2 h^2 / 16$) with
  explicit $O(h^4)$ consistency and a joint non-vacuity witness on a genuine 2D equilateral
  triangulation.

## Source correspondence

- Plane-wave truncation expansion and pollution coefficients $C_1$, $C_2$:
  Section 4, Eqs. (25)–(26) (lines 655–675).
- Pseudo-adaptive bubble scaling $\mu$, $\mu = 6.8$, and fourth-order scheme
  $\alpha_2 = 0.0625 c^2 h^2$: Section 4, lines 684–707.
- Universal regime $\mu = 5.4$ ($c h < 0.65$) and $6\theta$ angular invariance: Remark 2 and
  Sections 5 & 6.1 (lines 797–804, 825).

## Formalization notes

- **Denominator of $C_2$ (`arXiv:2011.11021v2`, Section 4, Eq. (26), line 669)**: The numerator
  of the last six terms in Eq. (25) contains
  $-80640 \alpha_2 c^2 h^2 \sin(\dots) = -80640 \alpha_2 c^2 h^2 u(x,y)$. Factoring out
  $c^2 \cdot c^4 h^4 = c^6 h^4$ (with outer factor $c^2$) gives $c^6 h^4 u(x,y)$ and therefore
  requires $80640 \alpha_2 / (c^2 h^2)$ inside $C_2$, whereas the printed formula writes
  $80640 \alpha_2 / c^2$ (omitting $h^2$ in the denominator); see
  `planeWave_lastSixTerms_eq_pollutionCoeffs` and `erratum3_c2_denom_counterexample`.
-/

public section

namespace Papers.arxiv_2011_11021

open Filter
open scoped Topology

/-! ### 1. Plane-Wave Truncation Error & Dimensionless Pollution Coefficients -/

/-- Exact 6th-order angular polynomial identity converting the anisotropic 6th-order hexagonal
stencil weights into isotropic plus $\cos(6\theta)$ directional modulation. -/
theorem hexAngularPoly6_eq (θ : ℝ) :
    4 * (189 * Real.sin θ ^ 6 + 945 * Real.cos θ ^ 2 * Real.sin θ ^ 4 +
        315 * Real.cos θ ^ 4 * Real.sin θ ^ 2 + 231 * Real.cos θ ^ 6) =
      840 + 84 * Real.cos (6 * θ) := by
  have hcos6 : Real.cos (6 * θ) =
      32 * Real.cos θ ^ 6 - 48 * Real.cos θ ^ 4 + 18 * Real.cos θ ^ 2 - 1 := by
    have h2 : Real.cos (6 * θ) = 2 * Real.cos (3 * θ) ^ 2 - 1 := by
      rw [show (6 * θ : ℝ) = 2 * (3 * θ) from by ring, Real.cos_two_mul]
    have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
    rw [h2, h3]; ring
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  rw [hcos6]
  calc 4 * (189 * Real.sin θ ^ 6 + 945 * Real.cos θ ^ 2 * Real.sin θ ^ 4 +
        315 * Real.cos θ ^ 4 * Real.sin θ ^ 2 + 231 * Real.cos θ ^ 6)
      = 4 * (189 * (Real.sin θ ^ 2) ^ 3 + 945 * Real.cos θ ^ 2 * (Real.sin θ ^ 2) ^ 2 +
          315 * Real.cos θ ^ 4 * Real.sin θ ^ 2 + 231 * Real.cos θ ^ 6) := by ring
    _ = 4 * (189 * (1 - Real.cos θ ^ 2) ^ 3 + 945 * Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2) ^ 2 +
          315 * Real.cos θ ^ 4 * (1 - Real.cos θ ^ 2) + 231 * Real.cos θ ^ 6) := by rw [hsin]
    _ = 840 + 84 * (32 * Real.cos θ ^ 6 - 48 * Real.cos θ ^ 4 + 18 * Real.cos θ ^ 2 - 1) := by
        ring

private theorem iteratedDeriv_sin_linear (k a : ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ Real.sin (k * s + a)) t =
      if n % 4 = 0 then k ^ n * Real.sin (k * t + a)
      else if n % 4 = 1 then k ^ n * Real.cos (k * t + a)
      else if n % 4 = 2 then -(k ^ n * Real.sin (k * t + a))
      else -(k ^ n * Real.cos (k * t + a)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun s : ℝ ↦ Real.sin (k * s + a)) = fun s ↦
          if n % 4 = 0 then k ^ n * Real.sin (k * s + a)
          else if n % 4 = 1 then k ^ n * Real.cos (k * s + a)
          else if n % 4 = 2 then -(k ^ n * Real.sin (k * s + a))
          else -(k ^ n * Real.cos (k * s + a)) := funext ih
      have hlin : HasDerivAt (fun s : ℝ ↦ k * s + a) k t := by
        simpa using ((hasDerivAt_id t).const_mul k).add_const a
      rw [hfun]
      rcases show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega with h | h | h | h
      · have h1 : (n + 1) % 4 = 1 := by omega
        simp only [h, h1, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]
        rw [(hlin.sin.const_mul (k ^ n)).deriv, pow_succ]; ring
      · have h1 : (n + 1) % 4 = 2 := by omega
        simp only [h, h1, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0),
          (by decide : (2 : ℕ) ≠ 1)]
        rw [(hlin.cos.const_mul (k ^ n)).deriv, pow_succ]; ring
      · have h1 : (n + 1) % 4 = 3 := by omega
        simp only [h, h1, ↓reduceIte, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
          (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2)]
        rw [show (fun s : ℝ ↦ -(k ^ n * Real.sin (k * s + a))) =
          -(fun s : ℝ ↦ k ^ n * Real.sin (k * s + a)) from rfl,
          (hlin.sin.const_mul (k ^ n)).neg.deriv, pow_succ]; ring
      · have h1 : (n + 1) % 4 = 0 := by omega
        simp only [h, h1, ↓reduceIte, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
          (by decide : (3 : ℕ) ≠ 2)]
        rw [show (fun s : ℝ ↦ -(k ^ n * Real.cos (k * s + a))) =
          -(fun s : ℝ ↦ k ^ n * Real.cos (k * s + a)) from rfl,
          (hlin.cos.const_mul (k ^ n)).neg.deriv, pow_succ]; ring

private theorem neg_one_pow_of_even_odd (b : ℕ) :
    (b % 2 = 0 → (-1 : ℝ) ^ b = 1) ∧ (b % 2 = 1 → (-1 : ℝ) ^ b = -1) := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [show k + k = 2 * k from by ring, pow_mul]; norm_num
  · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
    rw [pow_add, pow_mul]; norm_num

private theorem partialDeriv2D_planeWave2DCosSin_even (c θ : ℝ) (a b : ℕ) (z : ℝ × ℝ) :
    partialDeriv2D (2 * a) (2 * b) (planeWave2DCosSin c θ) z =
      (-1 : ℝ) ^ (a + b) * (c * Real.cos θ) ^ (2 * a) * (c * Real.sin θ) ^ (2 * b) *
        planeWave2DCosSin c θ z := by
  have hfn : planeWave2DCosSin c θ =
      fun w : ℝ × ℝ ↦ Real.sin ((c * Real.cos θ) * w.1 + (c * Real.sin θ) * w.2) := by
    ext w; rw [planeWave2DCosSin_def]
  rw [hfn, partialDeriv2D_def]
  have hinner2 : (fun x ↦ iteratedDeriv (2 * b) (fun y ↦
        Real.sin ((c * Real.cos θ) * x + (c * Real.sin θ) * y)) z.2) =
      fun x ↦ ((-1 : ℝ) ^ b * (c * Real.sin θ) ^ (2 * b)) *
        Real.sin ((c * Real.cos θ) * x + (c * Real.sin θ) * z.2) := by
    ext x
    have hfun : (fun y : ℝ ↦ Real.sin ((c * Real.cos θ) * x + (c * Real.sin θ) * y)) =
        fun y : ℝ ↦ Real.sin ((c * Real.sin θ) * y + (c * Real.cos θ) * x) :=
      funext fun y ↦ by rw [add_comm]
    rw [hfun, iteratedDeriv_sin_linear]
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · simp only [show (2 * b) % 4 = 0 by omega, ↓reduceIte,
        (neg_one_pow_of_even_odd b).1 hb, one_mul, add_comm]
    · simp only [show (2 * b) % 4 = 2 by omega, (by decide : (2 : ℕ) ≠ 0),
        (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, (neg_one_pow_of_even_odd b).2 hb, add_comm]
      ring
  rw [hinner2, iteratedDeriv_const_mul_field, iteratedDeriv_sin_linear, pow_add]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · simp only [show (2 * a) % 4 = 0 by omega, ↓reduceIte, (neg_one_pow_of_even_odd a).1 ha]
    ring
  · simp only [show (2 * a) % 4 = 2 by omega, (by decide : (2 : ℕ) ≠ 0),
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, (neg_one_pow_of_even_odd a).2 ha]
    ring

/-- Closed-form evaluation of `hexTaylorReduced2D` on the exact plane-wave solution
$u(x,y) = \sin(c\cos\theta\,x + c\sin\theta\,y)$. -/
theorem hexTaylorReduced2D_planeWave2DCosSin (c h θ α₂ : ℝ) (z : ℝ × ℝ) :
    hexTaylorReduced2D c h α₂ (planeWave2DCosSin c θ) z =
      -c ^ 2 * planeWave2DCosSin c θ z / (322560 * Real.sqrt 3) *
        (c ^ 4 * h ^ 4 * (2940 - 84 * Real.cos (6 * θ)) +
          c ^ 2 * h ^ 2 * (-30240 - 80640 * α₂) +
          5040 * α₂ * c ^ 4 * h ^ 4 + 483840 * α₂) := by
  have hp02 := partialDeriv2D_planeWave2DCosSin_even c θ 0 1 z
  have hp20 := partialDeriv2D_planeWave2DCosSin_even c θ 1 0 z
  have hp04 := partialDeriv2D_planeWave2DCosSin_even c θ 0 2 z
  have hp22 := partialDeriv2D_planeWave2DCosSin_even c θ 1 1 z
  have hp40 := partialDeriv2D_planeWave2DCosSin_even c θ 2 0 z
  have hp06 := partialDeriv2D_planeWave2DCosSin_even c θ 0 3 z
  have hp24 := partialDeriv2D_planeWave2DCosSin_even c θ 1 2 z
  have hp42 := partialDeriv2D_planeWave2DCosSin_even c θ 2 1 z
  have hp60 := partialDeriv2D_planeWave2DCosSin_even c θ 3 0 z
  norm_num at hp02 hp20 hp04 hp22 hp40 hp06 hp24 hp42 hp60
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h4 : Real.sin θ ^ 4 + 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 4 = 1 := by
    calc Real.sin θ ^ 4 + 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 4
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have hang := hexAngularPoly6_eq θ
  have hu2 : partialDeriv2D 0 2 (planeWave2DCosSin c θ) z +
      partialDeriv2D 2 0 (planeWave2DCosSin c θ) z =
      -c ^ 2 * planeWave2DCosSin c θ z := by
    rw [hp02, hp20, planeWave2DCosSin_def]
    calc -((c * Real.sin θ) ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) +
          -((c * Real.cos θ) ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))
        = -c ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = -c ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) := by rw [hsq, mul_one]
  have hu4 : partialDeriv2D 0 4 (planeWave2DCosSin c θ) z +
      2 * partialDeriv2D 2 2 (planeWave2DCosSin c θ) z +
      partialDeriv2D 4 0 (planeWave2DCosSin c θ) z =
      c ^ 4 * planeWave2DCosSin c θ z := by
    rw [hp04, hp22, hp40, planeWave2DCosSin_def]
    calc (c * Real.sin θ) ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
          2 * ((c * Real.cos θ) ^ 2 * (c * Real.sin θ) ^ 2 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) +
          (c * Real.cos θ) ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)
        = c ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
            (Real.sin θ ^ 4 + 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 4) := by ring
      _ = c ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) := by rw [h4, mul_one]
  have hu6 : 189 * partialDeriv2D 0 6 (planeWave2DCosSin c θ) z +
      945 * partialDeriv2D 2 4 (planeWave2DCosSin c θ) z +
      315 * partialDeriv2D 4 2 (planeWave2DCosSin c θ) z +
      231 * partialDeriv2D 6 0 (planeWave2DCosSin c θ) z =
      -c ^ 6 * planeWave2DCosSin c θ z * (210 + 21 * Real.cos (6 * θ)) := by
    rw [hp06, hp24, hp42, hp60, planeWave2DCosSin_def]
    calc 189 * -((c * Real.sin θ) ^ 6 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) +
          945 * -((c * Real.cos θ) ^ 2 * (c * Real.sin θ) ^ 4 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) +
          315 * -((c * Real.cos θ) ^ 4 * (c * Real.sin θ) ^ 2 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) +
          231 * -((c * Real.cos θ) ^ 6 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))
        = -(c ^ 6 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) / 4 *
            (4 * (189 * Real.sin θ ^ 6 + 945 * Real.cos θ ^ 2 * Real.sin θ ^ 4 +
              315 * Real.cos θ ^ 4 * Real.sin θ ^ 2 + 231 * Real.cos θ ^ 6)) := by ring
      _ = -(c ^ 6 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)) / 4 *
            (840 + 84 * Real.cos (6 * θ)) := by rw [hang]
      _ = -c ^ 6 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
            (210 + 21 * Real.cos (6 * θ)) := by ring
  have h1 : 189 * h ^ 4 * partialDeriv2D 0 6 (planeWave2DCosSin c θ) z +
      945 * h ^ 4 * partialDeriv2D 2 4 (planeWave2DCosSin c θ) z +
      315 * h ^ 4 * partialDeriv2D 4 2 (planeWave2DCosSin c θ) z +
      231 * h ^ 4 * partialDeriv2D 6 0 (planeWave2DCosSin c θ) z =
      h ^ 4 * (-c ^ 6 * planeWave2DCosSin c θ z * (210 + 21 * Real.cos (6 * θ))) := by
    rw [← hu6]; ring
  have h2 : 7560 * h ^ 2 * partialDeriv2D 0 4 (planeWave2DCosSin c θ) z +
      15120 * h ^ 2 * partialDeriv2D 2 2 (planeWave2DCosSin c θ) z +
      7560 * h ^ 2 * partialDeriv2D 4 0 (planeWave2DCosSin c θ) z =
      7560 * h ^ 2 * (c ^ 4 * planeWave2DCosSin c θ z) := by
    rw [← hu4]; ring
  have h3 : 120960 * partialDeriv2D 0 2 (planeWave2DCosSin c θ) z +
      120960 * partialDeriv2D 2 0 (planeWave2DCosSin c θ) z =
      120960 * (-c ^ 2 * planeWave2DCosSin c θ z) := by
    rw [← hu2]; ring
  rw [hexTaylorReduced2D_def]
  have heq : 189 * h ^ 4 * partialDeriv2D 0 6 (planeWave2DCosSin c θ) z +
      945 * h ^ 4 * partialDeriv2D 2 4 (planeWave2DCosSin c θ) z +
      315 * h ^ 4 * partialDeriv2D 4 2 (planeWave2DCosSin c θ) z +
      231 * h ^ 4 * partialDeriv2D 6 0 (planeWave2DCosSin c θ) z +
      7560 * h ^ 2 * partialDeriv2D 0 4 (planeWave2DCosSin c θ) z +
      15120 * h ^ 2 * partialDeriv2D 2 2 (planeWave2DCosSin c θ) z +
      7560 * h ^ 2 * partialDeriv2D 4 0 (planeWave2DCosSin c θ) z =
      h ^ 4 * (-c ^ 6 * planeWave2DCosSin c θ z * (210 + 21 * Real.cos (6 * θ))) +
      7560 * h ^ 2 * (c ^ 4 * planeWave2DCosSin c θ z) := by
    linear_combination h1 + h2
  have heq2 : 7560 * h ^ 2 * partialDeriv2D 0 4 (planeWave2DCosSin c θ) z +
      15120 * h ^ 2 * partialDeriv2D 2 2 (planeWave2DCosSin c θ) z +
      7560 * h ^ 2 * partialDeriv2D 4 0 (planeWave2DCosSin c θ) z +
      120960 * partialDeriv2D 0 2 (planeWave2DCosSin c θ) z +
      120960 * partialDeriv2D 2 0 (planeWave2DCosSin c θ) z =
      7560 * h ^ 2 * (c ^ 4 * planeWave2DCosSin c θ z) +
      120960 * (-c ^ 2 * planeWave2DCosSin c θ z) := by
    linear_combination h2 + h3
  rw [heq, heq2]
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hrt3]
  ring

private theorem trig_lastSix_identity (c h θ α₂ : ℝ) (z : ℝ × ℝ) :
    let φ := c * Real.cos θ * z.1 + c * Real.sin θ * z.2
    5040 * α₂ * c ^ 4 * h ^ 4 * Real.sin φ +
      2940 * c ^ 4 * h ^ 4 * Real.sin φ -
      42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
      42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
      80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
      30240 * c ^ 2 * h ^ 2 * Real.sin φ +
      483840 * α₂ * Real.sin φ =
      Real.sin φ * (5040 * α₂ * c ^ 4 * h ^ 4 + 2940 * c ^ 4 * h ^ 4 -
        84 * c ^ 4 * h ^ 4 * Real.cos (6 * θ) -
        80640 * α₂ * c ^ 2 * h ^ 2 - 30240 * c ^ 2 * h ^ 2 + 483840 * α₂) := by
  intro φ
  have hdiff : Real.sin (φ + 6 * θ) - Real.sin (-φ + 6 * θ) =
      2 * Real.sin φ * Real.cos (6 * θ) := by
    rw [Real.sin_add, show (-φ + 6 * θ) = 6 * θ - φ from by ring, Real.sin_sub]
    ring
  linear_combination -(42 * c ^ 4 * h ^ 4) * hdiff

private theorem trig_h5_group_identity (c h θ : ℝ) (z : ℝ × ℝ) :
    let φ := c * Real.cos θ * z.1 + c * Real.sin θ * z.2
    35 * c ^ 5 * h ^ 5 * Real.cos (φ + θ) + 21 * c ^ 5 * h ^ 5 * Real.cos (φ + 3 * θ) +
      7 * c ^ 5 * h ^ 5 * Real.cos (φ + 5 * θ) + c ^ 5 * h ^ 5 * Real.cos (φ + 7 * θ) +
      35 * c ^ 5 * h ^ 5 * Real.cos (-φ + θ) + 21 * c ^ 5 * h ^ 5 * Real.cos (-φ + 3 * θ) +
      7 * c ^ 5 * h ^ 5 * Real.cos (-φ + 5 * θ) + c ^ 5 * h ^ 5 * Real.cos (-φ + 7 * θ) =
      c ^ 5 * h ^ 5 * Real.cos φ *
        (70 * Real.cos θ + 42 * Real.cos (3 * θ) + 14 * Real.cos (5 * θ) +
          2 * Real.cos (7 * θ)) := by
  intro φ
  have hpair : ∀ ψ : ℝ, Real.cos (φ + ψ) + Real.cos (-φ + ψ) = 2 * Real.cos φ * Real.cos ψ := by
    intro ψ
    rw [Real.cos_add, show (-φ + ψ) = ψ - φ from by ring, Real.cos_sub]
    ring
  linear_combination (35 * c ^ 5 * h ^ 5) * hpair θ +
    (21 * c ^ 5 * h ^ 5) * hpair (3 * θ) +
    (7 * c ^ 5 * h ^ 5) * hpair (5 * θ) +
    (c ^ 5 * h ^ 5) * hpair (7 * θ)

/-- Exact plane-wave truncation error formula (including the explicit $c^7 h^5$ oscillatory term
and clean even-order form without the absorbed $O(h^5)$ term) as $h \to 0$ ($h \neq 0$). -/
theorem hexStencil2D_planeWave2DCosSin_sub_isBigO (c θ α₂ : ℝ) (z : ℝ × ℝ) :
    let φ := c * Real.cos θ * z.1 + c * Real.sin θ * z.2
    ((fun h : ℝ ↦ hexStencil2D c h α₂ (planeWave2DCosSin c θ) z -
        (-(c ^ 2 * (35 * c ^ 5 * h ^ 5 * Real.cos (φ + θ) +
            21 * c ^ 5 * h ^ 5 * Real.cos (φ + 3 * θ) +
            7 * c ^ 5 * h ^ 5 * Real.cos (φ + 5 * θ) +
            c ^ 5 * h ^ 5 * Real.cos (φ + 7 * θ) +
            35 * c ^ 5 * h ^ 5 * Real.cos (-φ + θ) +
            21 * c ^ 5 * h ^ 5 * Real.cos (-φ + 3 * θ) +
            7 * c ^ 5 * h ^ 5 * Real.cos (-φ + 5 * θ) +
            c ^ 5 * h ^ 5 * Real.cos (-φ + 7 * θ) +
            5040 * α₂ * c ^ 4 * h ^ 4 * Real.sin φ +
            2940 * c ^ 4 * h ^ 4 * Real.sin φ -
            42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
            42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
            80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
            30240 * c ^ 2 * h ^ 2 * Real.sin φ +
            483840 * α₂ * Real.sin φ)) / (322560 * Real.sqrt 3))) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ 5)) ∧
    ((fun h : ℝ ↦ hexStencil2D c h α₂ (planeWave2DCosSin c θ) z -
        (-(c ^ 2 * (5040 * α₂ * c ^ 4 * h ^ 4 * Real.sin φ +
            2940 * c ^ 4 * h ^ 4 * Real.sin φ -
            42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
            42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
            80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
            30240 * c ^ 2 * h ^ 2 * Real.sin φ +
            483840 * α₂ * Real.sin φ)) / (322560 * Real.sqrt 3))) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ 5)) := by
  dsimp only
  have hu7 : ContDiff ℝ 7 (planeWave2DCosSin c θ) := (contDiff_planeWave2DCosSin c θ).of_le le_top
  have hred := hexStencil2D_sub_hexTaylorReduced2D_isBigO_of_helmholtz hu7 α₂
    (helmholtzOp2D_planeWave2DCosSin c θ z)
  have hclean : ∀ h : ℝ, hexTaylorReduced2D c h α₂ (planeWave2DCosSin c θ) z =
      -(c ^ 2 * (5040 * α₂ * c ^ 4 * h ^ 4 *
          Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
          2940 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
          42 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 6 * θ) +
          42 * c ^ 4 * h ^ 4 * Real.sin (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) -
          80640 * α₂ * c ^ 2 * h ^ 2 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
          30240 * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
          483840 * α₂ * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))) /
        (322560 * Real.sqrt 3) := fun h ↦ by
    rw [hexTaylorReduced2D_planeWave2DCosSin, trig_lastSix_identity, planeWave2DCosSin_def]
    ring
  have hpart2 : (fun h : ℝ ↦ hexStencil2D c h α₂ (planeWave2DCosSin c θ) z -
      (-(c ^ 2 * (5040 * α₂ * c ^ 4 * h ^ 4 *
          Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
          2940 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
          42 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 6 * θ) +
          42 * c ^ 4 * h ^ 4 * Real.sin (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) -
          80640 * α₂ * c ^ 2 * h ^ 2 *
            Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
          30240 * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
          483840 * α₂ * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))) /
        (322560 * Real.sqrt 3))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
    refine hred.congr_left fun h ↦ ?_
    rw [hclean h]
  have hosc : (fun h : ℝ ↦
      (c ^ 2 * (35 * c ^ 5 * h ^ 5 *
          Real.cos (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + θ) +
          21 * c ^ 5 * h ^ 5 * Real.cos (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 3 * θ) +
          7 * c ^ 5 * h ^ 5 * Real.cos (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 5 * θ) +
          c ^ 5 * h ^ 5 * Real.cos (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 7 * θ) +
          35 * c ^ 5 * h ^ 5 *
            Real.cos (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + θ) +
          21 * c ^ 5 * h ^ 5 *
            Real.cos (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 3 * θ) +
          7 * c ^ 5 * h ^ 5 *
            Real.cos (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 5 * θ) +
          c ^ 5 * h ^ 5 *
            Real.cos (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 7 * θ))) /
        (322560 * Real.sqrt 3)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
    let K : ℝ := c ^ 7 * Real.cos (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
      (70 * Real.cos θ + 42 * Real.cos (3 * θ) + 14 * Real.cos (5 * θ) + 2 * Real.cos (7 * θ)) /
      (322560 * Real.sqrt 3)
    have hK : (fun h : ℝ ↦ K * h ^ 5) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 5) (𝓝[≠] 0)).const_mul_left K
    refine hK.congr_left fun h ↦ ?_
    rw [trig_h5_group_identity]
    dsimp [K]; ring
  refine ⟨(hpart2.add hosc).congr_left fun h ↦ ?_, hpart2⟩
  ring

/-- Repaired first dimensionless plane-wave pollution coefficient
$C_1(c, h, \alpha_2) = \frac{30240 - 483840\,\alpha_2/(c^2 h^2)}{322560\sqrt{3}}$. -/
noncomputable def pollutionCoeffC1 (c h α₂ : ℝ) : ℝ :=
  (30240 - 483840 * α₂ / (c ^ 2 * h ^ 2)) / (322560 * Real.sqrt 3)

theorem pollutionCoeffC1_def (c h α₂ : ℝ) :
    pollutionCoeffC1 c h α₂ =
      (30240 - 483840 * α₂ / (c ^ 2 * h ^ 2)) / (322560 * Real.sqrt 3) := by rfl

/-- Repaired second dimensionless plane-wave pollution coefficient
$C_2(c, h, \theta, \alpha_2) = \frac{-2940 + 80640\,\alpha_2/(c^2 h^2) +
84\cos(6\theta)}{322560\sqrt{3}}$, including the missing $h^2$ factor in the $\alpha_2$
denominator relative to the printed formula. -/
noncomputable def pollutionCoeffC2 (c h θ α₂ : ℝ) : ℝ :=
  (-2940 + 80640 * α₂ / (c ^ 2 * h ^ 2) + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3)

theorem pollutionCoeffC2_def (c h θ α₂ : ℝ) :
    pollutionCoeffC2 c h θ α₂ =
      (-2940 + 80640 * α₂ / (c ^ 2 * h ^ 2) + 84 * Real.cos (6 * θ)) /
        (322560 * Real.sqrt 3) := by rfl

/-- Exact algebraic factorization of the last six terms in the plane-wave truncation error in
terms of the repaired coefficients `pollutionCoeffC1` and `pollutionCoeffC2`: taking the six
terms starting at $2940 c^4 h^4 \sin\varphi$ yields
$u(z)(c^6 h^4 C_2 + c^4 h^2 C_1)$. -/
theorem planeWave_lastSixTerms_eq_pollutionCoeffs {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0)
    (θ α₂ : ℝ) (z : ℝ × ℝ) :
    let φ := c * Real.cos θ * z.1 + c * Real.sin θ * z.2;
    -(c ^ 2 * (2940 * c ^ 4 * h ^ 4 * Real.sin φ -
        42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
        42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
        80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
        30240 * c ^ 2 * h ^ 2 * Real.sin φ +
        483840 * α₂ * Real.sin φ)) / (322560 * Real.sqrt 3) =
      planeWave2DCosSin c θ z *
        (c ^ 6 * h ^ 4 * pollutionCoeffC2 c h θ α₂ +
          c ^ 4 * h ^ 2 * pollutionCoeffC1 c h α₂) := by
  dsimp only
  have hdiff : Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 6 * θ) -
      Real.sin (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) =
      2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) * Real.cos (6 * θ) := by
    rw [Real.sin_add,
      show (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) =
        6 * θ - (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) from by ring,
      Real.sin_sub]
    ring
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [planeWave2DCosSin_def, pollutionCoeffC1_def, pollutionCoeffC2_def]
  have hden : 322560 * Real.sqrt 3 ≠ 0 := mul_ne_zero (by norm_num) hrt3
  have hc2h2 : c ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hh)
  have h1 : c ^ 6 * h ^ 4 * ((-2940 + 80640 * α₂ / (c ^ 2 * h ^ 2) + 84 * Real.cos (6 * θ)) /
      (322560 * Real.sqrt 3)) +
      c ^ 4 * h ^ 2 * ((30240 - 483840 * α₂ / (c ^ 2 * h ^ 2)) / (322560 * Real.sqrt 3)) =
      -(c ^ 2 * (2940 * c ^ 4 * h ^ 4 - 84 * c ^ 4 * h ^ 4 * Real.cos (6 * θ) -
        80640 * α₂ * c ^ 2 * h ^ 2 - 30240 * c ^ 2 * h ^ 2 + 483840 * α₂)) /
        (322560 * Real.sqrt 3) := by
    field_simp [hc2h2, hden]; ring
  rw [h1]
  have hmul : 2940 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
      42 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 6 * θ) +
      42 * c ^ 4 * h ^ 4 * Real.sin (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) =
      Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
        (2940 * c ^ 4 * h ^ 4 - 84 * c ^ 4 * h ^ 4 * Real.cos (6 * θ)) := by
    linear_combination -(42 * c ^ 4 * h ^ 4) * hdiff
  calc -(c ^ 2 *
          (2940 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
            42 * c ^ 4 * h ^ 4 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2 + 6 * θ) +
            42 * c ^ 4 * h ^ 4 * Real.sin (-(c * Real.cos θ * z.1 + c * Real.sin θ * z.2) + 6 * θ) -
            80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
            30240 * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
            483840 * α₂ * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))) /
        (322560 * Real.sqrt 3)
      = -(c ^ 2 *
          (Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
              (2940 * c ^ 4 * h ^ 4 - 84 * c ^ 4 * h ^ 4 * Real.cos (6 * θ)) -
            80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
            30240 * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
            483840 * α₂ * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))) /
          (322560 * Real.sqrt 3) := by
          have := congr_arg (fun t : ℝ ↦ -(c ^ 2 *
              (t - 80640 * α₂ * c ^ 2 * h ^ 2 *
                Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) -
                30240 * c ^ 2 * h ^ 2 * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) +
                483840 * α₂ * Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2))) /
              (322560 * Real.sqrt 3)) hmul
          exact this
    _ = Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) *
          (-(c ^ 2 * (2940 * c ^ 4 * h ^ 4 - 84 * c ^ 4 * h ^ 4 * Real.cos (6 * θ) -
            80640 * α₂ * c ^ 2 * h ^ 2 - 30240 * c ^ 2 * h ^ 2 + 483840 * α₂)) /
            (322560 * Real.sqrt 3)) := by ring

/-- The unaugmented printed formula for $C_2$ omitting $h^2$ in the denominator of
$80640\,\alpha_2/c^2$. -/
noncomputable def printedCoeffC2 (c θ α₂ : ℝ) : ℝ :=
  (-2940 + 80640 * α₂ / c ^ 2 + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3)

theorem printedCoeffC2_def (c θ α₂ : ℝ) :
    printedCoeffC2 c θ α₂ =
      (-2940 + 80640 * α₂ / c ^ 2 + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3) := by rfl

/-! ### 2. Equilateral Domain Geometry & Erratum 3 Counterexample -/

private lemma stdEquilateralTri_zero_one_interior_mem {z : ℝ × ℝ}
    (hz1 : 0 < z.2) (hz2 : z.2 < Real.sqrt 3 * z.1)
    (hz3 : z.2 < Real.sqrt 3 * (1 - z.1)) :
    z ∈ interior (triSet (stdEquilateralTri (0, 0) 1)) := by
  have hV := isEquilateralTri_stdEquilateralTri (0, 0) (zero_lt_one' ℝ)
  rw [mem_interior_triSet_iff_triBarycentric_pos hV.triSignedArea_ne_zero z]
  have harea : triSignedArea (stdEquilateralTri (0, 0) 1) = Real.sqrt 3 / 4 := by
    simp [triSignedArea_def]; ring
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro i
  fin_cases i
  · change 0 < triBarycentric (stdEquilateralTri (0, 0) 1) 0 z
    rw [triBarycentric_zero_def, triBarycentric_one_def, triBarycentric_two_def, harea]
    simp only [stdEquilateralTri_zero, stdEquilateralTri_one, stdEquilateralTri_two,
      sub_zero, zero_add]
    have hnum : 0 < Real.sqrt 3 * (1 - z.1) - z.2 := sub_pos.mpr hz3
    calc (0 : ℝ) < (Real.sqrt 3 * (1 - z.1) - z.2) / Real.sqrt 3 := div_pos hnum hrt3
      _ = 1 - (z.1 * (Real.sqrt 3 / 2 * 1) - z.2 * (1 / 2)) / (2 * (Real.sqrt 3 / 4)) -
          (1 * z.2 - 0 * z.1) / (2 * (Real.sqrt 3 / 4)) := by
          field_simp [hrt3.ne']; ring
  · change 0 < triBarycentric (stdEquilateralTri (0, 0) 1) 1 z
    rw [triBarycentric_one_def, harea]
    simp only [stdEquilateralTri_zero, stdEquilateralTri_two, sub_zero, zero_add]
    have hnum : 0 < Real.sqrt 3 * z.1 - z.2 := sub_pos.mpr hz2
    calc (0 : ℝ) < (Real.sqrt 3 * z.1 - z.2) / Real.sqrt 3 := div_pos hnum hrt3
      _ = (z.1 * (Real.sqrt 3 / 2 * 1) - z.2 * (1 / 2)) / (2 * (Real.sqrt 3 / 4)) := by
          field_simp [hrt3.ne']; ring
  · change 0 < triBarycentric (stdEquilateralTri (0, 0) 1) 2 z
    rw [triBarycentric_two_def, harea]
    simp only [stdEquilateralTri_zero, stdEquilateralTri_one, sub_zero, zero_add, zero_mul]
    calc (0 : ℝ) < 2 * z.2 / Real.sqrt 3 := div_pos (by linarith) hrt3
      _ = 1 * z.2 / (2 * (Real.sqrt 3 / 4)) := by field_simp [hrt3.ne']; ring

private lemma hexTri_sub_stdEquilateralTri_one {h : ℝ} (hh : 0 < h)
    {z₀ : ℝ × ℝ}
    (hlow : h * (Real.sqrt 3 / 2) < z₀.2)
    (hleft : h * Real.sqrt 3 < Real.sqrt 3 * z₀.1 - z₀.2)
    (hright : h * Real.sqrt 3 < Real.sqrt 3 * (1 - z₀.1) - z₀.2)
    (m : Fin 6) :
    triSet (hexTri z₀ h m) ⊆ triSet (stdEquilateralTri (0, 0) 1) := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz₀_mem : z₀ ∈ triSet (stdEquilateralTri (0, 0) 1) := by
    refine interior_subset (stdEquilateralTri_zero_one_interior_mem ?_ ?_ ?_)
    · nlinarith
    · nlinarith
    · nlinarith
  have hnb_mem : ∀ k : Fin 6,
      hexNeighbor z₀ h k ∈ interior (triSet (stdEquilateralTri (0, 0) 1)) := fun k ↦ by
    refine stdEquilateralTri_zero_one_interior_mem ?_ ?_ ?_
    · fin_cases k <;> simp [hexNeighbor_snd] <;> nlinarith
    · fin_cases k <;> simp [hexNeighbor_fst, hexNeighbor_snd] <;> nlinarith [hsq3]
    · fin_cases k <;> simp [hexNeighbor_fst, hexNeighbor_snd] <;> nlinarith [hsq3]
  rw [triSet_def]
  refine convexHull_min ?_ (convex_triSet _ )
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa [hexTri_def] using hz₀_mem
  · simpa [hexTri_def] using interior_subset (hnb_mem m)
  · simpa [hexTri_def] using interior_subset (hnb_mem (m + 1))

private lemma stdEquilateralTri_centroid_val :
    triCentroid (stdEquilateralTri (0, 0) 1) = (1 / 2, Real.sqrt 3 / 6) := by
  ext <;> simp <;> ring

private lemma paperEquilateralDomain_contains_witness :
    (1 / 10, 1 / 2) ∈ interior paperEquilateralDomain := by
  have harea : triSignedArea paperDomainVertices = -1 / 4 := triSignedArea_paperDomainVertices
  have hne : triSignedArea paperDomainVertices ≠ 0 := by rw [harea]; norm_num
  rw [paperEquilateralDomain_def, ← triSet_def,
    mem_interior_triSet_iff_triBarycentric_pos hne]
  have hrt3_gt : 3 / 2 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hrt3_lt : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  intro i
  fin_cases i
  · change 0 < triBarycentric paperDomainVertices 0 (1 / 10, 1 / 2)
    rw [triBarycentric_zero_def, triBarycentric_one_def, triBarycentric_two_def, harea]
    simp only [paperDomainVertices_zero, paperDomainVertices_one, paperDomainVertices_two,
      sub_zero]
    ring_nf; linarith
  · change 0 < triBarycentric paperDomainVertices 1 (1 / 10, 1 / 2)
    rw [triBarycentric_one_def, harea]
    simp only [paperDomainVertices_zero, paperDomainVertices_two, sub_zero]
    ring_nf; linarith
  · change 0 < triBarycentric paperDomainVertices 2 (1 / 10, 1 / 2)
    rw [triBarycentric_two_def, harea]
    simp only [paperDomainVertices_zero, paperDomainVertices_one, sub_zero]
    norm_num

/-- Compiling counterexample for Erratum 3 on a genuine equilateral domain
`Ω = triSet (stdEquilateralTri (0, 0) 1)` at its centroid $z_0 = (1/2, \sqrt{3}/6)$ (and with
an explicit interior point of `paperEquilateralDomain`), with $c = 10$, $h = 1/10$,
$\theta = \pi/3$, and $\alpha_2 = \mathrm{pseudoBubbleAlpha2}\,c\,h$: all standing hypotheses
hold while `printedCoeffC2` strictly fails the tail identity of Eq. (25). -/
theorem erratum3_c2_denom_counterexample :
    let Ω := triSet (stdEquilateralTri (0, 0) 1)
    let z₀ := triCentroid (stdEquilateralTri (0, 0) 1)
    let c : ℝ := 10
    let h : ℝ := 1 / 10
    let θ : ℝ := Real.pi / 3
    let α₂ := pseudoBubbleAlpha2 c h
    let u := planeWave2DCosSin c θ
    let φ := c * Real.cos θ * z₀.1 + c * Real.sin θ * z₀.2
    IsEquilateralTri (stdEquilateralTri (0, 0) 1) 1 ∧
      z₀ ∈ interior Ω ∧
      (∀ m : Fin 6, triSet (hexTri z₀ h m) ⊆ Ω) ∧
      (1 / 10, 1 / 2) ∈ interior paperEquilateralDomain ∧
      (∀ z : ℝ × ℝ, helmholtzOp2D c u z = 0) ∧
      0 < c * h ∧ c * h < 3 ∧ c ^ 2 * h ^ 2 ≠ 72 ∧
      u z₀ ≠ 0 ∧
      (-(c ^ 2 * (2940 * c ^ 4 * h ^ 4 * Real.sin φ -
          42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
          42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
          80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
          30240 * c ^ 2 * h ^ 2 * Real.sin φ +
          483840 * α₂ * Real.sin φ)) / (322560 * Real.sqrt 3) =
        u z₀ * (c ^ 6 * h ^ 4 * pollutionCoeffC2 c h θ α₂ +
          c ^ 4 * h ^ 2 * pollutionCoeffC1 c h α₂)) ∧
      (-(c ^ 2 * (2940 * c ^ 4 * h ^ 4 * Real.sin φ -
          42 * c ^ 4 * h ^ 4 * Real.sin (φ + 6 * θ) +
          42 * c ^ 4 * h ^ 4 * Real.sin (-φ + 6 * θ) -
          80640 * α₂ * c ^ 2 * h ^ 2 * Real.sin φ -
          30240 * c ^ 2 * h ^ 2 * Real.sin φ +
          483840 * α₂ * Real.sin φ)) / (322560 * Real.sqrt 3) ≠
        u z₀ * (c ^ 6 * h ^ 4 * printedCoeffC2 c θ α₂ +
          c ^ 4 * h ^ 2 * pollutionCoeffC1 c h α₂)) := by
  dsimp only
  have hΩ := isEquilateralTri_stdEquilateralTri (0, 0) (zero_lt_one' ℝ)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz₀_val : triCentroid (stdEquilateralTri (0, 0) 1) = (1 / 2, Real.sqrt 3 / 6) :=
    stdEquilateralTri_centroid_val
  have hz₀_int : triCentroid (stdEquilateralTri (0, 0) 1) ∈
      interior (triSet (stdEquilateralTri (0, 0) 1)) := by
    rw [hz₀_val]
    exact stdEquilateralTri_zero_one_interior_mem (by positivity)
      (by nlinarith) (by nlinarith)
  have hsub : ∀ m : Fin 6,
      triSet (hexTri (triCentroid (stdEquilateralTri (0, 0) 1)) (1 / 10) m) ⊆
        triSet (stdEquilateralTri (0, 0) 1) := by
    rw [hz₀_val]
    refine hexTri_sub_stdEquilateralTri_one (by norm_num) ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · nlinarith
  have hφ : 10 * Real.cos (Real.pi / 3) * (triCentroid (stdEquilateralTri (0, 0) 1)).1 +
      10 * Real.sin (Real.pi / 3) * (triCentroid (stdEquilateralTri (0, 0) 1)).2 = 5 := by
    rw [hz₀_val, Real.cos_pi_div_three, Real.sin_pi_div_three]
    dsimp only
    calc 10 * (1 / 2) * (1 / 2) + 10 * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 6)
        = 5 / 2 + 5 * (Real.sqrt 3 ^ 2) / 6 := by ring
      _ = 5 := by rw [hsq3]; norm_num
  have hu_ne :
      planeWave2DCosSin 10 (Real.pi / 3) (triCentroid (stdEquilateralTri (0, 0) 1)) ≠ 0 := by
    rw [planeWave2DCosSin_def, hφ]
    have hlt1 : Real.pi < 5 := by linarith [Real.pi_le_four]
    have hlt2 : 5 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsin : Real.sin 5 < 0 := by
      have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : (5 - 2 * Real.pi) < 0)
        (by linarith : -Real.pi < 5 - 2 * Real.pi)
      rwa [Real.sin_sub_two_pi] at this
    exact hsin.ne
  have hrep := planeWave_lastSixTerms_eq_pollutionCoeffs (c := 10) (h := 1 / 10) (by norm_num)
    (by norm_num) (Real.pi / 3) (pseudoBubbleAlpha2 10 (1 / 10))
    (triCentroid (stdEquilateralTri (0, 0) 1))
  refine ⟨hΩ, hz₀_int, hsub, paperEquilateralDomain_contains_witness,
    fun z ↦ helmholtzOp2D_planeWave2DCosSin 10 (Real.pi / 3) z,
    by norm_num, by norm_num, by norm_num, hu_ne, hrep, ?_⟩
  rw [hrep]
  intro hbad
  have hc_cancel := mul_left_cancel₀ hu_ne hbad
  have hpc : pollutionCoeffC2 10 (1 / 10) (Real.pi / 3) (pseudoBubbleAlpha2 10 (1 / 10)) =
      printedCoeffC2 10 (Real.pi / 3) (pseudoBubbleAlpha2 10 (1 / 10)) := by
    have hc6h4 : ((10 : ℝ) ^ 6 * (1 / 10 : ℝ) ^ 4) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hc6h4
    linear_combination hc_cancel
  rw [pollutionCoeffC2_def, printedCoeffC2_def] at hpc
  have h100 : (1 / (10 : ℝ) ^ 2) = 1 / ((10 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ 2) := by
    apply mul_left_cancel₀ (by
      rw [pseudoBubbleAlpha2_def]; norm_num :
        (80640 : ℝ) * pseudoBubbleAlpha2 10 (1 / 10) ≠ 0)
    have hden : 322560 * Real.sqrt 3 ≠ 0 := mul_ne_zero (by norm_num) hrt3.ne'
    have hnum := congr_arg (fun x ↦ x * (322560 * Real.sqrt 3)) hpc
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hnum
    linear_combination -hnum
  norm_num at h100

/-! ### 3. Pseudo-Adaptive Bubbles, $6\theta$ Symmetry & Fourth-Order Scheme -/

/-- Pseudo-adaptive bubble height $\alpha_2(\mu, c, h) = \frac{2 \mu c^2 h^2}{3(72 - c^2 h^2)}$
obtained by scaling the right-hand side of the element bubble equation by $\mu$. -/
noncomputable def pseudoAdaptiveAlpha2 (μ c h : ℝ) : ℝ :=
  2 * μ * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))

theorem pseudoAdaptiveAlpha2_def (μ c h : ℝ) :
    pseudoAdaptiveAlpha2 μ c h = 2 * μ * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2)) := by rfl

@[simp, grind =]
theorem pseudoAdaptiveAlpha2_one (c h : ℝ) :
    pseudoAdaptiveAlpha2 1 c h = pseudoBubbleAlpha2 c h := by
  simp [pseudoAdaptiveAlpha2_def, pseudoBubbleAlpha2_def]

/-- Exact $\mu$-scaled Galerkin Ritz identity on any equilateral triangle `V` of side length `h`
whenever $c^2 h^2 \neq 72$. -/
theorem pseudoAdaptiveAlpha2_galerkin_eq {V : Fin 3 → ℝ × ℝ} {μ c h : ℝ}
    (hV : IsEquilateralTri V h) (hch : c ^ 2 * h ^ 2 ≠ 72) (i : Fin 3) :
    let α₂ := pseudoAdaptiveAlpha2 μ c h
    α₂ ^ 2 * (∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z)
        (grad2D (pyramidBubble2D V) z)) -
      α₂ ^ 2 * c ^ 2 * (∫ z in triSet V, (pyramidBubble2D V z) ^ 2) =
      α₂ * (μ * c ^ 2) * (∫ z in triSet V, triBarycentric V i z * pyramidBubble2D V z) := by
  dsimp only
  rw [hV.integral_grad_pyramidBubble2D, hV.integral_sq_pyramidBubble2D,
    hV.integral_triBarycentric_mul_pyramidBubble2D i, pseudoAdaptiveAlpha2_def]
  have hden : 72 - c ^ 2 * h ^ 2 ≠ 0 := sub_ne_zero.mpr hch.symm
  field_simp [hden]; ring

/-- Quantitative limitation of standard 2D RFB ($\mu = 1$) for $0 < c h < 3$: $C_1$ remains
positive, drops below the linear Galerkin value $C_1(0)$, and never drops below $\frac{4}{5}
C_1(0)$. -/
theorem pollutionCoeffC1_rfb_bounds {c h : ℝ} (hpos : 0 < c * h) (hlt : c * h < 3) :
    0 < pollutionCoeffC1 c h (pseudoBubbleAlpha2 c h) ∧
      pollutionCoeffC1 c h (pseudoBubbleAlpha2 c h) < pollutionCoeffC1 c h 0 ∧
      (4 / 5 : ℝ) * pollutionCoeffC1 c h 0 < pollutionCoeffC1 c h (pseudoBubbleAlpha2 c h) := by
  have hc2h2_pos : 0 < c ^ 2 * h ^ 2 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; positivity
  have hc2h2_lt : c ^ 2 * h ^ 2 < 9 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; nlinarith
  have hden : 0 < 72 - c ^ 2 * h ^ 2 := by linarith
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hC1_rfb : pollutionCoeffC1 c h (pseudoBubbleAlpha2 c h) =
      (30240 * (72 - c ^ 2 * h ^ 2) - 322560) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)) := by
    rw [pollutionCoeffC1_def, pseudoBubbleAlpha2_def]
    field_simp [hc0, hh0, hden.ne', hrt3.ne']; ring
  have hC1_0 : pollutionCoeffC1 c h 0 = 30240 / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC1_def]; simp
  rw [hC1_rfb, hC1_0]
  have hbig_den : 0 < 322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact div_pos (by nlinarith) hbig_den
  · rw [div_lt_div_iff₀ hbig_den (by positivity)]
    nlinarith
  · rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hbig_den]
    nlinarith

/-- At $\mu = 27/4$, the first pollution coefficient $C_1(c, h, \alpha_2(\mu, c, h))$ vanishes as
$h \to 0$ ($h \neq 0$) for any fixed $c \neq 0$. -/
theorem pollutionCoeffC1_pseudoAdaptive_27_div_4_tendsto_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ ↦ pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (27 / 4) c h))
      (𝓝[≠] 0) (𝓝 0) := by
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (-30240 * c ^ 2 * h ^ 2) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)) =
        pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (27 / 4) c h) := by
    have hball : Metric.ball (0 : ℝ) (1 / |c|) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (div_pos zero_lt_one (abs_pos.mpr hc))
    have hnh : Metric.ball (0 : ℝ) (1 / |c|) ∩ ({(0 : ℝ)}ᶜ) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hball) self_mem_nhdsWithin
    filter_upwards [hnh] with h ⟨hh_ball, hh0⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
    have hch_lt : |c * h| < 1 := by
      rw [lt_div_iff₀ (abs_pos.mpr hc), mul_comm] at hh_ball
      rwa [abs_mul]
    have hc2h2_lt : c ^ 2 * h ^ 2 < 1 := by
      have : (c * h) ^ 2 < 1 := by
        calc (c * h) ^ 2 = |c * h| ^ 2 := (sq_abs _).symm
          _ < 1 ^ 2 := by nlinarith [abs_nonneg (c * h)]
          _ = 1 := one_pow 2
      linarith [show c ^ 2 * h ^ 2 = (c * h) ^ 2 from by ring]
    have hden : 72 - c ^ 2 * h ^ 2 ≠ 0 := by linarith
    have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [pollutionCoeffC1_def, pseudoAdaptiveAlpha2_def]
    have hc2h2 : c ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hh0)
    have hmul : 483840 * (2 * (27 / 4 : ℝ) * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))) /
        (c ^ 2 * h ^ 2) = 2177280 / (72 - c ^ 2 * h ^ 2) := by
      have h1 : 483840 * (2 * (27 / 4 : ℝ) * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))) =
          2177280 / (72 - c ^ 2 * h ^ 2) * (c ^ 2 * h ^ 2) := by
        field_simp [hden]; ring
      rw [h1, mul_div_cancel_right₀ _ hc2h2]
    rw [hmul]
    field_simp [hden, hrt3]; ring
  have hlim : Tendsto
      (fun h : ℝ ↦ (-30240 * c ^ 2 * h ^ 2) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)))
      (𝓝 0) (𝓝 0) := by
    have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hden0 : 322560 * Real.sqrt 3 * (72 - c ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by
      simp [hrt3]
    have hcont : ContinuousAt
        (fun h : ℝ ↦ (-30240 * c ^ 2 * h ^ 2) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)))
        0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) hden0
    simpa using hcont.tendsto
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' hev

/-- At $\mu = 6.8 = 68/10$, for $0 < c h \le 1$, $|C_1|$ is reduced by more than a factor of $35$
relative to the linear Galerkin method ($\alpha_2 = 0$), and for $c h \to 0$ by a factor of
$135$. -/
theorem pollutionCoeffC1_pseudoAdaptive_68_div_10_bound {c h : ℝ} (hpos : 0 < c * h)
    (hle : c * h ≤ 1) :
    |pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (68 / 10) c h)| <
      (1 / 35 : ℝ) * |pollutionCoeffC1 c h 0| := by
  have hc2h2_pos : 0 < c ^ 2 * h ^ 2 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; positivity
  have hc2h2_le : c ^ 2 * h ^ 2 ≤ 1 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; nlinarith
  have hden : 0 < 72 - c ^ 2 * h ^ 2 := by linarith
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hC1 : pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (68 / 10) c h) =
      (-16128 - 30240 * c ^ 2 * h ^ 2) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)) := by
    rw [pollutionCoeffC1_def, pseudoAdaptiveAlpha2_def]
    have hmul : 483840 * (2 * (68 / 10 : ℝ) * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))) /
        (c ^ 2 * h ^ 2) = 2193408 / (72 - c ^ 2 * h ^ 2) := by
      have h1 : 483840 * (2 * (68 / 10 : ℝ) * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))) =
          2193408 / (72 - c ^ 2 * h ^ 2) * (c ^ 2 * h ^ 2) := by
        field_simp [hden.ne']; ring
      rw [h1, mul_div_cancel_right₀ _ hc2h2_pos.ne']
    rw [hmul]
    field_simp [hden.ne', hrt3.ne']; ring
  have hC1_0 : pollutionCoeffC1 c h 0 = 30240 / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC1_def]; simp
  rw [hC1, hC1_0]
  have hbig_den : 0 < 322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2) := by positivity
  rw [abs_div, abs_of_pos hbig_den, abs_of_neg (by linarith),
    abs_of_pos (div_pos (by norm_num) (by positivity))]
  rw [mul_div_assoc', div_lt_div_iff₀ hbig_den (by positivity)]
  nlinarith

/-- In the universal mesh-resolution regime $0 < c h < 0.65$ with $\mu = 5.4 = 54/10$, BOTH
$|C_1|$ and $|C_2|$ are strictly reduced relative to the linear Galerkin method for every wave
angle $\theta \in \mathbb{R}$. -/
theorem pollutionCoeffC_pseudoAdaptive_54_div_10_bounds {c h : ℝ} (hpos : 0 < c * h)
    (hlt : c * h < 65 / 100) (θ : ℝ) :
    |pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (54 / 10) c h)| < |pollutionCoeffC1 c h 0| ∧
      |pollutionCoeffC2 c h θ (pseudoAdaptiveAlpha2 (54 / 10) c h)| <
        |pollutionCoeffC2 c h θ 0| := by
  have hc2h2_pos : 0 < c ^ 2 * h ^ 2 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; positivity
  have hc2h2_lt : c ^ 2 * h ^ 2 < 4225 / 10000 := by
    have : c ^ 2 * h ^ 2 = (c * h) ^ 2 := by ring
    rw [this]; nlinarith
  have hden : 0 < 72 - c ^ 2 * h ^ 2 := by linarith
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hbig_den : 0 < 322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2) := by positivity
  have hC1 : pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (54 / 10) c h) =
      (435456 - 30240 * c ^ 2 * h ^ 2) / (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)) := by
    rw [pollutionCoeffC1_def, pseudoAdaptiveAlpha2_def]
    field_simp [hc0, hh0, hden.ne', hrt3.ne']; ring
  have hC1_0 : pollutionCoeffC1 c h 0 = 30240 / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC1_def]; simp
  have hC2 : pollutionCoeffC2 c h θ (pseudoAdaptiveAlpha2 (54 / 10) c h) =
      ((-2940 + 84 * Real.cos (6 * θ)) * (72 - c ^ 2 * h ^ 2) + 290304) /
        (322560 * Real.sqrt 3 * (72 - c ^ 2 * h ^ 2)) := by
    rw [pollutionCoeffC2_def, pseudoAdaptiveAlpha2_def]
    field_simp [hc0, hh0, hden.ne', hrt3.ne']; ring
  have hC2_0 : pollutionCoeffC2 c h θ 0 =
      (-2940 + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC2_def]; simp
  have hcos_bd : -1 ≤ Real.cos (6 * θ) ∧ Real.cos (6 * θ) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  constructor
  · rw [hC1, hC1_0, abs_div, abs_of_pos hbig_den, abs_of_pos (by nlinarith),
      abs_of_pos (div_pos (by norm_num) (by positivity)),
      div_lt_div_iff₀ hbig_den (by positivity)]
    nlinarith
  · rw [hC2, hC2_0, abs_div, abs_of_pos hbig_den, abs_div,
      abs_of_pos (by positivity : 0 < 322560 * Real.sqrt 3)]
    have hnum_neg : ((-2940 + 84 * Real.cos (6 * θ)) * (72 - c ^ 2 * h ^ 2) + 290304) > 0 := by
      nlinarith
    have hnum0_neg : -2940 + 84 * Real.cos (6 * θ) < 0 := by linarith
    rw [abs_of_pos hnum_neg, abs_of_neg hnum0_neg, div_lt_div_iff₀ hbig_den (by positivity)]
    nlinarith

/-- Hexagonal $6\theta$-periodicity of `pollutionCoeffC2`: rotating the plane-wave angle by any
integer multiple of $\pi/3$ preserves $C_2$ identically. -/
theorem pollutionCoeffC2_add_pi_div_three (c h θ α₂ : ℝ) (k : ℤ) :
    pollutionCoeffC2 c h (θ + (k : ℝ) * (Real.pi / 3)) α₂ = pollutionCoeffC2 c h θ α₂ := by
  rw [pollutionCoeffC2_def, pollutionCoeffC2_def]
  have harg : 6 * (θ + (k : ℝ) * (Real.pi / 3)) = 6 * θ + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Equal values of $C_2$ at the four benchmark angles $\theta = 0, \pi/3, 2\pi/3, \pi$. -/
theorem pollutionCoeffC2_benchmark_angles (c h α₂ : ℝ) :
    pollutionCoeffC2 c h 0 α₂ = pollutionCoeffC2 c h (Real.pi / 3) α₂ ∧
      pollutionCoeffC2 c h (Real.pi / 3) α₂ = pollutionCoeffC2 c h (2 * Real.pi / 3) α₂ ∧
      pollutionCoeffC2 c h (2 * Real.pi / 3) α₂ = pollutionCoeffC2 c h Real.pi α₂ := by
  have h1 := pollutionCoeffC2_add_pi_div_three c h 0 α₂ 1
  have h2 := pollutionCoeffC2_add_pi_div_three c h 0 α₂ 2
  have h3 := pollutionCoeffC2_add_pi_div_three c h 0 α₂ 3
  simp only [Int.cast_one, Int.cast_ofNat, zero_add, one_mul] at h1 h2 h3
  rw [show (2 : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 from by ring] at h2
  rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi from by ring] at h3
  exact ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩

/-- Fourth-order 7-point plane-wave bubble parameter $\alpha_2 = c^2 h^2 / 16 = 0.0625 c^2 h^2$. -/
noncomputable def fourthOrderAlpha2 (c h : ℝ) : ℝ :=
  c ^ 2 * h ^ 2 / 16

theorem fourthOrderAlpha2_def (c h : ℝ) :
    fourthOrderAlpha2 c h = c ^ 2 * h ^ 2 / 16 := by rfl

theorem fourthOrderAlpha2_eq_decimal (c h : ℝ) :
    fourthOrderAlpha2 c h = (0.0625 : ℝ) * c ^ 2 * h ^ 2 := by
  rw [fourthOrderAlpha2_def]; ring_nf

/-- Choice $\alpha_2 = c^2 h^2 / 16$ annihilates $C_1$ identically for all nonzero $c, h$. -/
@[simp, grind =]
theorem pollutionCoeffC1_fourthOrder {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) :
    pollutionCoeffC1 c h (fourthOrderAlpha2 c h) = 0 := by
  rw [pollutionCoeffC1_def, fourthOrderAlpha2_def]
  have hc2h2 : c ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hh)
  field_simp [hc2h2]; norm_num

/-- The fourth-order choice $\alpha_2 = c^2 h^2 / 16$ also strictly decreases $|C_2|$ relative to
the linear Galerkin scheme for all $c \neq 0$, $h \neq 0$, and every wave angle $\theta \in
\mathbb{R}$. -/
theorem pollutionCoeffC2_fourthOrder_lt {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (θ : ℝ) :
    |pollutionCoeffC2 c h θ (fourthOrderAlpha2 c h)| < |pollutionCoeffC2 c h θ 0| := by
  have hc2h2 : c ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hh)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hC2 : pollutionCoeffC2 c h θ (fourthOrderAlpha2 c h) =
      (2100 + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC2_def, fourthOrderAlpha2_def]
    field_simp [hc2h2, hrt3.ne']; ring
  have hC2_0 : pollutionCoeffC2 c h θ 0 =
      (-2940 + 84 * Real.cos (6 * θ)) / (322560 * Real.sqrt 3) := by
    rw [pollutionCoeffC2_def]; simp
  have hcos_bd : -1 ≤ Real.cos (6 * θ) ∧ Real.cos (6 * θ) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [hC2, hC2_0, abs_div, abs_div, abs_of_pos (by positivity : 0 < 322560 * Real.sqrt 3)]
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma cos_deriv_cycle (n : ℕ) (s : ℝ) :
    iteratedDeriv n Real.cos s =
      if n % 4 = 0 then Real.cos s
      else if n % 4 = 1 then -Real.sin s
      else if n % 4 = 2 then -Real.cos s
      else Real.sin s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n Real.cos = fun s' ↦
          if n % 4 = 0 then Real.cos s'
          else if n % 4 = 1 then -Real.sin s'
          else if n % 4 = 2 then -Real.cos s'
          else Real.sin s' := by ext s'; exact ih s'
      rw [hfun]
      have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hc with h | h | h | h
      · have h1 : (n + 1) % 4 = 1 := by omega
        simp [h, h1, (Real.hasDerivAt_cos s).deriv]
      · have h1 : (n + 1) % 4 = 2 := by omega
        simp [h, h1, (Real.hasDerivAt_sin s).deriv]
      · have h1 : (n + 1) % 4 = 3 := by omega
        simp [h, h1, (Real.hasDerivAt_cos s).deriv]
      · have h1 : (n + 1) % 4 = 0 := by omega
        simp [h, h1, (Real.hasDerivAt_sin s).deriv]

private lemma cos_taylor_rem_le (m : ℕ) (hm : m = 3 ∨ m = 5) (t : ℝ) :
    |Real.cos t - taylorWithinEval Real.cos m (Set.uIcc 0 t) 0 t| ≤
      t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  by_cases ht : t = 0
  · subst ht; rcases hm with rfl | rfl <;> norm_num [taylor_within_apply]
  · obtain ⟨ξ, _, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.cos)
      (x := t) (x₀ := 0) (n := m) (Ne.symm ht) Real.contDiff_cos.contDiffOn
    rw [hξ, sub_zero]
    have hpow : |t| ^ (m + 1) = t ^ (m + 1) := by
      rcases hm with rfl | rfl
      · rw [show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
      · rw [show (5 + 1 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
    have hcs : |iteratedDeriv (m + 1) Real.cos ξ| ≤ 1 := by
      rw [cos_deriv_cycle]; split_ifs <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    have hnonneg : 0 ≤ t ^ (m + 1) := by
      rcases hm with rfl | rfl
      · rw [show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul]; positivity
      · rw [show (5 + 1 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity
    have hfac : |((m + 1).factorial : ℝ)| = ((m + 1).factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
    rw [abs_div, abs_mul, abs_pow, hfac, hpow]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hnonneg hcs) (Nat.cast_nonneg _)

private lemma cos_taylor4_remainder_bound (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)| ≤ t ^ 6 / 720 := by
  by_cases ht : t = 0
  · subst ht; norm_num
  · have hu := uniqueDiffOn_uIcc (Ne.symm ht)
    have heq : ∀ k ≤ 5, iteratedDerivWithin k Real.cos (Set.uIcc 0 t) 0 =
        iteratedDeriv k Real.cos 0 := fun k _ ↦
      iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
    have hpoly : taylorWithinEval Real.cos 5 (Set.uIcc 0 t) 0 t = 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, smul_eq_mul, heq 0 (by omega), heq 1 (by omega), heq 2 (by omega),
        heq 3 (by omega), heq 4 (by omega), heq 5 (by omega), cos_deriv_cycle]
      norm_num [Nat.factorial]; ring
    have hrem := cos_taylor_rem_le 5 (Or.inr rfl) t
    rw [hpoly] at hrem; norm_num [Nat.factorial] at hrem; exact hrem

private lemma cos_taylor2_remainder_bound (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · have hu := uniqueDiffOn_uIcc (Ne.symm hx)
    have heq : ∀ k ≤ 3, iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
        iteratedDeriv k Real.cos 0 := fun k _ ↦
      iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
    have hpoly : taylorWithinEval Real.cos 3 (Set.uIcc 0 x) 0 x = 1 - x ^ 2 / 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, smul_eq_mul, heq 0 (by omega), heq 1 (by omega), heq 2 (by omega),
        heq 3 (by omega), cos_deriv_cycle]
      norm_num [Nat.factorial]; ring
    have hrem := cos_taylor_rem_le 3 (Or.inl rfl) x
    rw [hpoly] at hrem; norm_num [Nat.factorial] at hrem; exact hrem

private lemma hex_planeWave_cos_sum (c h θ : ℝ) :
    let t₁ := c * h * Real.cos θ
    let t₂ := c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)
    let t₃ := c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)
    t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 = 3 / 2 * c ^ 2 * h ^ 2 ∧
      t₁ ^ 4 + t₂ ^ 4 + t₃ ^ 4 = 9 / 8 * c ^ 4 * h ^ 4 := by
  dsimp only
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor
  · calc (c * h * Real.cos θ) ^ 2 +
          (c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 +
          (c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)) ^ 2
        = 3 / 2 * c ^ 2 * h ^ 2 * (Real.cos θ ^ 2 + (Real.sqrt 3 ^ 2 / 3) * Real.sin θ ^ 2) := by
          ring
      _ = 3 / 2 * c ^ 2 * h ^ 2 := by
          rw [hsq3]; linear_combination (3 / 2 * c ^ 2 * h ^ 2) * hsq
  · have hsq3' : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq3]; norm_num
    have h4 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hsq]; norm_num
    calc (c * h * Real.cos θ) ^ 4 +
          (c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)) ^ 4 +
          (c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)) ^ 4
        = c ^ 4 * h ^ 4 * (9 / 8 * Real.cos θ ^ 4 +
            3 / 4 * Real.sqrt 3 ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 +
            1 / 8 * Real.sqrt 3 ^ 4 * Real.sin θ ^ 4) := by ring
      _ = 9 / 8 * c ^ 4 * h ^ 4 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by
          rw [hsq3, hsq3']; ring
      _ = 9 / 8 * c ^ 4 * h ^ 4 := by rw [h4, mul_one]

private lemma hex_planeWave_t_sq_le (c h θ : ℝ) :
    (c * h * Real.cos θ) ^ 2 ≤ c ^ 2 * h ^ 2 ∧
      (c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 ≤ c ^ 2 * h ^ 2 ∧
      (c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 ≤ c ^ 2 * h ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq := Real.cos_sq_add_sin_sq θ
  have ht1 : (c * h * Real.cos θ) ^ 2 ≤ c ^ 2 * h ^ 2 := by
    rw [show (c * h * Real.cos θ) ^ 2 = c ^ 2 * h ^ 2 * Real.cos θ ^ 2 by ring]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg (Real.sin θ)])
  have hcomb : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (c * h * (Real.cos θ / 2 + s * (Real.sqrt 3 / 2 * Real.sin θ))) ^ 2 ≤ c ^ 2 * h ^ 2 :=
    fun s hs ↦ by
      have hle : (Real.cos θ / 2 + s * (Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 ≤ 1 := by
        have h1 : (Real.cos θ / 2 + s * (Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 +
            (Real.sqrt 3 / 2 * Real.cos θ - s * (Real.sin θ / 2)) ^ 2 =
            Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
          rcases hs with rfl | rfl <;> (ring_nf; rw [hsq3]; ring)
        nlinarith [sq_nonneg (Real.sqrt 3 / 2 * Real.cos θ - s * (Real.sin θ / 2))]
      rw [show (c * h * (Real.cos θ / 2 + s * (Real.sqrt 3 / 2 * Real.sin θ))) ^ 2 =
          c ^ 2 * h ^ 2 * (Real.cos θ / 2 + s * (Real.sqrt 3 / 2 * Real.sin θ)) ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) hle
  refine ⟨ht1, ?_, ?_⟩
  · simpa using hcomb 1 (Or.inl rfl)
  · simpa [sub_eq_add_neg] using hcomb (-1) (Or.inr rfl)

private lemma hex_planeWave_S_bounds (c h θ : ℝ) :
    let t₁ := c * h * Real.cos θ
    let t₂ := c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)
    let t₃ := c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)
    let S₀ := Real.cos t₁ + Real.cos t₂ + Real.cos t₃
    let P₀ := 3 - (3 / 4) * c ^ 2 * h ^ 2 + (3 / 64) * c ^ 4 * h ^ 4
    |S₀ - P₀| ≤ c ^ 6 * h ^ 6 / 240 ∧
      |S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)| ≤ 3 / 64 * c ^ 4 * h ^ 4 ∧
      |S₀ - 3| ≤ 3 / 4 * c ^ 2 * h ^ 2 := by
  dsimp only
  set t₁ := c * h * Real.cos θ
  set t₂ := c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)
  set t₃ := c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)
  set S₀ := Real.cos t₁ + Real.cos t₂ + Real.cos t₃
  set P₀ := 3 - (3 / 4) * c ^ 2 * h ^ 2 + (3 / 64) * c ^ 4 * h ^ 4
  have hpow24 := hex_planeWave_cos_sum c h θ
  have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d ↦
    (abs_add_le (a + b) d).trans (add_le_add_left (abs_add_le a b) _)
  have hP0_eq : P₀ = (1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24) + (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24) +
      (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24) := by
    have h1 := hpow24.1
    have h2 := hpow24.2
    calc P₀ = 3 - 1 / 2 * (3 / 2 * c ^ 2 * h ^ 2) + 1 / 24 * (9 / 8 * c ^ 4 * h ^ 4) := by
          dsimp [P₀]; ring
      _ = 3 - 1 / 2 * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2) + 1 / 24 * (t₁ ^ 4 + t₂ ^ 4 + t₃ ^ 4) := by
          rw [← h1, ← h2]
      _ = (1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24) + (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24) +
          (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24) := by ring
  have htsq := hex_planeWave_t_sq_le c h θ
  have hcos_sum_bd : t₁ ^ 6 + t₂ ^ 6 + t₃ ^ 6 ≤ 3 * c ^ 6 * h ^ 6 := by
    have hp1 : t₁ ^ 6 ≤ (c ^ 2 * h ^ 2) ^ 3 := by
      rw [show t₁ ^ 6 = (t₁ ^ 2) ^ 3 from by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) htsq.1 3
    have hp2 : t₂ ^ 6 ≤ (c ^ 2 * h ^ 2) ^ 3 := by
      rw [show t₂ ^ 6 = (t₂ ^ 2) ^ 3 from by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) htsq.2.1 3
    have hp3 : t₃ ^ 6 ≤ (c ^ 2 * h ^ 2) ^ 3 := by
      rw [show t₃ ^ 6 = (t₃ ^ 2) ^ 3 from by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) htsq.2.2 3
    linarith [show (c ^ 2 * h ^ 2) ^ 3 = c ^ 6 * h ^ 6 from by ring]
  have hS_bd : |S₀ - P₀| ≤ c ^ 6 * h ^ 6 / 240 := by
    rw [hP0_eq]
    have hsp : S₀ - ((1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24) + (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24) +
        (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24)) =
        (Real.cos t₁ - (1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24)) +
        (Real.cos t₂ - (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24)) +
        (Real.cos t₃ - (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24)) := by dsimp [S₀]; ring
    rw [hsp]
    have hb1 := cos_taylor4_remainder_bound t₁
    have hb2 := cos_taylor4_remainder_bound t₂
    have hb3 := cos_taylor4_remainder_bound t₃
    have htri1 : |(Real.cos t₁ - (1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24)) +
          (Real.cos t₂ - (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24)) +
          (Real.cos t₃ - (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24))| ≤
        (t₁ ^ 6 + t₂ ^ 6 + t₃ ^ 6) / 720 := by
      calc _ ≤ |Real.cos t₁ - (1 - t₁ ^ 2 / 2 + t₁ ^ 4 / 24)| +
              |Real.cos t₂ - (1 - t₂ ^ 2 / 2 + t₂ ^ 4 / 24)| +
              |Real.cos t₃ - (1 - t₃ ^ 2 / 2 + t₃ ^ 4 / 24)| := htri _ _ _
        _ ≤ t₁ ^ 6 / 720 + t₂ ^ 6 / 720 + t₃ ^ 6 / 720 := add_le_add (add_le_add hb1 hb2) hb3
        _ = (t₁ ^ 6 + t₂ ^ 6 + t₃ ^ 6) / 720 := by ring
    linarith
  have hS_lin_bd : |S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)| ≤ 3 / 64 * c ^ 4 * h ^ 4 := by
    have hsp : S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2) =
        (Real.cos t₁ - (1 - t₁ ^ 2 / 2)) + (Real.cos t₂ - (1 - t₂ ^ 2 / 2)) +
        (Real.cos t₃ - (1 - t₃ ^ 2 / 2)) := by
      have h1 := hpow24.1
      calc S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)
          = S₀ - 3 + 1 / 2 * (3 / 2 * c ^ 2 * h ^ 2) := by ring
        _ = S₀ - 3 + 1 / 2 * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2) := by rw [← h1]
        _ = (Real.cos t₁ - (1 - t₁ ^ 2 / 2)) + (Real.cos t₂ - (1 - t₂ ^ 2 / 2)) +
            (Real.cos t₃ - (1 - t₃ ^ 2 / 2)) := by dsimp [S₀]; ring
    have h1 := cos_taylor2_remainder_bound t₁
    have h2 := cos_taylor2_remainder_bound t₂
    have h3 := cos_taylor2_remainder_bound t₃
    calc |S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)|
        ≤ |Real.cos t₁ - (1 - t₁ ^ 2 / 2)| + |Real.cos t₂ - (1 - t₂ ^ 2 / 2)| +
            |Real.cos t₃ - (1 - t₃ ^ 2 / 2)| := by rw [hsp]; exact htri _ _ _
      _ ≤ t₁ ^ 4 / 24 + t₂ ^ 4 / 24 + t₃ ^ 4 / 24 := add_le_add (add_le_add h1 h2) h3
      _ = 3 / 64 * c ^ 4 * h ^ 4 := by
          have h4 := hpow24.2
          calc t₁ ^ 4 / 24 + t₂ ^ 4 / 24 + t₃ ^ 4 / 24
              = 1 / 24 * (t₁ ^ 4 + t₂ ^ 4 + t₃ ^ 4) := by ring
            _ = 1 / 24 * (9 / 8 * c ^ 4 * h ^ 4) := by rw [h4]
            _ = 3 / 64 * c ^ 4 * h ^ 4 := by ring
  have hS_quad_bd : |S₀ - 3| ≤ 3 / 4 * c ^ 2 * h ^ 2 := by
    have hsp : S₀ - 3 = (Real.cos t₁ - 1) + (Real.cos t₂ - 1) + (Real.cos t₃ - 1) := by
      dsimp [S₀]; ring
    have hcos_quad : ∀ x : ℝ, |Real.cos x - 1| ≤ x ^ 2 / 2 := fun x ↦ by
      have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul (x / 2)
        have hs : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        rw [show 2 * (x / 2) = x from by ring] at this
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one x]), h1]
      have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
      have hs2 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
        nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2), sq_abs (Real.sin (x / 2)),
          sq_abs (x / 2)]
      linarith
    have hc1 := hcos_quad t₁
    have hc2 := hcos_quad t₂
    have hc3 := hcos_quad t₃
    calc |S₀ - 3|
        ≤ |Real.cos t₁ - 1| + |Real.cos t₂ - 1| + |Real.cos t₃ - 1| := by
          rw [hsp]; exact htri _ _ _
      _ ≤ t₁ ^ 2 / 2 + t₂ ^ 2 / 2 + t₃ ^ 2 / 2 := add_le_add (add_le_add hc1 hc2) hc3
      _ = 3 / 4 * c ^ 2 * h ^ 2 := by
          have h1 := hpow24.1
          calc t₁ ^ 2 / 2 + t₂ ^ 2 / 2 + t₃ ^ 2 / 2
              = 1 / 2 * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2) := by ring
            _ = 1 / 2 * (3 / 2 * c ^ 2 * h ^ 2) := by rw [h1]
            _ = 3 / 4 * c ^ 2 * h ^ 2 := by ring
  exact ⟨hS_bd, hS_lin_bd, hS_quad_bd⟩

private lemma hex_planeWave_inner_bound {c h S₀ P₀ : ℝ} (hh : h ≠ 0)
    (hS_bd : |S₀ - P₀| ≤ c ^ 6 * h ^ 6 / 240)
    (hS_lin_bd : |S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)| ≤ 3 / 64 * c ^ 4 * h ^ 4)
    (hS_quad_bd : |S₀ - 3| ≤ 3 / 4 * c ^ 2 * h ^ 2) :
    |(-2 * (S₀ - P₀) / (Real.sqrt 3 * h ^ 2)) -
        (c ^ 2 / (4 * Real.sqrt 3)) * (S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)) -
        ((c ^ 4 * h ^ 2) / (48 * Real.sqrt 3)) * (S₀ - 3)| ≤
      (1 / 40 : ℝ) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6) := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_ge : (3 / 2 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h1 : |-2 * (S₀ - P₀) / (Real.sqrt 3 * h ^ 2)| ≤ c ^ 6 * h ^ 4 / (120 * Real.sqrt 3) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_mul, abs_of_pos hrt3,
      abs_pow, sq_abs]
    have hpos_den : 0 < Real.sqrt 3 * h ^ 2 := mul_pos hrt3 (sq_pos_of_ne_zero hh)
    rw [div_le_iff₀ hpos_den]
    have h2 := mul_le_mul_of_nonneg_left hS_bd two_pos.le
    refine h2.trans_eq ?_
    have : (1 : ℝ) / Real.sqrt 3 * Real.sqrt 3 = 1 := one_div_mul_cancel hrt3.ne'
    calc 2 * (c ^ 6 * h ^ 6 / 240)
        = (c ^ 6 * h ^ 4 / 120 * h ^ 2) * 1 := by ring
      _ = (c ^ 6 * h ^ 4 / 120 * h ^ 2) * (1 / Real.sqrt 3 * Real.sqrt 3) := by rw [this]
      _ = (c ^ 6 * h ^ 4 / (120 * Real.sqrt 3)) * (Real.sqrt 3 * h ^ 2) := by ring
  have h2 : |(c ^ 2 / (4 * Real.sqrt 3)) * (S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2))| ≤
      3 * c ^ 6 * h ^ 4 / (256 * Real.sqrt 3) := by
    rw [abs_mul, abs_div, abs_pow, sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hrt3]
    calc c ^ 2 / (4 * Real.sqrt 3) * |S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)|
        ≤ c ^ 2 / (4 * Real.sqrt 3) * (3 / 64 * c ^ 4 * h ^ 4) :=
          mul_le_mul_of_nonneg_left hS_lin_bd (by positivity)
      _ = 3 * c ^ 6 * h ^ 4 / (256 * Real.sqrt 3) := by ring
  have h3 : |((c ^ 4 * h ^ 2) / (48 * Real.sqrt 3)) * (S₀ - 3)| ≤
      c ^ 6 * h ^ 4 / (64 * Real.sqrt 3) := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, sq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 48 * Real.sqrt 3)]
    have hpow4 : |c| ^ 4 = c ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [hpow4]
    calc c ^ 4 * h ^ 2 / (48 * Real.sqrt 3) * |S₀ - 3|
        ≤ c ^ 4 * h ^ 2 / (48 * Real.sqrt 3) * (3 / 4 * c ^ 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hS_quad_bd (by positivity)
      _ = c ^ 6 * h ^ 4 / (64 * Real.sqrt 3) := by ring
  have htri_sub : ∀ a b d : ℝ, |a - b - d| ≤ |a| + |b| + |d| := fun a b d ↦
    (abs_sub (a - b) d).trans (add_le_add_left (abs_sub a b) _)
  have hsum_le : c ^ 6 * h ^ 4 / (120 * Real.sqrt 3) +
      3 * c ^ 6 * h ^ 4 / (256 * Real.sqrt 3) + c ^ 6 * h ^ 4 / (64 * Real.sqrt 3) ≤
      (1 / 40 : ℝ) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6) := by
    have hnonneg : 0 ≤ c ^ 6 * h ^ 4 := by positivity
    have hcoeff : 1 / (120 * Real.sqrt 3) + 3 / (256 * Real.sqrt 3) + 1 / (64 * Real.sqrt 3) ≤
        (1 / 40 : ℝ) := by
      have h137 : (137 / 3840 : ℝ) / Real.sqrt 3 ≤ 1 / 40 := by
        rw [div_le_iff₀ hrt3]
        linarith
      calc 1 / (120 * Real.sqrt 3) + 3 / (256 * Real.sqrt 3) + 1 / (64 * Real.sqrt 3)
          = (1 / 120 + 3 / 256 + 1 / 64) / Real.sqrt 3 := by ring
        _ = (137 / 3840 : ℝ) / Real.sqrt 3 := by norm_num
        _ ≤ 1 / 40 := h137
    calc c ^ 6 * h ^ 4 / (120 * Real.sqrt 3) + 3 * c ^ 6 * h ^ 4 / (256 * Real.sqrt 3) +
            c ^ 6 * h ^ 4 / (64 * Real.sqrt 3)
        = (1 / (120 * Real.sqrt 3) + 3 / (256 * Real.sqrt 3) + 1 / (64 * Real.sqrt 3)) *
            (c ^ 6 * h ^ 4) := by ring
      _ ≤ (1 / 40 : ℝ) * (c ^ 6 * h ^ 4) := mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ ≤ (1 / 40 : ℝ) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  exact ((htri_sub _ _ _).trans (add_le_add (add_le_add h1 h2) h3)).trans hsum_le

/-- Explicit global fourth-order consistency bound for the 7-point scheme with
$\alpha_2 = c^2 h^2 / 16$ on EVERY two-dimensional Helmholtz plane wave
$u(x,y) = A\cos(c\cos\theta\,x + c\sin\theta\,y) + B\sin(c\cos\theta\,x + c\sin\theta\,y)$
and every nonzero mesh size $h \neq 0$:
$|\tau(z)| \le \frac{1}{40}(|A| + |B|)(c^6 h^4 + c^8 h^6)$. -/
theorem hexStencil2D_fourthOrder_planeWave_bound (A B c θ : ℝ) (z : ℝ × ℝ) {h : ℝ} (hh : h ≠ 0) :
    let u : ℝ × ℝ → ℝ := fun w ↦
      A * Real.cos (c * Real.cos θ * w.1 + c * Real.sin θ * w.2) +
        B * Real.sin (c * Real.cos θ * w.1 + c * Real.sin θ * w.2)
    |hexStencil2D c h (fourthOrderAlpha2 c h) u z| ≤
      (1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6) := by
  dsimp only
  set φ : ℝ := c * Real.cos θ * z.1 + c * Real.sin θ * z.2
  set t₁ : ℝ := c * h * Real.cos θ
  set t₂ : ℝ := c * h * (Real.cos θ / 2 + Real.sqrt 3 / 2 * Real.sin θ)
  set t₃ : ℝ := c * h * (Real.cos θ / 2 - Real.sqrt 3 / 2 * Real.sin θ)
  have hcos_sum : ∀ δ : ℝ, Real.cos (φ + δ) + Real.cos (φ - δ) = 2 * Real.cos φ * Real.cos δ := by
    intro δ; rw [Real.cos_add, Real.cos_sub]; ring
  have hsin_sum : ∀ δ : ℝ, Real.sin (φ + δ) + Real.sin (φ - δ) = 2 * Real.sin φ * Real.cos δ := by
    intro δ; rw [Real.sin_add, Real.sin_sub]; ring
  let u : ℝ × ℝ → ℝ := fun w ↦
    A * Real.cos (c * Real.cos θ * w.1 + c * Real.sin θ * w.2) +
      B * Real.sin (c * Real.cos θ * w.1 + c * Real.sin θ * w.2)
  have hsum_u : ∑ m : Fin 6, u (hexNeighbor z h m) =
      2 * (A * Real.cos φ + B * Real.sin φ) *
        (Real.cos t₁ + Real.cos t₂ + Real.cos t₃) := by
    rw [Fin.sum_univ_six]
    have hp0 : c * Real.cos θ * (hexNeighbor z h 0).1 +
        c * Real.sin θ * (hexNeighbor z h 0).2 = φ - t₁ := by
      simp [hexNeighbor_def, φ, t₁]; ring
    have hp1 : c * Real.cos θ * (hexNeighbor z h 1).1 +
        c * Real.sin θ * (hexNeighbor z h 1).2 = φ - t₃ := by
      simp [hexNeighbor_def, φ, t₃]; ring
    have hp2 : c * Real.cos θ * (hexNeighbor z h 2).1 +
        c * Real.sin θ * (hexNeighbor z h 2).2 = φ + t₂ := by
      simp [hexNeighbor_def, φ, t₂]; ring
    have hp3 : c * Real.cos θ * (hexNeighbor z h 3).1 +
        c * Real.sin θ * (hexNeighbor z h 3).2 = φ + t₁ := by
      simp [hexNeighbor_def, φ, t₁]; ring
    have hp4 : c * Real.cos θ * (hexNeighbor z h 4).1 +
        c * Real.sin θ * (hexNeighbor z h 4).2 = φ + t₃ := by
      simp [hexNeighbor_def, φ, t₃]; ring
    have hp5 : c * Real.cos θ * (hexNeighbor z h 5).1 +
        c * Real.sin θ * (hexNeighbor z h 5).2 = φ - t₂ := by
      simp [hexNeighbor_def, φ, t₂]; ring
    dsimp only [u]
    rw [hp0, hp1, hp2, hp3, hp4, hp5]
    linear_combination (A * hcos_sum t₁ + A * hcos_sum t₂ + A * hcos_sum t₃) +
      (B * hsin_sum t₁ + B * hsin_sum t₂ + B * hsin_sum t₃)
  have hu0 : u z = A * Real.cos φ + B * Real.sin φ := rfl
  set S₀ : ℝ := Real.cos t₁ + Real.cos t₂ + Real.cos t₃
  set P₀ : ℝ := 3 - (3 / 4) * c ^ 2 * h ^ 2 + (3 / 64) * c ^ 4 * h ^ 4
  have hS := hex_planeWave_S_bounds c h θ
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_bd : |A * Real.cos φ + B * Real.sin φ| ≤ |A| + |B| := by
    calc |A * Real.cos φ + B * Real.sin φ|
        ≤ |A * Real.cos φ| + |B * Real.sin φ| := abs_add_le _ _
      _ = |A| * |Real.cos φ| + |B| * |Real.sin φ| := by rw [abs_mul, abs_mul]
      _ ≤ |A| * 1 + |B| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg A))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg B))
      _ = |A| + |B| := by ring
  have hex_id : hexStencil2D c h (fourthOrderAlpha2 c h) u z =
      (A * Real.cos φ + B * Real.sin φ) *
        ((-2 * (S₀ - P₀) / (Real.sqrt 3 * h ^ 2)) -
          (c ^ 2 / (4 * Real.sqrt 3)) * (S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)) -
          ((c ^ 4 * h ^ 2) / (48 * Real.sqrt 3)) * (S₀ - 3)) := by
    rw [hexStencil2D_def, hexStencilDiscrete_def, fourthOrderAlpha2_def, hsum_u, hu0]
    dsimp [S₀, P₀]
    field_simp [hh, hrt3.ne']
    ring
  rw [hex_id, abs_mul]
  have hinner_bd := hex_planeWave_inner_bound hh hS.1 hS.2.1 hS.2.2
  calc |A * Real.cos φ + B * Real.sin φ| *
        |(-2 * (S₀ - P₀) / (Real.sqrt 3 * h ^ 2)) -
          (c ^ 2 / (4 * Real.sqrt 3)) * (S₀ - (3 - 3 / 4 * c ^ 2 * h ^ 2)) -
          ((c ^ 4 * h ^ 2) / (48 * Real.sqrt 3)) * (S₀ - 3)|
      ≤ (|A| + |B|) * ((1 / 40 : ℝ) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6)) :=
        mul_le_mul hu_bd hinner_bd (abs_nonneg _) (by positivity)
    _ = (1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6) := by ring

/-- Fourth-order consistency $O(h^4)$ as $h \to 0$ ($h \neq 0$) of the 7-point scheme with
$\alpha_2 = c^2 h^2 / 16$ on every two-dimensional Helmholtz plane wave. -/
theorem hexStencil2D_fourthOrder_planeWave_isBigO (A B c θ : ℝ) (z : ℝ × ℝ) :
    let u : ℝ × ℝ → ℝ := fun w ↦
      A * Real.cos (c * Real.cos θ * w.1 + c * Real.sin θ * w.2) +
        B * Real.sin (c * Real.cos θ * w.1 + c * Real.sin θ * w.2)
    (fun h : ℝ ↦ hexStencil2D c h (fourthOrderAlpha2 c h) u z) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  dsimp only
  let u : ℝ × ℝ → ℝ := fun w ↦
    A * Real.cos (c * Real.cos θ * w.1 + c * Real.sin θ * w.2) +
      B * Real.sin (c * Real.cos θ * w.1 + c * Real.sin θ * w.2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 + c ^ 8), ?_⟩
  have hnh : Metric.ball (0 : ℝ) 1 ∩ ({(0 : ℝ)}ᶜ) ∈ 𝓝[≠] (0 : ℝ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
      self_mem_nhdsWithin
  filter_upwards [hnh] with h ⟨hh, hh0⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hbd := hexStencil2D_fourthOrder_planeWave_bound A B c θ z hh0
  have hh2 : h ^ 2 ≤ 1 := by
    calc h ^ 2 = |h| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := by nlinarith [abs_nonneg h]
      _ = 1 := one_pow 2
  have hc8h6 : c ^ 8 * h ^ 6 ≤ c ^ 8 * h ^ 4 := by
    calc c ^ 8 * h ^ 6 = (c ^ 8 * h ^ 4) * h ^ 2 := by ring
      _ ≤ (c ^ 8 * h ^ 4) * 1 := mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = c ^ 8 * h ^ 4 := mul_one _
  have h4 : |h ^ 4| = h ^ 4 := abs_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h4]
  refine hbd.trans ?_
  calc (1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 6)
      ≤ (1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 * h ^ 4 + c ^ 8 * h ^ 4) := by gcongr
    _ = (1 / 40 : ℝ) * (|A| + |B|) * (c ^ 6 + c ^ 8) * h ^ 4 := by ring

/-- Joint intended-domain non-vacuity witness on a genuine non-degenerate 2D equilateral
triangulation: $\Omega = \mathrm{triSet}(\mathrm{stdEquilateralTri}(0, 0)\,1)$, centroid $z_0$,
wave number $c = 10$, mesh size $h = 1/20$ ($c h = 1/2 < 0.65$), angle $\theta = \pi/3$, and
plane wave $u = \mathrm{planeWave2DCosSin}\,c\,\theta$. -/
theorem joint_intended_domain_2d_witness :
    let VΩ := stdEquilateralTri (0, 0) 1
    let Ω := triSet VΩ
    let z₀ := triCentroid VΩ
    let c : ℝ := 10
    let h : ℝ := 1 / 20
    let θ : ℝ := Real.pi / 3
    let u := planeWave2DCosSin c θ
    IsEquilateralTri VΩ 1 ∧
      z₀ ∈ interior Ω ∧
      (∀ m : Fin 6, IsEquilateralTri (hexTri z₀ h m) h ∧ triSet (hexTri z₀ h m) ⊆ Ω) ∧
      (∀ z : ℝ × ℝ, helmholtzOp2D c u z = 0) ∧
      u z₀ ≠ 0 ∧
      0 < c * h ∧ c * h < 65 / 100 ∧
      (∀ α₂ : ℝ,
        ((∑ m : Fin 6,
          let Vm := hexTri z₀ h m
          let uLm : ℝ × ℝ → ℝ := fun z ↦
            u z₀ * triBarycentric Vm 0 z +
              u (hexNeighbor z₀ h m) * triBarycentric Vm 1 z +
              u (hexNeighbor z₀ h (m + 1)) * triBarycentric Vm 2 z
          let uBm : ℝ × ℝ → ℝ := fun z ↦
            (u z₀ + u (hexNeighbor z₀ h m) + u (hexNeighbor z₀ h (m + 1))) *
              α₂ * pyramidBubble2D Vm z
          ∫ z in triSet Vm,
            (dot2D (grad2D (fun w ↦ uLm w + uBm w) z) (grad2D (triBarycentric Vm 0) z) -
              c ^ 2 * (uLm z + uBm z) * triBarycentric Vm 0 z)) / h ^ 2) =
          hexStencil2D c h α₂ u z₀) ∧
      (|pollutionCoeffC1 c h (pseudoAdaptiveAlpha2 (54 / 10) c h)| < |pollutionCoeffC1 c h 0| ∧
        |pollutionCoeffC2 c h θ (pseudoAdaptiveAlpha2 (54 / 10) c h)| <
          |pollutionCoeffC2 c h θ 0|) ∧
      (pollutionCoeffC1 c h (fourthOrderAlpha2 c h) = 0 ∧
        |pollutionCoeffC2 c h θ (fourthOrderAlpha2 c h)| < |pollutionCoeffC2 c h θ 0|) := by
  dsimp only
  have hΩ := isEquilateralTri_stdEquilateralTri (0, 0) (zero_lt_one' ℝ)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz₀_val : triCentroid (stdEquilateralTri (0, 0) 1) = (1 / 2, Real.sqrt 3 / 6) :=
    stdEquilateralTri_centroid_val
  have hz₀_int : triCentroid (stdEquilateralTri (0, 0) 1) ∈
      interior (triSet (stdEquilateralTri (0, 0) 1)) := by
    rw [hz₀_val]
    exact stdEquilateralTri_zero_one_interior_mem (by positivity)
      (by nlinarith) (by nlinarith)
  have hpatch : ∀ m : Fin 6,
      IsEquilateralTri (hexTri (triCentroid (stdEquilateralTri (0, 0) 1)) (1 / 20) m) (1 / 20) ∧
        triSet (hexTri (triCentroid (stdEquilateralTri (0, 0) 1)) (1 / 20) m) ⊆
          triSet (stdEquilateralTri (0, 0) 1) := fun m ↦ by
    refine ⟨isEquilateralTri_hexTri _ (by norm_num) m, ?_⟩
    rw [hz₀_val]
    refine hexTri_sub_stdEquilateralTri_one (by norm_num) ?_ ?_ ?_ m
    · nlinarith
    · nlinarith
    · nlinarith
  have hφ : 10 * Real.cos (Real.pi / 3) * (triCentroid (stdEquilateralTri (0, 0) 1)).1 +
      10 * Real.sin (Real.pi / 3) * (triCentroid (stdEquilateralTri (0, 0) 1)).2 = 5 := by
    rw [hz₀_val, Real.cos_pi_div_three, Real.sin_pi_div_three]
    dsimp only
    calc 10 * (1 / 2) * (1 / 2) + 10 * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 6)
        = 5 / 2 + 5 * (Real.sqrt 3 ^ 2) / 6 := by ring
      _ = 5 := by rw [hsq3]; norm_num
  have hu_ne :
      planeWave2DCosSin 10 (Real.pi / 3) (triCentroid (stdEquilateralTri (0, 0) 1)) ≠ 0 := by
    rw [planeWave2DCosSin_def, hφ]
    have hlt1 : Real.pi < 5 := by linarith [Real.pi_le_four]
    have hlt2 : 5 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsin : Real.sin 5 < 0 := by
      have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : (5 - 2 * Real.pi) < 0)
        (by linarith : -Real.pi < 5 - 2 * Real.pi)
      rwa [Real.sin_sub_two_pi] at this
    exact hsin.ne
  refine ⟨hΩ, hz₀_int, hpatch, fun z ↦ helmholtzOp2D_planeWave2DCosSin 10 (Real.pi / 3) z,
    hu_ne, by norm_num, by norm_num, ?_,
    pollutionCoeffC_pseudoAdaptive_54_div_10_bounds (by norm_num) (by norm_num) (Real.pi / 3),
    pollutionCoeffC1_fourthOrder (by norm_num) (by norm_num),
    pollutionCoeffC2_fourthOrder_lt (by norm_num) (by norm_num) (Real.pi / 3)⟩
  intro α₂
  rw [hexStencil2D_def]
  exact hexPatch_integral_eq_hexStencilDiscrete (triCentroid (stdEquilateralTri (0, 0) 1))
    (by norm_num) 10 α₂ _ _

end Papers.arxiv_2011_11021
