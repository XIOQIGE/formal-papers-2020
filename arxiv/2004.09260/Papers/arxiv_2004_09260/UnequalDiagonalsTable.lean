module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.ClosedFormThirdOrder
public import Papers.arxiv_2004_09260.DegenerateModeClassification
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unequal-Diagonals Counterexample Table and Exact `ℚ(√3, i)` Geometry (`arXiv:2004.09260v3`)

This module constructs the unequal-diagonals cyclic table of Section 5.5, Proposition 5.8
(`wobbly28.tex`, lines 965–975) of Antoine Gournay, *Balancing non-rectangular tables*
(`arXiv:2004.09260v3`), locates its four feet as roots of
`G_{π/6}(θ) = 2 cos(2θ) - 2 cos(θ + π/6) + 1/2`, proves `d₁ < d₂` and `5 ∈ 𝒦`, and derives
exact `ℚ(√3, i)` formulas for its Fourier multipliers `m(k)` and polynomial reductions `e_E^j`
modulo `Q(z) = z⁴ - e^{iπ/6} z³ + (1/2) z² - e^{-iπ/6} z + 1`.

## Main declarations

* `Papers.arxiv_2004_09260.cexUnequalTable`
* `Papers.arxiv_2004_09260.cexUnequalTable_radius`
* `Papers.arxiv_2004_09260.cexUnequalTable_feet_zeros`
* `Papers.arxiv_2004_09260.cexUnequalTable_diag_ne`
* `Papers.arxiv_2004_09260.cexUnequalTable_five_mem_degenerateModes`
* `Papers.arxiv_2004_09260.cexUnequalTable_geom_bounds`
* `Papers.arxiv_2004_09260.cexUnequalTable_pow_rems`
* `Papers.arxiv_2004_09260.cexUnequalTable_modeMultiplier_vals`
* `Papers.arxiv_2004_09260.cexUnequalTable_xiPlus_xiMinus`
* `Papers.arxiv_2004_09260.cexUnequalTable_M2_bounds`
* `Papers.arxiv_2004_09260.cexUnequalTable_tiltCoeff_low_boxes`
-/

public section

namespace Papers.arxiv_2004_09260

/-! ### 1. Elementary Taylor Bounds for `cos` and `sin` on `[0, ∞)` -/

private theorem rot_re_eq (θ : ℝ) : (rot θ).re = Real.cos θ := by
  simp [rot_eq]

private theorem rot_im_eq (θ : ℝ) : (rot θ).im = Real.sin θ := by
  simp [rot_eq]

private theorem sqrt3_bounds_uneq :
    (1732050 : ℝ) / 1000000 < Real.sqrt 3 ∧ Real.sqrt 3 < (1732051 : ℝ) / 1000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hd : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hf x).deriv]
        exact hd x (le_of_lt (by simpa [interior_Ici] using hx)))
  exact h0.trans (hmono (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) hu hu)

private theorem trig_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 ≤ Real.cos u ∧
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) ∧
    (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ Real.sin u ∧
      Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Real.cos x := fun x _ ↦ sub_nonneg.mpr (Real.cos_le_one x)
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
      (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) (by simp) h1 hx
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t ↦ t - Real.sin t)
      (fun t ↦ by
        have h := (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
        convert h using 1; ring)
      (by simp) h2 hx
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (fun t ↦ by
        have h := (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
        convert h using 1; norm_num; ring)
      (by simp) h3 hx
  have h5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (fun t ↦ by
        have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        convert h using 1; norm_num; ring)
      (by simp) h4 hx
  have h6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t ↦ by
        have h := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
        convert h using 1; norm_num; ring)
      (by simp) h5 hx
  have h7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    fun x hx ↦
      nonneg_of_hasDerivAt_nonneg
        (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
        (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
        (fun t ↦ by
          have h := (Real.hasDerivAt_cos t).sub
            ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
          convert h using 1; norm_num; ring)
        (by simp) h6 hx
  have h8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    fun x hx ↦
      nonneg_of_hasDerivAt_nonneg
        (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
        (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
        (fun t ↦ by
          have h := (Real.hasDerivAt_sin t).sub
            ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
              ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
          convert h using 1; norm_num; ring)
        (by simp) h7 hx
  have h9 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (fun t ↦ by
        have h := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
        convert h using 1; norm_num; ring)
      (by simp) h8 hx
  have h10 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
    fun x hx ↦
      nonneg_of_hasDerivAt_nonneg
        (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
        (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
        (fun t ↦ by
          have h := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
            ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
          convert h using 1; norm_num; ring)
        (by simp) h9 hx
  have h11 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.cos x -
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) :=
    fun x hx ↦
      nonneg_of_hasDerivAt_nonneg
        (f := fun t ↦ Real.cos t -
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
        (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
        (fun t ↦ by
          have h := (Real.hasDerivAt_cos t).sub
            ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
              ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800))
          convert h using 1; norm_num; ring)
        (by simp) h10 hx
  exact ⟨⟨sub_nonneg.mp (h11 u hu), sub_nonneg.mp (h9 u hu)⟩,
    ⟨sub_nonneg.mp (h8 u hu), sub_nonneg.mp (h10 u hu)⟩⟩

private theorem half_angle_cos_sin {u cl cu sl su : ℝ}
    (hcl : cl ≤ Real.cos u) (hcu : Real.cos u ≤ cu) (hcl_nn : 0 ≤ cl)
    (hsl : sl ≤ Real.sin u) (hsu : Real.sin u ≤ su) (hsl_nn : 0 ≤ sl) :
    (2 * cl ^ 2 - 1 ≤ Real.cos (2 * u) ∧ Real.cos (2 * u) ≤ 2 * cu ^ 2 - 1) ∧
    (2 * sl * cl ≤ Real.sin (2 * u) ∧ Real.sin (2 * u) ≤ 2 * su * cu) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-! ### 2. Locating the Four Roots of `G_{π/6}` and Constructing `cexUnequalTable` -/

private theorem familyG_pi_div_six_eq (t : ℝ) :
    familyG (Real.pi / 6) t =
      4 * Real.cos t ^ 2 - Real.sqrt 3 * Real.cos t + Real.sin t - 3 / 2 := by
  rw [familyG_eq, Real.cos_two_mul, Real.cos_add,
    show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    Real.cos_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private theorem cos_sin_endpoint_bounds :
    ((93218 / 100000 ≤ Real.cos (-3704 / 10000) ∧ Real.cos (-3704 / 10000) ≤ 93219 / 100000) ∧
     (-36199 / 100000 ≤ Real.sin (-3704 / 10000) ∧ Real.sin (-3704 / 10000) ≤ -36198 / 100000)) ∧
    ((93236 / 100000 ≤ Real.cos (-3699 / 10000) ∧ Real.cos (-3699 / 10000) ≤ 93237 / 100000) ∧
     (-36153 / 100000 ≤ Real.sin (-3699 / 10000) ∧ Real.sin (-3699 / 10000) ≤ -36152 / 100000)) ∧
    ((71330 / 100000 ≤ Real.cos (7766 / 10000) ∧ Real.cos (7766 / 10000) ≤ 71331 / 100000) ∧
     (70085 / 100000 ≤ Real.sin (7766 / 10000) ∧ Real.sin (7766 / 10000) ≤ 70087 / 100000)) ∧
    ((71295 / 100000 ≤ Real.cos (7771 / 10000) ∧ Real.cos (7771 / 10000) ≤ 71296 / 100000) ∧
     (70121 / 100000 ≤ Real.sin (7771 / 10000) ∧ Real.sin (7771 / 10000) ≤ 70122 / 100000)) ∧
    ((-20416 / 100000 ≤ Real.cos (17764 / 10000) ∧ Real.cos (17764 / 10000) ≤ -20415 / 100000) ∧
     (97893 / 100000 ≤ Real.sin (17764 / 10000) ∧ Real.sin (17764 / 10000) ≤ 97894 / 100000)) ∧
    ((-20465 / 100000 ≤ Real.cos (17769 / 10000) ∧ Real.cos (17769 / 10000) ≤ -20464 / 100000) ∧
     (97883 / 100000 ≤ Real.sin (17769 / 10000) ∧ Real.sin (17769 / 10000) ≤ 97884 / 100000)) ∧
    ((-57517 / 100000 ≤ Real.cos (-21836 / 10000) ∧ Real.cos (-21836 / 10000) ≤ -57515 / 100000) ∧
     (-81805 / 100000 ≤ Real.sin (-21836 / 10000) ∧ Real.sin (-21836 / 10000) ≤ -81803 / 100000)) ∧
    ((-57476 / 100000 ≤ Real.cos (-21831 / 10000) ∧ Real.cos (-21831 / 10000) ≤ -57475 / 100000) ∧
     (-81833 / 100000 ≤ Real.sin (-21831 / 10000) ∧
       Real.sin (-21831 / 10000) ≤ -81832 / 100000)) := by
  have eval_pos : ∀ (u cLo cHi sLo sHi : ℝ), 0 ≤ u →
      0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 →
      0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 →
      cLo ≤ 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
        u ^ 10 / 3628800) ^ 2 - 1 →
      2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) ^ 2 - 1 ≤ cHi →
      sLo ≤ 2 * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) *
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) →
      2 * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) *
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) ≤ sHi →
      (cLo ≤ Real.cos (2 * u) ∧ Real.cos (2 * u) ≤ cHi) ∧
        (sLo ≤ Real.sin (2 * u) ∧ Real.sin (2 * u) ≤ sHi) := by
    intro u cLo cHi sLo sHi hu hcn hsn h1 h2 h3 h4
    obtain ⟨⟨hcl, hcu⟩, ⟨hsl, hsu⟩⟩ := trig_taylor_bounds hu
    obtain ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩ := half_angle_cos_sin hcl hcu hcn hsl hsu hsn
    exact ⟨⟨h1.trans hA, hB.trans h2⟩, ⟨h3.trans hC, hD.trans h4⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := eval_pos (1852 / 10000) (93218 / 100000) (93219 / 100000) (36198 / 100000)
      (36199 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (1852 / 10000) = 3704 / 10000 by norm_num] at h
    rw [show (-3704 : ℝ) / 10000 = -(3704 / 10000) by norm_num, Real.cos_neg, Real.sin_neg]
    exact ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  · have h := eval_pos (18495 / 100000) (93236 / 100000) (93237 / 100000) (36152 / 100000)
      (36153 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (18495 / 100000) = 3699 / 10000 by norm_num] at h
    rw [show (-3699 : ℝ) / 10000 = -(3699 / 10000) by norm_num, Real.cos_neg, Real.sin_neg]
    exact ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  · have h := eval_pos (3883 / 10000) (71330 / 100000) (71331 / 100000) (70085 / 100000)
      (70087 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (3883 / 10000) = 7766 / 10000 by norm_num] at h
  · have h := eval_pos (38855 / 100000) (71295 / 100000) (71296 / 100000) (70121 / 100000)
      (70122 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (38855 / 100000) = 7771 / 10000 by norm_num] at h
  · have h := eval_pos (8882 / 10000) (-20416 / 100000) (-20415 / 100000) (97893 / 100000)
      (97894 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (8882 / 10000) = 17764 / 10000 by norm_num] at h
  · have h := eval_pos (88845 / 100000) (-20465 / 100000) (-20464 / 100000) (97883 / 100000)
      (97884 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (88845 / 100000) = 17769 / 10000 by norm_num] at h
  · have h := eval_pos (10918 / 10000) (-57517 / 100000) (-57515 / 100000) (81803 / 100000)
      (81805 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (10918 / 10000) = 21836 / 10000 by norm_num] at h
    rw [show (-21836 : ℝ) / 10000 = -(21836 / 10000) by norm_num, Real.cos_neg, Real.sin_neg]
    exact ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  · have h := eval_pos (109155 / 100000) (-57476 / 100000) (-57475 / 100000) (81832 / 100000)
      (81833 / 100000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (109155 / 100000) = 21831 / 10000 by norm_num] at h
    rw [show (-21831 : ℝ) / 10000 = -(21831 / 10000) by norm_num, Real.cos_neg, Real.sin_neg]
    exact ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩

private theorem familyG_pi_div_six_continuous : Continuous (familyG (Real.pi / 6)) := by
  have h : familyG (Real.pi / 6) =
      fun t ↦ 2 * Real.cos (2 * t) - 2 * Real.cos (t + Real.pi / 6) +
        Real.cos (2 * (Real.pi / 6)) :=
    funext (familyG_eq _)
  rw [h]
  fun_prop

private theorem exists_root_in_Icc {a b : ℝ} (hab : a ≤ b)
    (hsign : (familyG (Real.pi / 6) a ≤ 0 ∧ 0 ≤ familyG (Real.pi / 6) b) ∨
      (0 ≤ familyG (Real.pi / 6) a ∧ familyG (Real.pi / 6) b ≤ 0)) :
    ∃ t ∈ Set.Icc a b, familyG (Real.pi / 6) t = 0 := by
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Icc hab familyG_pi_div_six_continuous.continuousOn ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab familyG_pi_div_six_continuous.continuousOn ⟨hb, ha⟩

private theorem exists_uneq_angles :
    (∃ t ∈ Set.Icc ((-3704 : ℝ) / 10000) (-3699 / 10000), familyG (Real.pi / 6) t = 0) ∧
    (∃ t ∈ Set.Icc ((7766 : ℝ) / 10000) (7771 / 10000), familyG (Real.pi / 6) t = 0) ∧
    (∃ t ∈ Set.Icc ((17764 : ℝ) / 10000) (17769 / 10000), familyG (Real.pi / 6) t = 0) ∧
    (∃ t ∈ Set.Icc ((-21836 : ℝ) / 10000) (-21831 / 10000), familyG (Real.pi / 6) t = 0) := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds_uneq
  obtain ⟨⟨hA1c, hA1s⟩, ⟨hA2c, hA2s⟩, ⟨hB1c, hB1s⟩, ⟨hB2c, hB2s⟩,
    ⟨hC1c, hC1s⟩, ⟨hC2c, hC2s⟩, ⟨hD1c, hD1s⟩, ⟨hD2c, hD2s⟩⟩ := cos_sin_endpoint_bounds
  refine ⟨exists_root_in_Icc (by norm_num) (Or.inl ⟨?_, ?_⟩),
    exists_root_in_Icc (by norm_num) (Or.inr ⟨?_, ?_⟩),
    exists_root_in_Icc (by norm_num) (Or.inl ⟨?_, ?_⟩),
    exists_root_in_Icc (by norm_num) (Or.inr ⟨?_, ?_⟩)⟩
  · rw [familyG_pi_div_six_eq]; nlinarith only [hA1c.1, hA1c.2, hA1s.2, hs3_lo]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hA2c.1, hA2c.2, hA2s.1, hs3_hi]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hB1c.1, hB1c.2, hB1s.1, hs3_hi]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hB2c.1, hB2c.2, hB2s.2, hs3_lo]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hC1c.1, hC1c.2, hC1s.2, hs3_hi]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hC2c.1, hC2c.2, hC2s.1, hs3_lo]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hD1c.1, hD1c.2, hD1s.1, hs3_lo]
  · rw [familyG_pi_div_six_eq]; nlinarith only [hD2c.1, hD2c.2, hD2s.2, hs3_hi]

private noncomputable def uneqThetaA : ℝ := Classical.choose exists_uneq_angles.1
private noncomputable def uneqThetaB : ℝ := Classical.choose exists_uneq_angles.2.1
private noncomputable def uneqThetaC : ℝ := Classical.choose exists_uneq_angles.2.2.1
private noncomputable def uneqThetaD : ℝ := Classical.choose exists_uneq_angles.2.2.2

private theorem uneqTheta_spec :
    (uneqThetaA ∈ Set.Icc ((-3704 : ℝ) / 10000) (-3699 / 10000) ∧
      familyG (Real.pi / 6) uneqThetaA = 0) ∧
    (uneqThetaB ∈ Set.Icc ((7766 : ℝ) / 10000) (7771 / 10000) ∧
      familyG (Real.pi / 6) uneqThetaB = 0) ∧
    (uneqThetaC ∈ Set.Icc ((17764 : ℝ) / 10000) (17769 / 10000) ∧
      familyG (Real.pi / 6) uneqThetaC = 0) ∧
    (uneqThetaD ∈ Set.Icc ((-21836 : ℝ) / 10000) (-21831 / 10000) ∧
      familyG (Real.pi / 6) uneqThetaD = 0) :=
  ⟨Classical.choose_spec exists_uneq_angles.1,
    Classical.choose_spec exists_uneq_angles.2.1,
    Classical.choose_spec exists_uneq_angles.2.2.1,
    Classical.choose_spec exists_uneq_angles.2.2.2⟩

private theorem uneq_cos_sin_boxes :
    ((93218 / 100000 ≤ Real.cos uneqThetaA ∧ Real.cos uneqThetaA ≤ 93237 / 100000) ∧
     (-36199 / 100000 ≤ Real.sin uneqThetaA ∧ Real.sin uneqThetaA ≤ -36152 / 100000)) ∧
    ((71295 / 100000 ≤ Real.cos uneqThetaB ∧ Real.cos uneqThetaB ≤ 71331 / 100000) ∧
     (70085 / 100000 ≤ Real.sin uneqThetaB ∧ Real.sin uneqThetaB ≤ 70122 / 100000)) ∧
    ((-20465 / 100000 ≤ Real.cos uneqThetaC ∧ Real.cos uneqThetaC ≤ -20415 / 100000) ∧
     (97883 / 100000 ≤ Real.sin uneqThetaC ∧ Real.sin uneqThetaC ≤ 97894 / 100000)) ∧
    ((-57517 / 100000 ≤ Real.cos uneqThetaD ∧ Real.cos uneqThetaD ≤ -57475 / 100000) ∧
     (-81833 / 100000 ≤ Real.sin uneqThetaD ∧ Real.sin uneqThetaD ≤ -81803 / 100000)) := by
  obtain ⟨⟨hA1c, hA1s⟩, ⟨hA2c, hA2s⟩, ⟨hB1c, hB1s⟩, ⟨hB2c, hB2s⟩,
    ⟨hC1c, hC1s⟩, ⟨hC2c, hC2s⟩, ⟨hD1c, hD1s⟩, ⟨hD2c, hD2s⟩⟩ := cos_sin_endpoint_bounds
  obtain ⟨⟨hA, _⟩, ⟨hB, _⟩, ⟨hC, _⟩, ⟨hD, _⟩⟩ := uneqTheta_spec
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < (63 : ℝ) / 20 := by
    have h := Real.pi_lt_d2; norm_num at h; exact h
  have hcos_anti : AntitoneOn Real.cos (Set.Icc 0 Real.pi) := Real.strictAntiOn_cos.antitoneOn
  have hsin_mono : MonotoneOn Real.sin (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.strictMonoOn_sin.monotoneOn
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · have h1 := hcos_anti ⟨by linarith only [hA.2], by linarith only [hA.1, hpi_lo]⟩
      ⟨by norm_num, by linarith only [hpi_lo]⟩
      (by linarith only [hA.1] : -uneqThetaA ≤ 3704 / 10000)
    rw [Real.cos_neg, ← Real.cos_neg (3704 / 10000),
      show -(3704 / 10000 : ℝ) = -3704 / 10000 by norm_num] at h1
    exact hA1c.1.trans h1
  · have h1 := hcos_anti ⟨by norm_num, by linarith only [hpi_lo]⟩
      ⟨by linarith only [hA.2], by linarith only [hA.1, hpi_lo]⟩
      (by linarith only [hA.2] : 3699 / 10000 ≤ -uneqThetaA)
    rw [Real.cos_neg, ← Real.cos_neg (3699 / 10000),
      show -(3699 / 10000 : ℝ) = -3699 / 10000 by norm_num] at h1
    exact h1.trans hA2c.2
  · exact hA1s.1.trans (hsin_mono ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩
      ⟨by linarith only [hA.1, hpi_lo], by linarith only [hA.2, hpi_lo]⟩ hA.1)
  · exact (hsin_mono ⟨by linarith only [hA.1, hpi_lo], by linarith only [hA.2, hpi_lo]⟩
      ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩ hA.2).trans hA2s.2
  · exact hB2c.1.trans (hcos_anti ⟨by linarith only [hB.1], by linarith only [hB.2, hpi_lo]⟩
      ⟨by norm_num, by linarith only [hpi_lo]⟩ hB.2)
  · exact (hcos_anti ⟨by norm_num, by linarith only [hpi_lo]⟩
      ⟨by linarith only [hB.1], by linarith only [hB.2, hpi_lo]⟩ hB.1).trans hB1c.2
  · exact hB1s.1.trans (hsin_mono ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩
      ⟨by linarith only [hB.1, hpi_lo], by linarith only [hB.2, hpi_lo]⟩ hB.1)
  · exact (hsin_mono ⟨by linarith only [hB.1, hpi_lo], by linarith only [hB.2, hpi_lo]⟩
      ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩ hB.2).trans hB2s.2
  · exact hC2c.1.trans (hcos_anti ⟨by linarith only [hC.1], by linarith only [hC.2, hpi_lo]⟩
      ⟨by norm_num, by linarith only [hpi_lo]⟩ hC.2)
  · exact (hcos_anti ⟨by norm_num, by linarith only [hpi_lo]⟩
      ⟨by linarith only [hC.1], by linarith only [hC.2, hpi_lo]⟩ hC.1).trans hC1c.2
  · have h1 := hsin_mono ⟨by linarith only [hpi_lo, hpi_hi], by linarith only [hpi_lo, hpi_hi]⟩
      ⟨by linarith only [hC.2, hpi_lo, hpi_hi], by linarith only [hC.1, hpi_lo, hpi_hi]⟩
      (by linarith only [hC.2] : Real.pi - 17769 / 10000 ≤ Real.pi - uneqThetaC)
    rw [Real.sin_pi_sub, Real.sin_pi_sub] at h1
    exact hC2s.1.trans h1
  · have h1 := hsin_mono
      ⟨by linarith only [hC.2, hpi_lo, hpi_hi], by linarith only [hC.1, hpi_lo, hpi_hi]⟩
      ⟨by linarith only [hpi_lo, hpi_hi], by linarith only [hpi_lo, hpi_hi]⟩
      (by linarith only [hC.1] : Real.pi - uneqThetaC ≤ Real.pi - 17764 / 10000)
    rw [Real.sin_pi_sub, Real.sin_pi_sub] at h1
    exact h1.trans hC1s.2
  · have h1 := hcos_anti ⟨by linarith only [hD.2], by linarith only [hD.1, hpi_lo]⟩
      ⟨by norm_num, by linarith only [hpi_lo]⟩
      (by linarith only [hD.1] : -uneqThetaD ≤ 21836 / 10000)
    rw [Real.cos_neg, ← Real.cos_neg (21836 / 10000),
      show -(21836 / 10000 : ℝ) = -21836 / 10000 by norm_num] at h1
    exact hD1c.1.trans h1
  · have h1 := hcos_anti ⟨by norm_num, by linarith only [hpi_lo]⟩
      ⟨by linarith only [hD.2], by linarith only [hD.1, hpi_lo]⟩
      (by linarith only [hD.2] : 21831 / 10000 ≤ -uneqThetaD)
    rw [Real.cos_neg, ← Real.cos_neg (21831 / 10000),
      show -(21831 / 10000 : ℝ) = -21831 / 10000 by norm_num] at h1
    exact h1.trans hD2c.2
  · have h1 := hsin_mono
      ⟨by linarith only [hD.1, hpi_lo, hpi_hi], by linarith only [hD.2, hpi_lo, hpi_hi]⟩
      ⟨by linarith only [hpi_lo, hpi_hi], by linarith only [hpi_lo, hpi_hi]⟩
      (by linarith only [hD.2] : Real.pi - (-uneqThetaD) ≤ Real.pi - 21831 / 10000)
    rw [Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_neg] at h1
    have h2 : Real.sin (-21831 / 10000 : ℝ) = -Real.sin (21831 / 10000) := by
      rw [show (-21831 / 10000 : ℝ) = -(21831 / 10000) by norm_num, Real.sin_neg]
    linarith only [hD2s.1, h1, h2]
  · have h1 := hsin_mono ⟨by linarith only [hpi_lo, hpi_hi], by linarith only [hpi_lo, hpi_hi]⟩
      ⟨by linarith only [hD.1, hpi_lo, hpi_hi], by linarith only [hD.2, hpi_lo, hpi_hi]⟩
      (by linarith only [hD.1] : Real.pi - 21836 / 10000 ≤ Real.pi - (-uneqThetaD))
    rw [Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_neg] at h1
    have h2 : Real.sin (-21836 / 10000 : ℝ) = -Real.sin (21836 / 10000) := by
      rw [show (-21836 / 10000 : ℝ) = -(21836 / 10000) by norm_num, Real.sin_neg]
    linarith only [hD1s.2, h1, h2]

private noncomputable def uneqFoot : TableLeg → ℂ
  | .A => rot uneqThetaA
  | .B => rot uneqThetaB
  | .C => rot uneqThetaC
  | .D => rot uneqThetaD

private noncomputable def uneqDelta : ℝ :=
  (star (uneqFoot .A - uneqFoot .C) * (uneqFoot .B - uneqFoot .D)).im

private noncomputable def uneqTau : ℝ :=
  (star (uneqFoot .D - uneqFoot .C) * (uneqFoot .B - uneqFoot .D)).im / uneqDelta

private noncomputable def uneqMu : ℝ :=
  (star (uneqFoot .A - uneqFoot .C) * (uneqFoot .C - uneqFoot .D)).im / uneqDelta

private theorem uneq_diag_weights_bounds :
    ((113633 / 100000 ≤ (uneqFoot .A - uneqFoot .C).re ∧
      (uneqFoot .A - uneqFoot .C).re ≤ 113702 / 100000) ∧
     (-134093 / 100000 ≤ (uneqFoot .A - uneqFoot .C).im ∧
      (uneqFoot .A - uneqFoot .C).im ≤ -134035 / 100000)) ∧
    ((128770 / 100000 ≤ (uneqFoot .B - uneqFoot .D).re ∧
      (uneqFoot .B - uneqFoot .D).re ≤ 128848 / 100000) ∧
     (151888 / 100000 ≤ (uneqFoot .B - uneqFoot .D).im ∧
      (uneqFoot .B - uneqFoot .D).im ≤ 151955 / 100000)) ∧
    (34519 / 10000 ≤ uneqDelta ∧ uneqDelta ≤ 34556 / 10000) ∧
    (5064 / 10000 ≤ uneqTau ∧ uneqTau ≤ 5081 / 10000) ∧
    (7344 / 10000 ≤ uneqMu ∧ uneqMu ≤ 7362 / 10000) := by
  obtain ⟨⟨hcA, hsA⟩, ⟨hcB, hsB⟩, ⟨hcC, hsC⟩, ⟨hcD, hsD⟩⟩ := uneq_cos_sin_boxes
  have hD1r : (uneqFoot .A - uneqFoot .C).re = Real.cos uneqThetaA - Real.cos uneqThetaC := by
    simp [uneqFoot, rot_re_eq]
  have hD1i : (uneqFoot .A - uneqFoot .C).im = Real.sin uneqThetaA - Real.sin uneqThetaC := by
    simp [uneqFoot, rot_im_eq]
  have hD2r : (uneqFoot .B - uneqFoot .D).re = Real.cos uneqThetaB - Real.cos uneqThetaD := by
    simp [uneqFoot, rot_re_eq]
  have hD2i : (uneqFoot .B - uneqFoot .D).im = Real.sin uneqThetaB - Real.sin uneqThetaD := by
    simp [uneqFoot, rot_im_eq]
  have hD1 : (113633 / 100000 ≤ (uneqFoot .A - uneqFoot .C).re ∧
      (uneqFoot .A - uneqFoot .C).re ≤ 113702 / 100000) ∧
      (-134093 / 100000 ≤ (uneqFoot .A - uneqFoot .C).im ∧
      (uneqFoot .A - uneqFoot .C).im ≤ -134035 / 100000) := by
    rw [hD1r, hD1i]
    exact ⟨⟨by linarith [hcA.1, hcC.2], by linarith [hcA.2, hcC.1]⟩,
      ⟨by linarith [hsA.1, hsC.2], by linarith [hsA.2, hsC.1]⟩⟩
  have hD2 : (128770 / 100000 ≤ (uneqFoot .B - uneqFoot .D).re ∧
      (uneqFoot .B - uneqFoot .D).re ≤ 128848 / 100000) ∧
      (151888 / 100000 ≤ (uneqFoot .B - uneqFoot .D).im ∧
      (uneqFoot .B - uneqFoot .D).im ≤ 151955 / 100000) := by
    rw [hD2r, hD2i]
    exact ⟨⟨by linarith [hcB.1, hcD.2], by linarith [hcB.2, hcD.1]⟩,
      ⟨by linarith [hsB.1, hsD.2], by linarith [hsB.2, hsD.1]⟩⟩
  have hDel_eq : uneqDelta = (uneqFoot .A - uneqFoot .C).re * (uneqFoot .B - uneqFoot .D).im -
      (uneqFoot .A - uneqFoot .C).im * (uneqFoot .B - uneqFoot .D).re := by
    simp [uneqDelta, Complex.mul_im]; ring
  have hDel : 34519 / 10000 ≤ uneqDelta ∧ uneqDelta ≤ 34556 / 10000 := by
    rw [hDel_eq]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2]
  have hDel_pos : 0 < uneqDelta := by linarith only [hDel.1]
  have hDCr : (uneqFoot .D - uneqFoot .C).re = Real.cos uneqThetaD - Real.cos uneqThetaC := by
    simp [uneqFoot, rot_re_eq]
  have hDCi : (uneqFoot .D - uneqFoot .C).im = Real.sin uneqThetaD - Real.sin uneqThetaC := by
    simp [uneqFoot, rot_im_eq]
  have hDC : (-37102 / 100000 ≤ (uneqFoot .D - uneqFoot .C).re ∧
      (uneqFoot .D - uneqFoot .C).re ≤ -37010 / 100000) ∧
      (-179727 / 100000 ≤ (uneqFoot .D - uneqFoot .C).im ∧
      (uneqFoot .D - uneqFoot .C).im ≤ -179686 / 100000) := by
    rw [hDCr, hDCi]
    exact ⟨⟨by linarith [hcD.1, hcC.2], by linarith [hcD.2, hcC.1]⟩,
      ⟨by linarith [hsD.1, hsC.2], by linarith [hsD.2, hsC.1]⟩⟩
  have htau_num : 17500 / 10000 ≤
      (star (uneqFoot .D - uneqFoot .C) * (uneqFoot .B - uneqFoot .D)).im ∧
      (star (uneqFoot .D - uneqFoot .C) * (uneqFoot .B - uneqFoot .D)).im ≤ 17537 / 10000 := by
    have heq : (star (uneqFoot .D - uneqFoot .C) * (uneqFoot .B - uneqFoot .D)).im =
        (uneqFoot .D - uneqFoot .C).re * (uneqFoot .B - uneqFoot .D).im -
        (uneqFoot .D - uneqFoot .C).im * (uneqFoot .B - uneqFoot .D).re := by
      simp [Complex.mul_im]; ring
    rw [heq]
    constructor <;> nlinarith only [hDC.1.1, hDC.1.2, hDC.2.1, hDC.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2]
  have hmu_num : 25378 / 10000 ≤
      (star (uneqFoot .A - uneqFoot .C) * (uneqFoot .C - uneqFoot .D)).im ∧
      (star (uneqFoot .A - uneqFoot .C) * (uneqFoot .C - uneqFoot .D)).im ≤ 25411 / 10000 := by
    have heq : (star (uneqFoot .A - uneqFoot .C) * (uneqFoot .C - uneqFoot .D)).im =
        (uneqFoot .A - uneqFoot .C).re * (-(uneqFoot .D - uneqFoot .C).im) -
        (uneqFoot .A - uneqFoot .C).im * (-(uneqFoot .D - uneqFoot .C).re) := by
      simp [Complex.mul_im]; ring
    rw [heq]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hDC.1.1, hDC.1.2, hDC.2.1, hDC.2.2]
  have htau : 5064 / 10000 ≤ uneqTau ∧ uneqTau ≤ 5081 / 10000 := by
    rw [uneqTau, le_div_iff₀ hDel_pos, div_le_iff₀ hDel_pos]
    constructor <;> nlinarith only [htau_num.1, htau_num.2, hDel.1, hDel.2]
  have hmu : 7344 / 10000 ≤ uneqMu ∧ uneqMu ≤ 7362 / 10000 := by
    rw [uneqMu, le_div_iff₀ hDel_pos, div_le_iff₀ hDel_pos]
    constructor <;> nlinarith only [hmu_num.1, hmu_num.2, hDel.1, hDel.2]
  exact ⟨hD1, hD2, hDel, htau, hmu⟩

/-- The cyclic table with unequal diagonals of Proposition 5.8 (`wobbly28.tex`, lines 965–966):
unit circumradius `r = 1` and four feet at the zeros of `G_{π/6}(θ)`. -/
noncomputable def cexUnequalTable : RigidTable where
  radius := 1
  radius_pos := zero_lt_one
  foot := uneqFoot
  norm_foot := fun E ↦ by cases E <;> simp [uneqFoot]
  foot_injective := by
    obtain ⟨⟨hcA, hsA⟩, ⟨hcB, hsB⟩, ⟨hcC, hsC⟩, ⟨hcD, hsD⟩⟩ := uneq_cos_sin_boxes
    intro E₁ E₂ h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    cases E₁ <;> cases E₂ <;> try rfl
    all_goals simp only [uneqFoot, rot_re_eq, rot_im_eq] at hre him
    all_goals linarith
  τ := uneqTau
  hτ := by
    obtain ⟨_, _, _, htau, _⟩ := uneq_diag_weights_bounds
    exact ⟨by linarith only [htau.1], by linarith only [htau.2]⟩
  μ := uneqMu
  hμ := by
    obtain ⟨_, _, _, _, hmu⟩ := uneq_diag_weights_bounds
    exact ⟨by linarith only [hmu.1], by linarith only [hmu.2]⟩
  diag_inter := by
    obtain ⟨_, _, hDel, _, _⟩ := uneq_diag_weights_bounds
    have hDel_ne : uneqDelta ≠ 0 := by linarith only [hDel.1]
    set D₁ := uneqFoot .A - uneqFoot .C
    set D₂ := uneqFoot .B - uneqFoot .D
    set R := uneqFoot .D - uneqFoot .C
    have h1 : (star R * D₂).im = R.re * D₂.im - R.im * D₂.re := by
      simp [Complex.mul_im]; ring
    have h2 : (star D₁ * (uneqFoot .C - uneqFoot .D)).im = -(D₁.re * R.im - D₁.im * R.re) := by
      simp [R, Complex.mul_im]; ring
    have h3 : uneqDelta = D₁.re * D₂.im - D₁.im * D₂.re := by
      simp [uneqDelta, D₁, D₂, Complex.mul_im]; ring
    have hlin : uneqTau • D₁ - uneqMu • D₂ = R := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [uneqTau, uneqMu]
        change (star R * D₂).im / uneqDelta * D₁.re -
          (star D₁ * (uneqFoot .C - uneqFoot .D)).im / uneqDelta * D₂.re = R.re
        rw [h1, h2]
        field_simp [hDel_ne]
        linear_combination -R.re * h3
      · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [uneqTau, uneqMu]
        change (star R * D₂).im / uneqDelta * D₁.im -
          (star D₁ * (uneqFoot .C - uneqFoot .D)).im / uneqDelta * D₂.im = R.im
        rw [h1, h2]
        field_simp [hDel_ne]
        linear_combination -R.im * h3
    have heq : uneqTau • uneqFoot .A + (1 - uneqTau) • uneqFoot .C -
        (uneqMu • uneqFoot .B + (1 - uneqMu) • uneqFoot .D) =
        (uneqTau • D₁ - uneqMu • D₂) - R := by
      simp only [D₁, D₂, R, smul_sub, sub_smul, one_smul]; abel
    exact sub_eq_zero.mp (by rw [heq, hlin, sub_self])

theorem cexUnequalTable_radius : cexUnequalTable.radius = 1 := by
  simp [cexUnequalTable]

theorem cexUnequalTable_feet_zeros (E : TableLeg) :
    ∃ θ : ℝ, cexUnequalTable.foot E = rot θ ∧ familyG (Real.pi / 6) θ = 0 := by
  obtain ⟨hA, hB, hC, hD⟩ := uneqTheta_spec
  cases E
  · exact ⟨uneqThetaA, rfl, hA.2⟩
  · exact ⟨uneqThetaB, rfl, hB.2⟩
  · exact ⟨uneqThetaC, rfl, hC.2⟩
  · exact ⟨uneqThetaD, rfl, hD.2⟩

/-- Geometric bounds on `diag1`, `diag2`, `dMin`, and `K` for `cexUnequalTable`. -/
theorem cexUnequalTable_geom_bounds :
    (17572 / 10000 ≤ cexUnequalTable.diag1 ∧ cexUnequalTable.diag1 ≤ 17581 / 10000) ∧
    (19912 / 10000 ≤ cexUnequalTable.diag2 ∧ cexUnequalTable.diag2 ≤ 19923 / 10000) ∧
    1757 / 1000 ≤ cexUnequalTable.dMin ∧
    cexUnequalTable.K ≤ 1547 / 1000 := by
  obtain ⟨hD1, hD2, _, _, _⟩ := uneq_diag_weights_bounds
  have hd1_sq : cexUnequalTable.diag1 ^ 2 =
      (uneqFoot .A - uneqFoot .C).re ^ 2 + (uneqFoot .A - uneqFoot .C).im ^ 2 := by
    rw [RigidTable.diag1_eq, complex_norm_sq_eq]; rfl
  have hd2_sq : cexUnequalTable.diag2 ^ 2 =
      (uneqFoot .B - uneqFoot .D).re ^ 2 + (uneqFoot .B - uneqFoot .D).im ^ 2 := by
    rw [RigidTable.diag2_eq, complex_norm_sq_eq]; rfl
  have hd1 : 17572 / 10000 ≤ cexUnequalTable.diag1 ∧ cexUnequalTable.diag1 ≤ 17581 / 10000 := by
    have hnn := cexUnequalTable.diag1_pos.le
    constructor <;> nlinarith only [hd1_sq, hnn, hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2]
  have hd2 : 19912 / 10000 ≤ cexUnequalTable.diag2 ∧ cexUnequalTable.diag2 ≤ 19923 / 10000 := by
    have hnn := cexUnequalTable.diag2_pos.le
    constructor <;> nlinarith only [hd2_sq, hnn, hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2]
  have hdMin : 1757 / 1000 ≤ cexUnequalTable.dMin :=
    le_min (by linarith only [hd1.1]) (by linarith only [hd2.1])
  have hK : cexUnequalTable.K ≤ 1547 / 1000 := by
    have hinner : |inner ℝ (uneqFoot .A - uneqFoot .C) (uneqFoot .B - uneqFoot .D)| ≤
        5744 / 10000 := by
      rw [complex_inner_eq, abs_le]
      constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
        hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2]
    have hcos_eq : Real.cos cexUnequalTable.diagAngle =
        |inner ℝ (uneqFoot .A - uneqFoot .C) (uneqFoot .B - uneqFoot .D)| /
          (cexUnequalTable.diag1 * cexUnequalTable.diag2) := by
      rw [cexUnequalTable.cos_diagAngle, RigidTable.diagDir1_eq, RigidTable.diagDir2_eq,
        real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr cexUnequalTable.diag1_pos),
        abs_of_pos (inv_pos.mpr cexUnequalTable.diag2_pos)]
      have hfoot_eq :
          |inner ℝ (cexUnequalTable.foot .A - cexUnequalTable.foot .C)
              (cexUnequalTable.foot .B - cexUnequalTable.foot .D)| =
          |inner ℝ (uneqFoot .A - uneqFoot .C) (uneqFoot .B - uneqFoot .D)| := rfl
      rw [hfoot_eq]
      field_simp [cexUnequalTable.diag1_pos.ne', cexUnequalTable.diag2_pos.ne']
    have hprod_ge : (34989 / 10000 : ℝ) ≤ cexUnequalTable.diag1 * cexUnequalTable.diag2 := by
      nlinarith only [hd1.1, hd2.1]
    have hcos_le : Real.cos cexUnequalTable.diagAngle ≤ 1642 / 10000 := by
      rw [hcos_eq, div_le_iff₀ (mul_pos cexUnequalTable.diag1_pos cexUnequalTable.diag2_pos)]
      linarith only [hinner, hprod_ge]
    have hsin2 : Real.sin (cexUnequalTable.diagAngle / 2) ^ 2 =
        (1 - Real.cos cexUnequalTable.diagAngle) / 2 := by
      have h := Real.cos_two_mul' (cexUnequalTable.diagAngle / 2)
      have h2 : 2 * (cexUnequalTable.diagAngle / 2) = cexUnequalTable.diagAngle := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (cexUnequalTable.diagAngle / 2)
      linarith
    have hsin2_ge : (4179 / 10000 : ℝ) ≤ Real.sin (cexUnequalTable.diagAngle / 2) ^ 2 := by
      linarith only [hsin2, hcos_le]
    have hKsq : cexUnequalTable.K ^ 2 = 1 / Real.sin (cexUnequalTable.diagAngle / 2) ^ 2 := by
      rw [RigidTable.K_eq, one_div, inv_pow, one_div]
    have hKsq_le : cexUnequalTable.K ^ 2 ≤ (1547 / 1000) ^ 2 := by
      rw [hKsq, div_le_iff₀ (by linarith only [hsin2_ge])]
      nlinarith only [hsin2_ge]
    nlinarith only [hKsq_le, cexUnequalTable.K_pos.le]
  exact ⟨hd1, hd2, hdMin, hK⟩

/-- The two diagonals of `cexUnequalTable` have different lengths (`d₁ < d₂`). -/
theorem cexUnequalTable_diag_ne : cexUnequalTable.diag1 ≠ cexUnequalTable.diag2 := by
  obtain ⟨hd1, hd2, _, _⟩ := cexUnequalTable_geom_bounds
  linarith only [hd1.2, hd2.1]

/-! ### 3. Exact `ℚ(√3, i)` Arithmetic, Polynomial Reduction, and Multipliers -/

/-- Element `(a + b √3) + (c + d √3) i` of `ℚ(√3, i) ⊂ ℂ`. -/
@[expose]
noncomputable def qNum3 (a b c d : ℝ) : ℂ :=
  ⟨a + b * Real.sqrt 3, c + d * Real.sqrt 3⟩

theorem qNum3_add (a b c d a' b' c' d' : ℝ) :
    qNum3 a b c d + qNum3 a' b' c' d' = qNum3 (a + a') (b + b') (c + c') (d + d') := by
  apply Complex.ext <;> simp [qNum3] <;> ring

theorem qNum3_sub (a b c d a' b' c' d' : ℝ) :
    qNum3 a b c d - qNum3 a' b' c' d' = qNum3 (a - a') (b - b') (c - c') (d - d') := by
  apply Complex.ext <;> simp [qNum3] <;> ring

theorem qNum3_neg (a b c d : ℝ) :
    -qNum3 a b c d = qNum3 (-a) (-b) (-c) (-d) := by
  apply Complex.ext <;> simp [qNum3] <;> ring

theorem qNum3_star (a b c d : ℝ) :
    star (qNum3 a b c d) = qNum3 a b (-c) (-d) := by
  apply Complex.ext <;> simp [qNum3]; ring

theorem qNum3_mul (a b c d a' b' c' d' : ℝ) :
    qNum3 a b c d * qNum3 a' b' c' d' =
      qNum3 (a * a' + 3 * b * b' - c * c' - 3 * d * d')
            (a * b' + b * a' - c * d' - d * c')
            (a * c' + 3 * b * d' + c * a' + 3 * d * b')
            (a * d' + b * c' + c * b' + d * a') := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [qNum3, Complex.mul_re]
    linear_combination (b * b' - d * d') * hsq3
  · simp only [qNum3, Complex.mul_im]
    linear_combination (b * d' + d * b') * hsq3

theorem rot_pi_div_six_eq_qNum3 :
    rot (Real.pi / 6) = qNum3 0 (1 / 2) (1 / 2) 0 := by
  apply Complex.ext <;>
    simp [rot_re_eq, rot_im_eq, qNum3, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private theorem uneqFoot_pow_four (E : TableLeg) :
    cexUnequalTable.unitFoot E ^ 4 =
      qNum3 (-1) 0 0 0 + qNum3 0 (1 / 2) (-1 / 2) 0 * cexUnequalTable.unitFoot E +
      qNum3 (-1 / 2) 0 0 0 * cexUnequalTable.unitFoot E ^ 2 +
      qNum3 0 (1 / 2) (1 / 2) 0 * cexUnequalTable.unitFoot E ^ 3 := by
  have huf : cexUnequalTable.unitFoot E = cexUnequalTable.foot E := by
    rw [cexUnequalTable.foot_eq_radius_smul_unitFoot E, cexUnequalTable_radius, one_smul]
  rw [huf]
  obtain ⟨θ, hrot, hG⟩ := cexUnequalTable_feet_zeros E
  rw [hrot]
  set z := rot θ
  have h2t : rot (2 * θ) = z ^ 2 := by rw [sq, ← rot_add]; congr 1; ring
  have h2t_inv : rot (-(2 * θ)) * z ^ 2 = 1 := by
    rw [← h2t, ← rot_add, neg_add_cancel, rot_zero]
  have hQ_eq : rot (-(2 * θ)) * (z ^ 4 - qNum3 0 (1 / 2) (1 / 2) 0 * z ^ 3 +
      qNum3 (1 / 2) 0 0 0 * z ^ 2 - qNum3 0 (1 / 2) (-1 / 2) 0 * z + 1) =
      (familyG (Real.pi / 6) θ : ℂ) := by
    have hs1 : qNum3 0 (1 / 2) (1 / 2) 0 = rot (Real.pi / 6) := rot_pi_div_six_eq_qNum3.symm
    have hs3 : qNum3 0 (1 / 2) (-1 / 2) 0 = rot (-(Real.pi / 6)) := by
      rw [rot_neg, rot_pi_div_six_eq_qNum3, qNum3_star]; norm_num
    have hhalf : qNum3 (1 / 2) 0 0 0 = ((1 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [qNum3]
    rw [hs1, hs3, hhalf]
    have hz4 : rot (-(2 * θ)) * z ^ 4 = rot (2 * θ) := by
      rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring, ← mul_assoc, h2t_inv, one_mul, h2t]
    have hz3 : rot (-(2 * θ)) * (rot (Real.pi / 6) * z ^ 3) = rot (θ + Real.pi / 6) := by
      rw [show z ^ 3 = z ^ 2 * z by ring,
        show rot (-(2 * θ)) * (rot (Real.pi / 6) * (z ^ 2 * z)) =
          (rot (-(2 * θ)) * z ^ 2) * (z * rot (Real.pi / 6)) by ring,
        h2t_inv, one_mul, ← rot_add]
    have hz2 : rot (-(2 * θ)) * (((1 / 2 : ℝ) : ℂ) * z ^ 2) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show rot (-(2 * θ)) * (((1 / 2 : ℝ) : ℂ) * z ^ 2) =
        ((1 / 2 : ℝ) : ℂ) * (rot (-(2 * θ)) * z ^ 2) by ring, h2t_inv, mul_one]
    have hz1 : rot (-(2 * θ)) * (rot (-(Real.pi / 6)) * z) = rot (-(θ + Real.pi / 6)) := by
      have h1 : rot (-(2 * θ)) * z = rot (-θ) := by
        rw [show z = rot θ from rfl, ← rot_add]; congr 1; ring
      rw [show rot (-(2 * θ)) * (rot (-(Real.pi / 6)) * z) =
        rot (-(Real.pi / 6)) * (rot (-(2 * θ)) * z) by ring, h1, ← rot_add]
      congr 1; ring
    have hexp : rot (-(2 * θ)) * (z ^ 4 - rot (Real.pi / 6) * z ^ 3 +
        ((1 / 2 : ℝ) : ℂ) * z ^ 2 - rot (-(Real.pi / 6)) * z + 1) =
        (rot (2 * θ) + rot (-(2 * θ))) -
          (rot (θ + Real.pi / 6) + rot (-(θ + Real.pi / 6))) + ((1 / 2 : ℝ) : ℂ) := by
      calc
        rot (-(2 * θ)) * (z ^ 4 - rot (Real.pi / 6) * z ^ 3 +
            ((1 / 2 : ℝ) : ℂ) * z ^ 2 - rot (-(Real.pi / 6)) * z + 1)
          = rot (-(2 * θ)) * z ^ 4 - rot (-(2 * θ)) * (rot (Real.pi / 6) * z ^ 3) +
              rot (-(2 * θ)) * (((1 / 2 : ℝ) : ℂ) * z ^ 2) -
              rot (-(2 * θ)) * (rot (-(Real.pi / 6)) * z) + rot (-(2 * θ)) := by ring
        _ = rot (2 * θ) - rot (θ + Real.pi / 6) + ((1 / 2 : ℝ) : ℂ) -
              rot (-(θ + Real.pi / 6)) + rot (-(2 * θ)) := by rw [hz4, hz3, hz2, hz1]
        _ = _ := by ring
    rw [hexp]
    have hcos_pair : ∀ x : ℝ, rot x + rot (-x) = ((2 * Real.cos x : ℝ) : ℂ) := fun x ↦ by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          rot_re_eq, rot_im_eq, Real.cos_neg, Real.sin_neg] <;> ring
    rw [hcos_pair (2 * θ), hcos_pair (θ + Real.pi / 6)]
    apply Complex.ext <;>
      simp [familyG_eq, show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  rw [hG, Complex.ofReal_zero] at hQ_eq
  have hQ0 : z ^ 4 - qNum3 0 (1 / 2) (1 / 2) 0 * z ^ 3 +
      qNum3 (1 / 2) 0 0 0 * z ^ 2 - qNum3 0 (1 / 2) (-1 / 2) 0 * z + 1 = 0 :=
    (mul_eq_zero.mp hQ_eq).resolve_left (by simp [rot_eq])
  have h1 : qNum3 (-1) 0 0 0 = (-1 : ℂ) := by apply Complex.ext <;> simp [qNum3]
  have h2 : qNum3 (-1 / 2) 0 0 0 = -qNum3 (1 / 2) 0 0 0 := by rw [qNum3_neg]; norm_num
  rw [h1, h2]
  linear_combination hQ0

private theorem mul_z_step {z c₀ c₁ c₂ c₃ : ℂ}
    (hz : z ^ 4 = qNum3 (-1) 0 0 0 + qNum3 0 (1 / 2) (-1 / 2) 0 * z +
      qNum3 (-1 / 2) 0 0 0 * z ^ 2 + qNum3 0 (1 / 2) (1 / 2) 0 * z ^ 3)
    {k : ℕ} (hk : z ^ k = c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3) :
    z ^ (k + 1) = (-c₃) + (c₀ + c₃ * qNum3 0 (1 / 2) (-1 / 2) 0) * z +
      (c₁ + c₃ * qNum3 (-1 / 2) 0 0 0) * z ^ 2 +
      (c₂ + c₃ * qNum3 0 (1 / 2) (1 / 2) 0) * z ^ 3 := by
  have h1 : qNum3 (-1) 0 0 0 = (-1 : ℂ) := by apply Complex.ext <;> simp [qNum3]
  rw [h1] at hz
  rw [pow_succ, hk]
  linear_combination c₃ * hz

private theorem mul_deg3_step {z c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ}
    (hz4 : z ^ 4 = qNum3 (-1) 0 0 0 + qNum3 0 (1 / 2) (-1 / 2) 0 * z +
      qNum3 (-1 / 2) 0 0 0 * z ^ 2 + qNum3 0 (1 / 2) (1 / 2) 0 * z ^ 3)
    (hz5 : z ^ 5 = qNum3 0 (-1 / 2) (-1 / 2) 0 + qNum3 0 0 0 0 * z +
      qNum3 0 (1 / 4) (-3 / 4) 0 * z ^ 2 + qNum3 0 0 0 (1 / 2) * z ^ 3)
    (hz6 : z ^ 6 = qNum3 0 0 0 (-1 / 2) + qNum3 0 (-1 / 4) (1 / 4) 0 * z +
      qNum3 0 0 0 (-1 / 4) * z ^ 2 + qNum3 0 0 0 0 * z ^ 3)
    {a b : ℕ}
    (ha : z ^ a = c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3)
    (hb : z ^ b = d₀ + d₁ * z + d₂ * z ^ 2 + d₃ * z ^ 3) :
    let e4 := c₁ * d₃ + c₂ * d₂ + c₃ * d₁
    let e5 := c₂ * d₃ + c₃ * d₂
    let e6 := c₃ * d₃
    z ^ (a + b) =
      (c₀ * d₀ + e4 * qNum3 (-1) 0 0 0 + e5 * qNum3 0 (-1 / 2) (-1 / 2) 0 +
        e6 * qNum3 0 0 0 (-1 / 2)) +
      (c₀ * d₁ + c₁ * d₀ + e4 * qNum3 0 (1 / 2) (-1 / 2) 0 +
        e6 * qNum3 0 (-1 / 4) (1 / 4) 0) * z +
      (c₀ * d₂ + c₁ * d₁ + c₂ * d₀ + e4 * qNum3 (-1 / 2) 0 0 0 +
        e5 * qNum3 0 (1 / 4) (-3 / 4) 0 + e6 * qNum3 0 0 0 (-1 / 4)) * z ^ 2 +
      (c₀ * d₃ + c₁ * d₂ + c₂ * d₁ + c₃ * d₀ + e4 * qNum3 0 (1 / 2) (1 / 2) 0 +
        e5 * qNum3 0 0 0 (1 / 2)) * z ^ 3 := by
  have h0 : qNum3 0 0 0 0 = 0 := by apply Complex.ext <;> simp [qNum3]
  dsimp only
  rw [h0] at hz5 hz6
  rw [pow_add, ha, hb]
  linear_combination (c₁ * d₃ + c₂ * d₂ + c₃ * d₁) * hz4 +
    (c₂ * d₃ + c₃ * d₂) * hz5 + (c₃ * d₃) * hz6

/-- Exact polynomial reductions of `e_E^j` modulo `Q` for `j ∈ {5, 6, 8, 10, 12, 15, 20}`. -/
theorem cexUnequalTable_pow_rems (E : TableLeg) :
    let z := cexUnequalTable.unitFoot E
    (z ^ 5 = qNum3 0 (-1 / 2) (-1 / 2) 0 + qNum3 0 0 0 0 * z +
      qNum3 0 (1 / 4) (-3 / 4) 0 * z ^ 2 + qNum3 0 0 0 (1 / 2) * z ^ 3) ∧
    (z ^ 6 = qNum3 0 0 0 (-1 / 2) + qNum3 0 (-1 / 4) (1 / 4) 0 * z +
      qNum3 0 0 0 (-1 / 4) * z ^ 2 + qNum3 0 0 0 0 * z ^ 3) ∧
    (z ^ 8 = qNum3 0 0 0 (1 / 4) + qNum3 0 (-1 / 8) (-3 / 8) 0 * z +
      qNum3 0 0 0 (-3 / 8) * z ^ 2 + qNum3 0 (-1 / 8) (-1 / 8) 0 * z ^ 3) ∧
    (z ^ 10 = qNum3 (1 / 8) 0 0 (1 / 2) + qNum3 0 (-3 / 16) (-9 / 16) 0 * z +
      qNum3 (-3 / 16) 0 0 (1 / 2) * z ^ 2 + qNum3 0 (1 / 8) (-9 / 8) 0 * z ^ 3) ∧
    (z ^ 12 = qNum3 (-9 / 16) 0 0 0 + qNum3 0 (5 / 32) (27 / 32) 0 * z +
      qNum3 (-17 / 32) 0 0 (-1 / 8) * z ^ 2 + qNum3 0 (1 / 32) (9 / 32) 0 * z ^ 3) ∧
    (z ^ 15 = qNum3 0 (3 / 16) (-7 / 16) 0 + qNum3 (9 / 16) 0 0 (9 / 32) * z +
      qNum3 0 (-15 / 64) (-9 / 64) 0 * z ^ 2 + qNum3 (-9 / 16) 0 0 (15 / 64) * z ^ 3) ∧
    (z ^ 20 = qNum3 (-65 / 256) 0 0 (-19 / 64) + qNum3 0 (-63 / 512) (207 / 512) 0 * z +
      qNum3 (255 / 512) 0 0 (-13 / 64) * z ^ 2 +
      qNum3 0 (145 / 512) (225 / 512) 0 * z ^ 3) := by
  dsimp only
  set z := cexUnequalTable.unitFoot E
  have hz4 := uneqFoot_pow_four E
  have hz5 : z ^ 5 = qNum3 0 (-1 / 2) (-1 / 2) 0 + qNum3 0 0 0 0 * z +
      qNum3 0 (1 / 4) (-3 / 4) 0 * z ^ 2 + qNum3 0 0 0 (1 / 2) * z ^ 3 := by
    have h := mul_z_step hz4 hz4
    simp only [qNum3_neg, qNum3_mul, qNum3_add] at h
    norm_num at h ⊢; exact h
  have hz6 : z ^ 6 = qNum3 0 0 0 (-1 / 2) + qNum3 0 (-1 / 4) (1 / 4) 0 * z +
      qNum3 0 0 0 (-1 / 4) * z ^ 2 + qNum3 0 0 0 0 * z ^ 3 := by
    have h := mul_z_step hz4 hz5
    simp only [qNum3_neg, qNum3_mul, qNum3_add] at h
    norm_num at h ⊢; exact h
  have hz8 : z ^ 8 = qNum3 0 0 0 (1 / 4) + qNum3 0 (-1 / 8) (-3 / 8) 0 * z +
      qNum3 0 0 0 (-3 / 8) * z ^ 2 + qNum3 0 (-1 / 8) (-1 / 8) 0 * z ^ 3 := by
    have h := mul_deg3_step hz4 hz5 hz6 hz4 hz4
    dsimp only at h; simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  have hz10 : z ^ 10 = qNum3 (1 / 8) 0 0 (1 / 2) + qNum3 0 (-3 / 16) (-9 / 16) 0 * z +
      qNum3 (-3 / 16) 0 0 (1 / 2) * z ^ 2 + qNum3 0 (1 / 8) (-9 / 8) 0 * z ^ 3 := by
    have h := mul_deg3_step hz4 hz5 hz6 hz5 hz5
    dsimp only at h; simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  have hz12 : z ^ 12 = qNum3 (-9 / 16) 0 0 0 + qNum3 0 (5 / 32) (27 / 32) 0 * z +
      qNum3 (-17 / 32) 0 0 (-1 / 8) * z ^ 2 + qNum3 0 (1 / 32) (9 / 32) 0 * z ^ 3 := by
    have h := mul_deg3_step hz4 hz5 hz6 hz6 hz6
    dsimp only at h; simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  have hz15 : z ^ 15 = qNum3 0 (3 / 16) (-7 / 16) 0 + qNum3 (9 / 16) 0 0 (9 / 32) * z +
      qNum3 0 (-15 / 64) (-9 / 64) 0 * z ^ 2 + qNum3 (-9 / 16) 0 0 (15 / 64) * z ^ 3 := by
    have h := mul_deg3_step hz4 hz5 hz6 hz10 hz5
    dsimp only at h; simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  have hz20 : z ^ 20 = qNum3 (-65 / 256) 0 0 (-19 / 64) +
      qNum3 0 (-63 / 512) (207 / 512) 0 * z +
      qNum3 (255 / 512) 0 0 (-13 / 64) * z ^ 2 +
      qNum3 0 (145 / 512) (225 / 512) 0 * z ^ 3 := by
    have h := mul_deg3_step hz4 hz5 hz6 hz10 hz10
    dsimp only at h; simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  exact ⟨hz5, hz6, hz8, hz10, hz12, hz15, hz20⟩

/-- Imaginary part `M₂ = Im(m(2))` of the mode-2 multiplier for `cexUnequalTable`. -/
noncomputable def uneqM2 : ℝ := (cexUnequalTable.modeMultiplier 2).im

private theorem uneq_modeMultiplier_recurrence (k : ℤ) :
    cexUnequalTable.modeMultiplier (k + 4) =
      qNum3 0 (1 / 2) (1 / 2) 0 * cexUnequalTable.modeMultiplier (k + 3) +
      qNum3 (-1 / 2) 0 0 0 * cexUnequalTable.modeMultiplier (k + 2) +
      qNum3 0 (1 / 2) (-1 / 2) 0 * cexUnequalTable.modeMultiplier (k + 1) +
      qNum3 (-1) 0 0 0 * cexUnequalTable.modeMultiplier k := by
  have hsum : ∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
      cexUnequalTable.unitFoot E ^ (k + 4) =
      qNum3 0 (1 / 2) (1 / 2) 0 *
        (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
          cexUnequalTable.unitFoot E ^ (k + 3)) +
      qNum3 (-1 / 2) 0 0 0 *
        (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
          cexUnequalTable.unitFoot E ^ (k + 2)) +
      qNum3 0 (1 / 2) (-1 / 2) 0 *
        (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
          cexUnequalTable.unitFoot E ^ (k + 1)) +
      qNum3 (-1) 0 0 0 *
        (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) * cexUnequalTable.unitFoot E ^ k) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hEz := cexUnequalTable.unitFoot_ne_zero E
    have h4 : cexUnequalTable.unitFoot E ^ (k + 4) =
        cexUnequalTable.unitFoot E ^ k * cexUnequalTable.unitFoot E ^ 4 := by
      rw [zpow_add₀ hEz, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
    have h3 : cexUnequalTable.unitFoot E ^ (k + 3) =
        cexUnequalTable.unitFoot E ^ k * cexUnequalTable.unitFoot E ^ 3 := by
      rw [zpow_add₀ hEz, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
    have h2 : cexUnequalTable.unitFoot E ^ (k + 2) =
        cexUnequalTable.unitFoot E ^ k * cexUnequalTable.unitFoot E ^ 2 := by
      rw [zpow_add₀ hEz, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    have h1 : cexUnequalTable.unitFoot E ^ (k + 1) =
        cexUnequalTable.unitFoot E ^ k * cexUnequalTable.unitFoot E := by
      rw [zpow_add₀ hEz, zpow_one]
    rw [h4, h3, h2, h1, uneqFoot_pow_four E]
    ring
  simp_rw [cexUnequalTable.sum_cWeight_mul_unitFoot_zpow] at hsum
  linear_combination -hsum

private theorem uneq_modeMultiplier_base :
    cexUnequalTable.modeMultiplier 2 = qNum3 0 0 1 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 3 = qNum3 (-1 / 2) 0 0 (1 / 2) * (uneqM2 : ℂ) := by
  have hm0 : cexUnequalTable.modeMultiplier 0 = 0 := cexUnequalTable.zero_mem_degenerateModes
  have hm1 : cexUnequalTable.modeMultiplier 1 = 0 := cexUnequalTable.one_mem_degenerateModes
  have hmm1 : cexUnequalTable.modeMultiplier (-1) = 0 :=
    cexUnequalTable.neg_one_mem_degenerateModes
  have h1 : qNum3 (-1) 0 0 0 = (-1 : ℂ) := by apply Complex.ext <;> simp [qNum3]
  have hm2_eq : cexUnequalTable.modeMultiplier 2 = -star (cexUnequalTable.modeMultiplier 2) := by
    have h := uneq_modeMultiplier_recurrence (-2)
    norm_num at h
    rw [hm1, hm0, hmm1, cexUnequalTable.modeMultiplier_neg 2, h1] at h
    linear_combination h
  have hm2_re : (cexUnequalTable.modeMultiplier 2).re = 0 := by
    have h := congrArg Complex.re hm2_eq
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h
    linarith
  have hm2 : cexUnequalTable.modeMultiplier 2 = qNum3 0 0 1 0 * (uneqM2 : ℂ) := by
    apply Complex.ext
    · simp [hm2_re, qNum3]
    · simp [qNum3, uneqM2]
  have hm3 : cexUnequalTable.modeMultiplier 3 = qNum3 (-1 / 2) 0 0 (1 / 2) * (uneqM2 : ℂ) := by
    have h := uneq_modeMultiplier_recurrence (-1)
    norm_num at h
    rw [hm1, hm0, hmm1, hm2] at h
    simp only [mul_zero, add_zero, ← mul_assoc, qNum3_mul] at h
    norm_num at h ⊢; exact h
  exact ⟨hm2, hm3⟩

private theorem uneq_modeMultiplier_of_deg3 {j : ℕ} {c₀ c₁ c₂ c₃ : ℂ}
    (h : ∀ E : TableLeg, cexUnequalTable.unitFoot E ^ j =
      c₀ + c₁ * cexUnequalTable.unitFoot E + c₂ * cexUnequalTable.unitFoot E ^ 2 +
      c₃ * cexUnequalTable.unitFoot E ^ 3) :
    cexUnequalTable.modeMultiplier j =
      (c₂ * qNum3 0 0 1 0 + c₃ * qNum3 (-1 / 2) 0 0 (1 / 2)) * (uneqM2 : ℂ) := by
  have hm0 : cexUnequalTable.modeMultiplier 0 = 0 := cexUnequalTable.zero_mem_degenerateModes
  have hm1 : cexUnequalTable.modeMultiplier 1 = 0 := cexUnequalTable.one_mem_degenerateModes
  have hsum : ∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
      cexUnequalTable.unitFoot E ^ (j : ℤ) =
      c₀ * (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
        cexUnequalTable.unitFoot E ^ (0 : ℤ)) +
      c₁ * (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
        cexUnequalTable.unitFoot E ^ (1 : ℤ)) +
      c₂ * (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
        cexUnequalTable.unitFoot E ^ (2 : ℤ)) +
      c₃ * (∑ E : TableLeg, (cexUnequalTable.cWeight E : ℂ) *
        cexUnequalTable.unitFoot E ^ (3 : ℤ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [zpow_natCast, h E, zpow_zero, zpow_one, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
    ring
  simp_rw [cexUnequalTable.sum_cWeight_mul_unitFoot_zpow] at hsum
  rw [hm0, hm1, uneq_modeMultiplier_base.1, uneq_modeMultiplier_base.2] at hsum
  linear_combination -hsum

/-- Exact `ℚ(√3, i) · M₂` expressions for the Fourier multipliers of `cexUnequalTable`. -/
theorem cexUnequalTable_modeMultiplier_vals :
    cexUnequalTable.modeMultiplier 2 = qNum3 0 0 1 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 3 = qNum3 (-1 / 2) 0 0 (1 / 2) * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 4 = qNum3 0 (-1 / 2) 0 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 5 = 0 ∧
    cexUnequalTable.modeMultiplier 6 = qNum3 0 (1 / 4) 0 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 8 = qNum3 0 (1 / 2) (-1 / 8) 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 10 = qNum3 0 0 (9 / 16) 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 12 = qNum3 0 (-1 / 32) (-5 / 8) 0 * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 15 = qNum3 (9 / 128) 0 0 (-81 / 128) * (uneqM2 : ℂ) ∧
    cexUnequalTable.modeMultiplier 20 = qNum3 0 (-81 / 512) (45 / 64) 0 * (uneqM2 : ℂ) := by
  refine ⟨uneq_modeMultiplier_base.1, uneq_modeMultiplier_base.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := uneq_modeMultiplier_of_deg3 (j := 4) (fun E ↦ uneqFoot_pow_four E)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 5) (fun E ↦ (cexUnequalTable_pow_rems E).1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h
    have h0 : qNum3 0 0 0 0 = 0 := by apply Complex.ext <;> simp [qNum3]
    rw [h0, zero_mul] at h; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 6) (fun E ↦ (cexUnequalTable_pow_rems E).2.1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 8) (fun E ↦ (cexUnequalTable_pow_rems E).2.2.1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 10)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 12)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.2.1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 15)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.2.2.1)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h
  · have h := uneq_modeMultiplier_of_deg3 (j := 20)
      (fun E ↦ (cexUnequalTable_pow_rems E).2.2.2.2.2.2)
    simp only [qNum3_mul, qNum3_add] at h; norm_num at h ⊢; exact h

/-- Mode `5` is degenerate for `cexUnequalTable` (`wobbly28.tex`, line 974). -/
theorem cexUnequalTable_five_mem_degenerateModes :
    (5 : ℤ) ∈ cexUnequalTable.degenerateModes :=
  cexUnequalTable_modeMultiplier_vals.2.2.2.1

/-- Interval enclosure `1.520 ≤ uneqM2 ≤ 1.528`. -/
theorem cexUnequalTable_M2_bounds :
    (1520 / 1000 : ℝ) ≤ uneqM2 ∧ uneqM2 ≤ (1528 / 1000 : ℝ) := by
  obtain ⟨⟨hcA, hsA⟩, ⟨hcB, hsB⟩, ⟨hcC, hsC⟩, ⟨hcD, hsD⟩⟩ := uneq_cos_sin_boxes
  obtain ⟨_, _, _, htau, hmu⟩ := uneq_diag_weights_bounds
  have him2 : ∀ θ : ℝ, (rot θ ^ 2).im = 2 * Real.sin θ * Real.cos θ := fun θ ↦ by
    rw [sq, Complex.mul_im, rot_re_eq, rot_im_eq]; ring
  have huf : ∀ E : TableLeg, cexUnequalTable.unitFoot E = uneqFoot E := fun E ↦ by
    simp only [RigidTable.unitFoot_eq, cexUnequalTable_radius, inv_one, one_smul]; rfl
  have hM2_eq : uneqM2 =
      -(uneqTau * (2 * Real.sin uneqThetaA * Real.cos uneqThetaA) -
        uneqMu * (2 * Real.sin uneqThetaB * Real.cos uneqThetaB) +
        (1 - uneqTau) * (2 * Real.sin uneqThetaC * Real.cos uneqThetaC) -
        (1 - uneqMu) * (2 * Real.sin uneqThetaD * Real.cos uneqThetaD)) := by
    rw [uneqM2, RigidTable.modeMultiplier_eq]
    have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
      RigidTable.cWeight_C, RigidTable.cWeight_D, huf, show (2 : ℤ) = (2 : ℕ) by rfl,
      zpow_natCast, Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, uneqFoot, him2]
    change _ = _
    dsimp only [cexUnequalTable]
    ring
  have hA2 : -6751 / 10000 ≤ 2 * Real.sin uneqThetaA * Real.cos uneqThetaA ∧
      2 * Real.sin uneqThetaA * Real.cos uneqThetaA ≤ -6740 / 10000 := by
    constructor <;> nlinarith only [hcA.1, hcA.2, hsA.1, hsA.2]
  have hB2 : 9993 / 10000 ≤ 2 * Real.sin uneqThetaB * Real.cos uneqThetaB ∧
      2 * Real.sin uneqThetaB * Real.cos uneqThetaB ≤ 10004 / 10000 := by
    constructor <;> nlinarith only [hcB.1, hcB.2, hsB.1, hsB.2]
  have hC2 : -4007 / 10000 ≤ 2 * Real.sin uneqThetaC * Real.cos uneqThetaC ∧
      2 * Real.sin uneqThetaC * Real.cos uneqThetaC ≤ -3996 / 10000 := by
    constructor <;> nlinarith only [hcC.1, hcC.2, hsC.1, hsC.2]
  have hD2 : 9403 / 10000 ≤ 2 * Real.sin uneqThetaD * Real.cos uneqThetaD ∧
      2 * Real.sin uneqThetaD * Real.cos uneqThetaD ≤ 9414 / 10000 := by
    constructor <;> nlinarith only [hcD.1, hcD.2, hsD.1, hsD.2]
  rw [hM2_eq]
  constructor <;> nlinarith only [htau.1, htau.2, hmu.1, hmu.2,
    hA2.1, hA2.2, hB2.1, hB2.2, hC2.1, hC2.2, hD2.1, hD2.2]

/-- Exact mode-5 tilt coefficients `ξ_+ = -(√3/2) i` and `ξ_- = (√3/4) i`. -/
theorem cexUnequalTable_xiPlus_xiMinus :
    cexUnequalTable.xiPlus 5 = qNum3 0 0 0 (-1 / 2) ∧
    cexUnequalTable.xiMinus 5 = qNum3 0 0 0 (1 / 4) := by
  have hM2_pos : 0 < uneqM2 := by linarith only [cexUnequalTable_M2_bounds.1]
  have hM2_ne : (uneqM2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM2_pos.ne'
  have hm2s : star (cexUnequalTable.modeMultiplier 2) = qNum3 0 0 (-1) 0 * (uneqM2 : ℂ) := by
    rw [uneq_modeMultiplier_base.1, star_mul', qNum3_star, Complex.star_def, Complex.conj_ofReal]
    ring
  have hqI_ne : qNum3 0 0 (-1) 0 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [qNum3] at this
  constructor
  · rw [RigidTable.xiPlus_eq, show ((5 : ℕ) : ℤ) - 1 = (4 : ℤ) by norm_num,
      cexUnequalTable_modeMultiplier_vals.2.2.1, hm2s]
    rw [div_eq_iff (mul_ne_zero hqI_ne hM2_ne), ← mul_assoc, qNum3_mul]; norm_num
  · rw [RigidTable.xiMinus_eq, show ((5 : ℕ) : ℤ) + 1 = (6 : ℤ) by norm_num,
      cexUnequalTable_modeMultiplier_vals.2.2.2.2.1, hm2s, star_mul', qNum3_star,
      Complex.star_def, Complex.conj_ofReal, div_eq_iff (mul_ne_zero hqI_ne hM2_ne),
      ← mul_assoc, qNum3_mul]
    norm_num

private theorem uneq_tiltCoeff_two_boxes :
    ((370 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 2).re ∧
      (cexUnequalTable.tiltCoeffPlus 2).re ≤ 374 / 1000) ∧
     (-301 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 2).im ∧
      (cexUnequalTable.tiltCoeffPlus 2).im ≤ -297 / 1000)) ∧
    ((492 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 2).re ∧
      (cexUnequalTable.tiltCoeffMinus 2).re ≤ 496 / 1000) ∧
     (-203 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 2).im ∧
      (cexUnequalTable.tiltCoeffMinus 2).im ≤ -199 / 1000)) := by
  obtain ⟨⟨hcA, hsA⟩, ⟨hcB, hsB⟩, ⟨hcC, hsC⟩, ⟨hcD, hsD⟩⟩ := uneq_cos_sin_boxes
  obtain ⟨hD1, hD2, hDel, _, _⟩ := uneq_diag_weights_bounds
  have hDel_pos : 0 < uneqDelta := by linarith only [hDel.1]
  have huf : ∀ E : TableLeg, cexUnequalTable.unitFoot E = uneqFoot E := fun E ↦ by
    simp only [RigidTable.unitFoot_eq, cexUnequalTable_radius, inv_one, one_smul]; rfl
  have hdiv_I : ∀ (w : ℂ), (w / (2 * Complex.I * (uneqDelta : ℂ))).re = w.im / (2 * uneqDelta) ∧
      (w / (2 * Complex.I * (uneqDelta : ℂ))).im = -w.re / (2 * uneqDelta) := fun w ↦ by
    have h1 : w / (2 * Complex.I * (uneqDelta : ℂ)) =
        ⟨w.im / (2 * uneqDelta), -w.re / (2 * uneqDelta)⟩ := by
      have hden : (2 : ℂ) * Complex.I * (uneqDelta : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hDel_pos.ne')
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp <;> field_simp [hDel_pos.ne']
    rw [h1]; exact ⟨rfl, rfl⟩
  have hre2 : ∀ θ : ℝ, (rot θ ^ 2).re = Real.cos θ ^ 2 - Real.sin θ ^ 2 := fun θ ↦ by
    rw [sq, Complex.mul_re, rot_re_eq, rot_im_eq]; ring
  have him2 : ∀ θ : ℝ, (rot θ ^ 2).im = 2 * Real.sin θ * Real.cos θ := fun θ ↦ by
    rw [sq, Complex.mul_im, rot_re_eq, rot_im_eq]; ring
  have hE1_2 : (1654 / 1000 ≤ (uneqFoot .A ^ 2 - uneqFoot .C ^ 2).re ∧
      (uneqFoot .A ^ 2 - uneqFoot .C ^ 2).re ≤ 1656 / 1000) ∧
      (-276 / 1000 ≤ (uneqFoot .A ^ 2 - uneqFoot .C ^ 2).im ∧
      (uneqFoot .A ^ 2 - uneqFoot .C ^ 2).im ≤ -273 / 1000) := by
    simp only [Complex.sub_re, Complex.sub_im, uneqFoot, hre2, him2]
    exact ⟨⟨by nlinarith only [hcA.1, hcA.2, hsA.1, hsA.2, hcC.1, hcC.2, hsC.1, hsC.2],
        by nlinarith only [hcA.1, hcA.2, hsA.1, hsA.2, hcC.1, hcC.2, hsC.1, hsC.2]⟩,
      ⟨by nlinarith only [hcA.1, hcA.2, hsA.1, hsA.2, hcC.1, hcC.2, hsC.1, hsC.2],
        by nlinarith only [hcA.1, hcA.2, hsA.1, hsA.2, hcC.1, hcC.2, hsC.1, hsC.2]⟩⟩
  have hE2_2 : (354 / 1000 ≤ (uneqFoot .B ^ 2 - uneqFoot .D ^ 2).re ∧
      (uneqFoot .B ^ 2 - uneqFoot .D ^ 2).re ≤ 357 / 1000) ∧
      (57 / 1000 ≤ (uneqFoot .B ^ 2 - uneqFoot .D ^ 2).im ∧
      (uneqFoot .B ^ 2 - uneqFoot .D ^ 2).im ≤ 61 / 1000) := by
    simp only [Complex.sub_re, Complex.sub_im, uneqFoot, hre2, him2]
    exact ⟨⟨by nlinarith only [hcB.1, hcB.2, hsB.1, hsB.2, hcD.1, hcD.2, hsD.1, hsD.2],
        by nlinarith only [hcB.1, hcB.2, hsB.1, hsB.2, hcD.1, hcD.2, hsD.1, hsD.2]⟩,
      ⟨by nlinarith only [hcB.1, hcB.2, hsB.1, hsB.2, hcD.1, hcD.2, hsD.1, hsD.2],
        by nlinarith only [hcB.1, hcB.2, hsB.1, hsB.2, hcD.1, hcD.2, hsD.1, hsD.2]⟩⟩
  have hsub_im : ∀ u₁ v₁ u₂ v₂ : ℂ,
      (u₁ * v₁ - u₂ * v₂).im =
        u₁.re * v₁.im + u₁.im * v₁.re - (u₂.re * v₂.im + u₂.im * v₂.re) :=
    fun u₁ v₁ u₂ v₂ ↦ by simp [Complex.sub_im, Complex.mul_im]
  have hsub_re : ∀ u₁ v₁ u₂ v₂ : ℂ,
      (u₁ * v₁ - u₂ * v₂).re =
        u₁.re * v₁.re - u₁.im * v₁.im - (u₂.re * v₂.re - u₂.im * v₂.im) :=
    fun u₁ v₁ u₂ v₂ ↦ by simp [Complex.sub_re, Complex.mul_re]
  have hst_re : ∀ z : ℂ, (star z).re = z.re := fun z ↦ by simp
  have hst_im : ∀ z : ℂ, (star z).im = -z.im := fun z ↦ by simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [RigidTable.tiltCoeffPlus_eq]; simp_rw [huf]
    change (370 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ≤ 374 / 1000)
    rw [(hdiv_I _).1, hsub_im, le_div_iff₀ (by linarith only [hDel_pos]),
      div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_2.1.1, hE1_2.1.2, hE1_2.2.1, hE1_2.2.2,
      hE2_2.1.1, hE2_2.1.2, hE2_2.2.1, hE2_2.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffPlus_eq]; simp_rw [huf]
    change (-301 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ≤ -297 / 1000)
    rw [(hdiv_I _).2, hsub_re, le_div_iff₀ (by linarith only [hDel_pos]),
      div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_2.1.1, hE1_2.1.2, hE1_2.2.1, hE1_2.2.2,
      hE2_2.1.1, hE2_2.1.2, hE2_2.2.1, hE2_2.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffMinus_eq]; simp_rw [huf]
    change (492 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ≤ 496 / 1000)
    rw [(hdiv_I _).1, hsub_im, hst_re, hst_im, hst_re, hst_im,
      le_div_iff₀ (by linarith only [hDel_pos]), div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_2.1.1, hE1_2.1.2, hE1_2.2.1, hE1_2.2.2,
      hE2_2.1.1, hE2_2.1.2, hE2_2.2.1, hE2_2.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffMinus_eq]; simp_rw [huf]
    change (-203 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ≤ -199 / 1000)
    rw [(hdiv_I _).2, hsub_re, hst_re, hst_im, hst_re, hst_im,
      le_div_iff₀ (by linarith only [hDel_pos]), div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_2.1.1, hE1_2.1.2, hE1_2.2.1, hE1_2.2.2,
      hE2_2.1.1, hE2_2.1.2, hE2_2.2.1, hE2_2.2.2, hDel.1, hDel.2]

private theorem uneq_tiltCoeff_three_boxes :
    ((-531 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 3).re ∧
      (cexUnequalTable.tiltCoeffPlus 3).re ≤ -525 / 1000) ∧
     (-75 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 3).im ∧
      (cexUnequalTable.tiltCoeffPlus 3).im ≤ -70 / 1000)) ∧
    ((-175 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 3).re ∧
      (cexUnequalTable.tiltCoeffMinus 3).re ≤ -170 / 1000) ∧
     (-424 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 3).im ∧
      (cexUnequalTable.tiltCoeffMinus 3).im ≤ -418 / 1000)) := by
  obtain ⟨⟨hcA, hsA⟩, ⟨hcB, hsB⟩, ⟨hcC, hsC⟩, ⟨hcD, hsD⟩⟩ := uneq_cos_sin_boxes
  obtain ⟨hD1, hD2, hDel, _, _⟩ := uneq_diag_weights_bounds
  have hDel_pos : 0 < uneqDelta := by linarith only [hDel.1]
  have huf : ∀ E : TableLeg, cexUnequalTable.unitFoot E = uneqFoot E := fun E ↦ by
    simp only [RigidTable.unitFoot_eq, cexUnequalTable_radius, inv_one, one_smul]; rfl
  have hdiv_I : ∀ (w : ℂ), (w / (2 * Complex.I * (uneqDelta : ℂ))).re = w.im / (2 * uneqDelta) ∧
      (w / (2 * Complex.I * (uneqDelta : ℂ))).im = -w.re / (2 * uneqDelta) := fun w ↦ by
    have h1 : w / (2 * Complex.I * (uneqDelta : ℂ)) =
        ⟨w.im / (2 * uneqDelta), -w.re / (2 * uneqDelta)⟩ := by
      have hden : (2 : ℂ) * Complex.I * (uneqDelta : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hDel_pos.ne')
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp <;> field_simp [hDel_pos.ne']
    rw [h1]; exact ⟨rfl, rfl⟩
  have hre3 : ∀ θ : ℝ, (rot θ ^ 3).re =
      Real.cos θ * (Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2) := fun θ ↦ by
    rw [pow_succ, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im, rot_re_eq, rot_im_eq]; ring
  have him3 : ∀ θ : ℝ, (rot θ ^ 3).im =
      Real.sin θ * (3 * Real.cos θ ^ 2 - Real.sin θ ^ 2) := fun θ ↦ by
    rw [pow_succ, sq, Complex.mul_im, Complex.mul_re, Complex.mul_im, rot_re_eq, rot_im_eq]; ring
  have hA3 : (443 / 1000 ≤ (uneqFoot .A ^ 3).re ∧ (uneqFoot .A ^ 3).re ≤ 446 / 1000) ∧
      (-897 / 1000 ≤ (uneqFoot .A ^ 3).im ∧ (uneqFoot .A ^ 3).im ≤ -895 / 1000) := by
    simp only [uneqFoot, hre3, him3]
    have hc2 : 8689 / 10000 ≤ Real.cos uneqThetaA ^ 2 ∧
        Real.cos uneqThetaA ^ 2 ≤ 8694 / 10000 := by
      constructor <;> nlinarith only [hcA.1, hcA.2]
    have hs2 : 1306 / 10000 ≤ Real.sin uneqThetaA ^ 2 ∧
        Real.sin uneqThetaA ^ 2 ≤ 1311 / 10000 := by
      constructor <;> nlinarith only [hsA.1, hsA.2]
    exact ⟨⟨by nlinarith only [hcA.1, hcA.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hcA.1, hcA.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩,
      ⟨by nlinarith only [hsA.1, hsA.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hsA.1, hsA.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩⟩
  have hB3 : (-690 / 1000 ≤ (uneqFoot .B ^ 3).re ∧ (uneqFoot .B ^ 3).re ≤ -687 / 1000) ∧
      (724 / 1000 ≤ (uneqFoot .B ^ 3).im ∧ (uneqFoot .B ^ 3).im ≤ 727 / 1000) := by
    simp only [uneqFoot, hre3, him3]
    have hc2 : 5082 / 10000 ≤ Real.cos uneqThetaB ^ 2 ∧
        Real.cos uneqThetaB ^ 2 ≤ 5089 / 10000 := by
      constructor <;> nlinarith only [hcB.1, hcB.2]
    have hs2 : 4911 / 10000 ≤ Real.sin uneqThetaB ^ 2 ∧
        Real.sin uneqThetaB ^ 2 ≤ 4918 / 10000 := by
      constructor <;> nlinarith only [hsB.1, hsB.2]
    exact ⟨⟨by nlinarith only [hcB.1, hcB.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hcB.1, hcB.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩,
      ⟨by nlinarith only [hsB.1, hsB.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hsB.1, hsB.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩⟩
  have hC3 : (578 / 1000 ≤ (uneqFoot .C ^ 3).re ∧ (uneqFoot .C ^ 3).re ≤ 580 / 1000) ∧
      (-816 / 1000 ≤ (uneqFoot .C ^ 3).im ∧ (uneqFoot .C ^ 3).im ≤ -814 / 1000) := by
    simp only [uneqFoot, hre3, him3]
    have hc2 : 416 / 10000 ≤ Real.cos uneqThetaC ^ 2 ∧
        Real.cos uneqThetaC ^ 2 ≤ 419 / 10000 := by
      constructor <;> nlinarith only [hcC.1, hcC.2]
    have hs2 : 9581 / 10000 ≤ Real.sin uneqThetaC ^ 2 ∧
        Real.sin uneqThetaC ^ 2 ≤ 9584 / 10000 := by
      constructor <;> nlinarith only [hsC.1, hsC.2]
    exact ⟨⟨by nlinarith only [hcC.1, hcC.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hcC.1, hcC.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩,
      ⟨by nlinarith only [hsC.1, hsC.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hsC.1, hsC.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩⟩
  have hD3 : (963 / 1000 ≤ (uneqFoot .D ^ 3).re ∧ (uneqFoot .D ^ 3).re ≤ 966 / 1000) ∧
      (-265 / 1000 ≤ (uneqFoot .D ^ 3).im ∧ (uneqFoot .D ^ 3).im ≤ -262 / 1000) := by
    simp only [uneqFoot, hre3, him3]
    have hc2 : 3303 / 10000 ≤ Real.cos uneqThetaD ^ 2 ∧
        Real.cos uneqThetaD ^ 2 ≤ 3309 / 10000 := by
      constructor <;> nlinarith only [hcD.1, hcD.2]
    have hs2 : 6691 / 10000 ≤ Real.sin uneqThetaD ^ 2 ∧
        Real.sin uneqThetaD ^ 2 ≤ 6697 / 10000 := by
      constructor <;> nlinarith only [hsD.1, hsD.2]
    exact ⟨⟨by nlinarith only [hcD.1, hcD.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hcD.1, hcD.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩,
      ⟨by nlinarith only [hsD.1, hsD.2, hc2.1, hc2.2, hs2.1, hs2.2],
        by nlinarith only [hsD.1, hsD.2, hc2.1, hc2.2, hs2.1, hs2.2]⟩⟩
  have hE1_3 : (-137 / 1000 ≤ (uneqFoot .A ^ 3 - uneqFoot .C ^ 3).re ∧
      (uneqFoot .A ^ 3 - uneqFoot .C ^ 3).re ≤ -132 / 1000) ∧
      (-83 / 1000 ≤ (uneqFoot .A ^ 3 - uneqFoot .C ^ 3).im ∧
      (uneqFoot .A ^ 3 - uneqFoot .C ^ 3).im ≤ -79 / 1000) := by
    simp only [Complex.sub_re, Complex.sub_im]
    exact ⟨⟨by linarith only [hA3.1.1, hC3.1.2], by linarith only [hA3.1.2, hC3.1.1]⟩,
      ⟨by linarith only [hA3.2.1, hC3.2.2], by linarith only [hA3.2.2, hC3.2.1]⟩⟩
  have hE2_3 : (-1656 / 1000 ≤ (uneqFoot .B ^ 3 - uneqFoot .D ^ 3).re ∧
      (uneqFoot .B ^ 3 - uneqFoot .D ^ 3).re ≤ -1650 / 1000) ∧
      (986 / 1000 ≤ (uneqFoot .B ^ 3 - uneqFoot .D ^ 3).im ∧
      (uneqFoot .B ^ 3 - uneqFoot .D ^ 3).im ≤ 992 / 1000) := by
    simp only [Complex.sub_re, Complex.sub_im]
    exact ⟨⟨by linarith only [hB3.1.1, hD3.1.2], by linarith only [hB3.1.2, hD3.1.1]⟩,
      ⟨by linarith only [hB3.2.1, hD3.2.2], by linarith only [hB3.2.2, hD3.2.1]⟩⟩
  have hsub_im : ∀ u₁ v₁ u₂ v₂ : ℂ,
      (u₁ * v₁ - u₂ * v₂).im =
        u₁.re * v₁.im + u₁.im * v₁.re - (u₂.re * v₂.im + u₂.im * v₂.re) :=
    fun u₁ v₁ u₂ v₂ ↦ by simp [Complex.sub_im, Complex.mul_im]
  have hsub_re : ∀ u₁ v₁ u₂ v₂ : ℂ,
      (u₁ * v₁ - u₂ * v₂).re =
        u₁.re * v₁.re - u₁.im * v₁.im - (u₂.re * v₂.re - u₂.im * v₂.im) :=
    fun u₁ v₁ u₂ v₂ ↦ by simp [Complex.sub_re, Complex.mul_re]
  have hst_re : ∀ z : ℂ, (star z).re = z.re := fun z ↦ by simp
  have hst_im : ∀ z : ℂ, (star z).im = -z.im := fun z ↦ by simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [RigidTable.tiltCoeffPlus_eq]; simp_rw [huf]
    change (-531 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ≤ -525 / 1000)
    rw [(hdiv_I _).1, hsub_im, le_div_iff₀ (by linarith only [hDel_pos]),
      div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_3.1.1, hE1_3.1.2, hE1_3.2.1, hE1_3.2.2,
      hE2_3.1.1, hE2_3.1.2, hE2_3.2.1, hE2_3.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffPlus_eq]; simp_rw [huf]
    change (-75 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ≤ -70 / 1000)
    rw [(hdiv_I _).2, hsub_re, le_div_iff₀ (by linarith only [hDel_pos]),
      div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_3.1.1, hE1_3.1.2, hE1_3.2.1, hE1_3.2.2,
      hE2_3.1.1, hE2_3.1.2, hE2_3.2.1, hE2_3.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffMinus_eq]; simp_rw [huf]
    change (-175 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).re ≤ -170 / 1000)
    rw [(hdiv_I _).1, hsub_im, hst_re, hst_im, hst_re, hst_im,
      le_div_iff₀ (by linarith only [hDel_pos]), div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_3.1.1, hE1_3.1.2, hE1_3.2.1, hE1_3.2.2,
      hE2_3.1.1, hE2_3.1.2, hE2_3.2.1, hE2_3.2.2, hDel.1, hDel.2]
  · rw [RigidTable.tiltCoeffMinus_eq]; simp_rw [huf]
    change (-424 / 1000 ≤ (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ∧
      (_ / (2 * Complex.I * (uneqDelta : ℂ))).im ≤ -418 / 1000)
    rw [(hdiv_I _).2, hsub_re, hst_re, hst_im, hst_re, hst_im,
      le_div_iff₀ (by linarith only [hDel_pos]), div_le_iff₀ (by linarith only [hDel_pos])]
    constructor <;> nlinarith only [hD1.1.1, hD1.1.2, hD1.2.1, hD1.2.2,
      hD2.1.1, hD2.1.2, hD2.2.1, hD2.2.2, hE1_3.1.1, hE1_3.1.2, hE1_3.2.1, hE1_3.2.2,
      hE2_3.1.1, hE2_3.1.2, hE2_3.2.1, hE2_3.2.2, hDel.1, hDel.2]

/-- Box bounds on `tiltCoeffPlus 2, 3` and `tiltCoeffMinus 2, 3` for `cexUnequalTable`. -/
theorem cexUnequalTable_tiltCoeff_low_boxes :
    ((370 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 2).re ∧
      (cexUnequalTable.tiltCoeffPlus 2).re ≤ 374 / 1000) ∧
     (-301 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 2).im ∧
      (cexUnequalTable.tiltCoeffPlus 2).im ≤ -297 / 1000)) ∧
    ((492 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 2).re ∧
      (cexUnequalTable.tiltCoeffMinus 2).re ≤ 496 / 1000) ∧
     (-203 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 2).im ∧
      (cexUnequalTable.tiltCoeffMinus 2).im ≤ -199 / 1000)) ∧
    ((-531 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 3).re ∧
      (cexUnequalTable.tiltCoeffPlus 3).re ≤ -525 / 1000) ∧
     (-75 / 1000 ≤ (cexUnequalTable.tiltCoeffPlus 3).im ∧
      (cexUnequalTable.tiltCoeffPlus 3).im ≤ -70 / 1000)) ∧
    ((-175 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 3).re ∧
      (cexUnequalTable.tiltCoeffMinus 3).re ≤ -170 / 1000) ∧
     (-424 / 1000 ≤ (cexUnequalTable.tiltCoeffMinus 3).im ∧
      (cexUnequalTable.tiltCoeffMinus 3).im ≤ -418 / 1000)) :=
  ⟨uneq_tiltCoeff_two_boxes.1, uneq_tiltCoeff_two_boxes.2,
    uneq_tiltCoeff_three_boxes.1, uneq_tiltCoeff_three_boxes.2⟩

theorem qNum3_eq (a b c d : ℝ) : qNum3 a b c d = ⟨a + b * Real.sqrt 3, c + d * Real.sqrt 3⟩ := rfl
theorem qNum3_re (a b c d : ℝ) : (qNum3 a b c d).re = a + b * Real.sqrt 3 := rfl
theorem qNum3_im (a b c d : ℝ) : (qNum3 a b c d).im = c + d * Real.sqrt 3 := rfl

end Papers.arxiv_2004_09260
