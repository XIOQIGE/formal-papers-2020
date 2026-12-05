module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, David J. Jeffrey, David
   R. Stoutemyer, "Integrals of functions containing parameters", arXiv:2009.08431 (v1),
   https://arxiv.org/abs/2009.08431, DOI: https://doi.org/10.1017/mag.2020.96. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_08431.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kahanian Antiderivatives for Power-Law, Inverse-Radical, and Multi-Parameter Exponential Families

Formalization of the core parametric integral examples from Corless, Jeffrey, and Stoutemyer,
*Integrals of functions containing parameters* (`arXiv:2009.08431v1`, Sections 1, 2, 3.1, and 4.1).

## Main declarations

- `Papers.arxiv_2009_08431.powerKahanianAntideriv`: the Kahanian antiderivative
  `(z^(α + 1) - 1) / (α + 1)` (`α ≠ -1`) and `Real.log z` (`α = -1`) of `z^α`.
- `Papers.arxiv_2009_08431.tendsto_powerKahanian_sub_one`: removable-discontinuity limit
  `lim_{α → -1} (z^(α + 1) - 1) / (α + 1) = Real.log z` for `z > 0`.
- `Papers.arxiv_2009_08431.tendsto_definite_integral_power`: `lim_{α → -1} ∫ x in a..b, x^α =
  Real.log b - Real.log a` for `a, b > 0`.
- `Papers.arxiv_2009_08431.arccot` and `Papers.arxiv_2009_08431.arccotKahanianAntideriv`:
  Mathematica-convention inverse cotangent and Kahanian antiderivative of `1 / (z * √(z^2 - α^2))`.
- `Papers.arxiv_2009_08431.tendsto_arccotKahanianAntideriv`: cancellation of the `π / (2 * |α|)`
  singularity as `α → 0`, converging to `-1 / √(z^2) + 1` for every `z ≠ 0`.
- `Papers.arxiv_2009_08431.expDiffSqComprehensive` and
  `Papers.arxiv_2009_08431.expDiffSqKahanian`: comprehensive piecewise and anchor-`0` Kahanian
  antiderivatives of `(α^(σ * z) - α^(λ * z))^2`, with all special-case limits.

## Source correspondence

- `arxivKahanian.tex:114-197`: Opening multi-parameter exponential integral, Eqs. (1.1)–(1.2).
- `arxivKahanian.tex:244-271`: Power-law Kahanian antiderivative, Eqs. (2.2)–(2.4) and Footnote 4.
- `arxivKahanian.tex:304-356`: Inverse-radical / `arccot` example, Eqs. (2.5)–(2.6) and Figs. 1–2.
- `arxivKahanian.tex:391-394`: Unnumbered Section 3.1 definite integral limit for `x^n`.
- `arxivKahanian.tex:506-520`: Semidefinite anchor derivations (Section 4.1, Eq. (4.4)).
-/

public section

namespace Papers.arxiv_2009_08431

open Filter MeasureTheory Set Topology intervalIntegral

section PowerLaw

/-- Generic antiderivative `z^(α + 1) / (α + 1)` of `z^α` (`arxivKahanian.tex`, Eq. (2.2)). -/
noncomputable def powerGenericAntideriv (z α : ℝ) : ℝ :=
  z ^ (α + 1) / (α + 1)

/-- Kahanian antiderivative of `z^α` (`arxivKahanian.tex`, Eq. (2.4)): `(z^(α + 1) - 1) / (α + 1)`
for `α ≠ -1` and `Real.log z` at `α = -1`. -/
noncomputable def powerKahanianAntideriv (z α : ℝ) : ℝ :=
  if α = -1 then Real.log z else (z ^ (α + 1) - 1) / (α + 1)

/-- Evaluation lemma for `powerKahanianAntideriv` at `α = -1`. -/
@[simp]
theorem powerKahanianAntideriv_neg_one (z : ℝ) :
    powerKahanianAntideriv z (-1) = Real.log z := by
  simp [powerKahanianAntideriv]

/-- Evaluation lemma for `powerKahanianAntideriv` when `α ≠ -1`. -/
@[simp]
theorem powerKahanianAntideriv_of_ne {z α : ℝ} (hα : α ≠ -1) :
    powerKahanianAntideriv z α = (z ^ (α + 1) - 1) / (α + 1) := by
  simp [powerKahanianAntideriv, hα]

/-- For `z > 0` and `α ≠ -1`, `powerGenericAntideriv · α` has derivative `z^α` at `z`. -/
theorem hasDerivAt_powerGenericAntideriv {z α : ℝ} (hz : 0 < z) (hα : α ≠ -1) :
    HasDerivAt (fun t ↦ powerGenericAntideriv t α) (z ^ α) z := by
  have h1 : α + 1 ≠ 0 := by intro h; exact hα (eq_neg_of_add_eq_zero_left h)
  have hd := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hz.ne')).div_const (α + 1)
  refine hd.congr_deriv ?_
  rw [add_sub_cancel_right]
  field_simp [h1]

/-- For `z > 0` and every `α : ℝ`, `powerKahanianAntideriv · α` has derivative `z^α` at `z`. -/
theorem hasDerivAt_powerKahanianAntideriv {z : ℝ} (hz : 0 < z) (α : ℝ) :
    HasDerivAt (fun t ↦ powerKahanianAntideriv t α) (z ^ α) z := by
  by_cases hα : α = -1
  · subst hα
    have hd : HasDerivAt (fun t ↦ powerKahanianAntideriv t (-1)) z⁻¹ z := by
      simpa [powerKahanianAntideriv] using Real.hasDerivAt_log hz.ne'
    simpa [Real.rpow_neg_one] using hd
  · have hsub : (fun t ↦ powerKahanianAntideriv t α) =
        (fun t ↦ powerGenericAntideriv t α - 1 / (α + 1)) := by
      ext t
      simp [powerKahanianAntideriv, powerGenericAntideriv, hα, sub_div]
    rw [hsub]
    simpa using (hasDerivAt_powerGenericAntideriv hz hα).sub_const (1 / (α + 1))

/-- **Power-law Kahanian limit** (`arxivKahanian.tex`, Eq. (2.3)–(2.4)): for every `z > 0`,
`lim_{α → -1, α ≠ -1} (z^(α + 1) - 1) / (α + 1) = Real.log z`. -/
theorem tendsto_powerKahanian_sub_one {z : ℝ} (hz : 0 < z) :
    Tendsto (fun α : ℝ ↦ (z ^ (α + 1) - 1) / (α + 1)) (𝓝[≠] (-1)) (𝓝 (Real.log z)) := by
  have hd : HasDerivAt (fun α : ℝ ↦ z ^ (α + 1)) (Real.log z) (-1) :=
    ((hasDerivAt_const (-1 : ℝ) z).rpow
      ((hasDerivAt_id' (-1 : ℝ)).add_const (1 : ℝ)) hz).congr_deriv (by simp)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp [slope_def_field, sub_neg_eq_add, div_eq_inv_mul]

/-- `-1 / (α + 1)` is a Kahanian constant of integration for `powerGenericAntideriv` at
`α = -1` on `(0, ∞)`. -/
theorem isKahanianConstantAt_power :
    IsKahanianConstantAt (fun z α : ℝ ↦ z ^ α) powerGenericAntideriv
      (fun α ↦ -1 / (α + 1)) (-1) (Ioi 0) := by
  refine isKahanianConstantAt_iff.mpr ⟨fun z ↦ Real.log z, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine (tendsto_powerKahanian_sub_one hz).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp only [powerGenericAntideriv]
    ring
  · simpa [Real.rpow_neg_one] using Real.hasDerivAt_log (mem_Ioi.mp hz).ne'

/-- **Semidefinite integral representation of power law** (`arxivKahanian.tex`, Section 4.1):
anchoring at `A = 1` produces `(z^(α + 1) - 1) / (α + 1)` directly. -/
theorem parametricSemidefiniteIntegral_power_eq {z α : ℝ} (hz : 0 < z) (hα : α ≠ -1) :
    parametricSemidefiniteIntegral (fun τ q : ℝ ↦ τ ^ q) 1 z α =
      (z ^ (α + 1) - 1) / (α + 1) := by
  have hsub : uIcc 1 z ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset zero_lt_one hz
  have hf : ContinuousOn (fun τ : ℝ ↦ τ ^ α) (uIcc 1 z) :=
    ContinuousOn.rpow_const continuousOn_id (fun τ hτ ↦ Or.inl (mem_Ioi.mp (hsub hτ)).ne')
  rw [parametricSemidefiniteIntegral_eq_sub hf
    (fun τ hτ ↦ hasDerivAt_powerGenericAntideriv (hsub hτ) hα)]
  simp [powerGenericAntideriv, sub_div]

/-- **Definite integral limit for power functions** (`arxivKahanian.tex`, Section 3.1):
for `a, b > 0`, `lim_{α → -1, α ≠ -1} ∫ x in a..b, x^α = Real.log b - Real.log a`. -/
theorem tendsto_definite_integral_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun α : ℝ ↦ ∫ x in a..b, x ^ α) (𝓝[≠] (-1)) (𝓝 (Real.log b - Real.log a)) := by
  have hsub : uIcc a b ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset ha hb
  refine tendsto_parametric_definite_integral_of_kahanian
    (F := powerGenericAntideriv) (C := fun α ↦ -1 / (α + 1)) (L := Real.log) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α _
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx ↦ Or.inl (mem_Ioi.mp (hsub hx)).ne')
  · filter_upwards [self_mem_nhdsWithin] with α hα x hx
    exact hasDerivAt_powerGenericAntideriv (hsub hx) hα
  · refine (tendsto_powerKahanian_sub_one hb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp only [powerGenericAntideriv]
    ring
  · refine (tendsto_powerKahanian_sub_one ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _
    simp only [powerGenericAntideriv]
    ring

/-- Complex power-law Kahanian antiderivative (`arxivKahanian.tex`, Footnote 4 & Eq. (2.4)). -/
noncomputable def complexPowerKahanian (z α : ℂ) : ℂ :=
  if α = -1 then Complex.log z else (z ^ (α + 1) - 1) / (α + 1)

/-- For `z ∈ Complex.slitPlane`, `lim_{α → -1} (z^(α + 1) - 1) / (α + 1) = Complex.log z`. -/
theorem tendsto_complexPowerKahanian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun α : ℂ ↦ (z ^ (α + 1) - 1) / (α + 1)) (𝓝[≠] (-1)) (𝓝 (Complex.log z)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hfun : (fun α : ℂ ↦ z ^ (α + 1)) = fun α : ℂ ↦ Complex.exp (Complex.log z * (α + 1)) := by
    ext α
    rw [Complex.cpow_def_of_ne_zero hz0]
  have hd : HasDerivAt (fun α : ℂ ↦ z ^ (α + 1)) (Complex.log z) (-1) := by
    rw [hfun]
    have hlin : HasDerivAt (fun α : ℂ ↦ Complex.log z * (α + 1)) (Complex.log z * 1) (-1) :=
      ((hasDerivAt_id' (-1 : ℂ)).add_const (1 : ℂ)).const_mul (Complex.log z)
    have hexp := (Complex.hasDerivAt_exp (Complex.log z * ((-1 : ℂ) + 1))).comp (-1 : ℂ) hlin
    exact hexp.congr_deriv (by simp)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp [slope_def_field, sub_neg_eq_add, div_eq_inv_mul]

/-- `powerKahanianAntideriv` is a comprehensive antiderivative of `z ^ α` on `ℝ`
(`arxivKahanian.tex`, Eq. (2.4)). -/
theorem isComprehensiveAntiderivative_power :
    IsComprehensiveAntiderivative (fun z α : ℝ ↦ z ^ α) powerKahanianAntideriv
      Set.univ (fun _ ↦ Set.Ioi 0)
      (fun b : Bool ↦ if b then {-1} else {-1}ᶜ)
      (fun (b : Bool) (z α : ℝ) ↦ if b then Real.log z else (z ^ (α + 1) - 1) / (α + 1)) := by
  refine isComprehensiveAntiderivative_iff.mpr ⟨?_, ?_⟩
  · intro α _
    rw [Set.mem_iUnion]
    by_cases hα : α = -1
    · exact ⟨true, by simp [hα]⟩
    · exact ⟨false, by simp [hα]⟩
  · intro b
    cases b
    · refine ⟨?_, ?_⟩
      · intro α hα z _
        have hα' : α ≠ -1 := by simpa using hα
        simp [powerKahanianAntideriv, hα']
      · rw [isGenericAntiderivativeOn_iff]
        intro α hα z hz
        have hα' : α ≠ -1 := by simpa using hα
        have heq : (fun t ↦ (t ^ (α + 1) - 1) / (α + 1)) =
            (fun t ↦ powerKahanianAntideriv t α) := by
          ext t
          simp [powerKahanianAntideriv, hα']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [heq]
        exact hasDerivAt_powerKahanianAntideriv hz α
    · refine ⟨?_, ?_⟩
      · intro α hα z _
        have hα' : α = -1 := by simpa using hα
        simp [powerKahanianAntideriv, hα']
      · rw [isGenericAntiderivativeOn_iff]
        intro α hα z hz
        have hα' : α = -1 := by simpa using hα
        subst hα'
        simpa using (Real.hasDerivAt_log hz.ne').congr_deriv (by
          rw [Real.rpow_neg_one])

end PowerLaw

section ArccotExample

/-- Inverse cotangent following the Mathematica convention cited in `arxivKahanian.tex`
(Footnote 7): `arccot x = arctan (1 / x)` for `x ≠ 0` and `π / 2` at `x = 0`. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  if x = 0 then Real.pi / 2 else Real.arctan (1 / x)

/-- Value of `arccot` at `0`. -/
@[simp]
theorem arccot_zero : arccot 0 = Real.pi / 2 := by
  simp [arccot]

/-- For `x > 0`, `arccot x = π / 2 - arctan x`. -/
theorem arccot_of_pos {x : ℝ} (hx : 0 < x) : arccot x = Real.pi / 2 - Real.arctan x := by
  simp [arccot, hx.ne', one_div, Real.arctan_inv_of_pos hx]

/-- For `x < 0`, `arccot x = -π / 2 - arctan x`. -/
theorem arccot_of_neg {x : ℝ} (hx : x < 0) : arccot x = -(Real.pi / 2) - Real.arctan x := by
  simp [arccot, hx.ne, one_div, Real.arctan_inv_of_neg hx]

/-- Derivative of `arccot` at any nonzero `x : ℝ`. -/
theorem hasDerivAt_arccot {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt arccot (-(1 / (1 + x ^ 2))) x := by
  have heq : arccot =ᶠ[𝓝 x] fun t ↦ Real.arctan (1 / t) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    simp [arccot, ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hinv0 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id' x).inv hx
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
    have hfun : (fun t : ℝ ↦ t⁻¹) = (fun t : ℝ ↦ 1 / t) := by ext t; rw [one_div]
    rw [hfun] at hinv0
    exact hinv0.congr_deriv (by ring)
  refine ((Real.hasDerivAt_arctan (1 / x)).comp x hinv).congr_deriv ?_
  field_simp [hx]
  ring

/-- Generic antiderivative `(1 / α) * arccot (α / √(z^2 - α^2))` of `1 / (z * √(z^2 - α^2))`
(`arxivKahanian.tex`, Eq. (2.5)). -/
noncomputable def arccotGenericAntideriv (z α : ℝ) : ℝ :=
  (1 / α) * arccot (α / Real.sqrt (z ^ 2 - α ^ 2))

/-- Kahanian constant of integration `- (1 / α) * arccot (α / √(1 - α^2))`
(`arxivKahanian.tex`, Eq. (2.6)). -/
noncomputable def arccotKahanianConst (α : ℝ) : ℝ :=
  -((1 / α) * arccot (α / Real.sqrt (1 - α ^ 2)))

/-- Comprehensive Kahanian antiderivative of `1 / (z * √(z^2 - α^2))`
(`arxivKahanian.tex`, Eq. (2.6)). -/
noncomputable def arccotKahanianAntideriv (z α : ℝ) : ℝ :=
  if α = 0 then -1 / Real.sqrt (z ^ 2) + 1
  else arccotGenericAntideriv z α + arccotKahanianConst α

private lemma hasDerivAt_arccot_div_sqrt {z α : ℝ} (hα : α ≠ 0) (hzα : |α| < |z|) :
    HasDerivAt (fun t ↦ (1 / α) * arccot (α / Real.sqrt (t ^ 2 - α ^ 2)))
      (1 / (z * Real.sqrt (z ^ 2 - α ^ 2))) z := by
  have hpos : 0 < z ^ 2 - α ^ 2 := by
    have hsq : α ^ 2 < z ^ 2 := sq_lt_sq.mpr hzα
    linarith
  have hs_ne : Real.sqrt (z ^ 2 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hz_ne : z ≠ 0 := by
    intro hz0
    simp only [hz0, abs_zero] at hzα
    exact not_lt.mpr (abs_nonneg α) hzα
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 - α ^ 2) (2 * z) z :=
    (((hasDerivAt_id' z).pow 2).sub_const (α ^ 2)).congr_deriv (by simp)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - α ^ 2))
      (2 * z / (2 * Real.sqrt (z ^ 2 - α ^ 2))) z :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp z hinner).congr_deriv (by
      field_simp [hs_ne])
  have hquot : HasDerivAt (fun t : ℝ ↦ α / Real.sqrt (t ^ 2 - α ^ 2))
      (-α * (2 * z / (2 * Real.sqrt (z ^ 2 - α ^ 2))) / Real.sqrt (z ^ 2 - α ^ 2) ^ 2) z :=
    ((hasDerivAt_const z α).div hsqrt hs_ne).congr_deriv (by simp)
  have harg_ne : α / Real.sqrt (z ^ 2 - α ^ 2) ≠ 0 := div_ne_zero hα hs_ne
  have harc := (hasDerivAt_arccot harg_ne).comp z hquot
  refine (harc.const_mul (1 / α)).congr_deriv ?_
  have hsq_eq : Real.sqrt (z ^ 2 - α ^ 2) ^ 2 = z ^ 2 - α ^ 2 := Real.sq_sqrt hpos.le
  have hden_ne : 1 + (α / Real.sqrt (z ^ 2 - α ^ 2)) ^ 2 ≠ 0 := by positivity
  field_simp [hα, hz_ne, hs_ne, hpos.ne', hden_ne]
  rw [hsq_eq]
  ring

/-- **Derivative of the Kahanian `arccot` antiderivative** (`arxivKahanian.tex`, Eq. (2.6)):
for every `|α| < |z|`, `arccotKahanianAntideriv · α` differentiates to `1 / (z * √(z^2 - α^2))`. -/
theorem hasDerivAt_arccotKahanianAntideriv {z α : ℝ} (hzα : |α| < |z|) :
    HasDerivAt (fun t ↦ arccotKahanianAntideriv t α)
      (1 / (z * Real.sqrt (z ^ 2 - α ^ 2))) z := by
  by_cases hα : α = 0
  · subst hα
    have hz_ne : z ≠ 0 := by
      intro hz0
      simp only [hz0, abs_zero] at hzα
      exact lt_irrefl 0 hzα
    have hsqrt_abs : ∀ t : ℝ, Real.sqrt (t ^ 2) = |t| := Real.sqrt_sq_eq_abs
    have hsq0 : Real.sqrt (z ^ 2 - (0 : ℝ) ^ 2) = |z| := by simp [Real.sqrt_sq_eq_abs]
    simp only [arccotKahanianAntideriv, ↓reduceIte, hsqrt_abs]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have heq : (fun t : ℝ ↦ -1 / |t| + 1) =ᶠ[𝓝 z] fun t ↦ t⁻¹ + 1 := by
        filter_upwards [Iio_mem_nhds hz] with t ht
        rw [abs_of_neg ht]
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹ + 1) (-(1 / z ^ 2)) z :=
        (((hasDerivAt_id' z).inv hz.ne).add_const 1).congr_deriv (by ring)
      refine hd.congr_deriv ?_
      rw [hsq0, abs_of_neg hz]
      field_simp [hz.ne]
    · exact absurd rfl hz_ne
    · have heq : (fun t : ℝ ↦ -1 / |t| + 1) =ᶠ[𝓝 z] fun t ↦ -(t⁻¹) + 1 := by
        filter_upwards [Ioi_mem_nhds hz] with t ht
        rw [abs_of_pos ht]
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hd : HasDerivAt (fun t : ℝ ↦ -(t⁻¹) + 1) (1 / z ^ 2) z :=
        (((hasDerivAt_id' z).inv hz.ne').neg.add_const 1).congr_deriv (by ring)
      refine hd.congr_deriv ?_
      rw [hsq0, abs_of_pos hz]
      field_simp [hz.ne']
  · have heq : (fun t ↦ arccotKahanianAntideriv t α) =
        (fun t ↦ (1 / α) * arccot (α / Real.sqrt (t ^ 2 - α ^ 2)) + arccotKahanianConst α) := by
      ext t
      simp [arccotKahanianAntideriv, arccotGenericAntideriv, hα]
    rw [heq]
    simpa using (hasDerivAt_arccot_div_sqrt hα hzα).add_const (arccotKahanianConst α)

private lemma tendsto_arctan_div_sqrt_div {r : ℝ} (hr : 0 < r) :
    Tendsto (fun α : ℝ ↦ Real.arctan (α / Real.sqrt (r ^ 2 - α ^ 2)) / α)
      (𝓝[≠] 0) (𝓝 (1 / r)) := by
  have hpos : 0 < r ^ 2 - (0 : ℝ) ^ 2 := by simpa using sq_pos_of_pos hr
  have hinner : HasDerivAt (fun α : ℝ ↦ r ^ 2 - α ^ 2) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (r ^ 2)).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)).congr_deriv
      (by simp)
  have hsqrt : HasDerivAt (fun α : ℝ ↦ Real.sqrt (r ^ 2 - α ^ 2)) 0 0 :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp 0 hinner).congr_deriv (by simp)
  have hs0 : Real.sqrt (r ^ 2 - (0 : ℝ) ^ 2) = r := by
    simpa using Real.sqrt_sq hr.le
  have hquot : HasDerivAt (fun α : ℝ ↦ α / Real.sqrt (r ^ 2 - α ^ 2)) (1 / r) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div hsqrt (by rw [hs0]; exact hr.ne')).congr_deriv (by
      simp only [zero_mul, sub_zero, hs0, one_mul, one_div]
      field_simp [hr.ne'])
  have hd0 := (Real.hasDerivAt_arctan ((0 : ℝ) / Real.sqrt (r ^ 2 - (0 : ℝ) ^ 2))).comp 0 hquot
  have hd : HasDerivAt (fun α : ℝ ↦ Real.arctan (α / Real.sqrt (r ^ 2 - α ^ 2))) (1 / r) 0 :=
    hd0.congr_deriv (by simp)
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp [slope_def_field, div_eq_inv_mul]

/-- **Two-sided parametric continuity of the Kahanian `arccot` antiderivative**
(`arxivKahanian.tex`, Eq. (2.6) & Figure 2): for every `z ≠ 0`, adding `arccotKahanianConst α`
cancels the `π / (2 * |α|)` singularity on both sides of `α = 0`, yielding the finite limit
`-1 / √(z^2) + 1`. -/
theorem tendsto_arccotKahanianAntideriv {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun α : ℝ ↦ arccotGenericAntideriv z α + arccotKahanianConst α)
      (𝓝[≠] 0) (𝓝 (-1 / Real.sqrt (z ^ 2) + 1)) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  have hr_pos : 0 < min (1 : ℝ) |z| := lt_min zero_lt_one hz_pos
  have hball : Metric.ball (0 : ℝ) (min 1 |z|) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_pos
  have heq : (fun α : ℝ ↦ arccotGenericAntideriv z α + arccotKahanianConst α) =ᶠ[𝓝[≠] 0]
      (fun α : ℝ ↦ -(Real.arctan (α / Real.sqrt (z ^ 2 - α ^ 2)) / α) +
        Real.arctan (α / Real.sqrt (1 - α ^ 2)) / α) := by
    have hmem : (Metric.ball (0 : ℝ) (min 1 |z|)) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl hball {0}
    filter_upwards [hmem] with α hα
    have hα_ne : α ≠ 0 := hα.2
    have hα_min : |α| < min 1 |z| := by simpa [Real.dist_eq] using hα.1
    have hα_lt1 : |α| < 1 := lt_of_lt_of_le hα_min (min_le_left 1 |z|)
    have hα_ltz : |α| < |z| := lt_of_lt_of_le hα_min (min_le_right 1 |z|)
    have hsz : 0 < Real.sqrt (z ^ 2 - α ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [sq_lt_sq.mpr hα_ltz])
    have hs1 : 0 < Real.sqrt (1 - α ^ 2) :=
      Real.sqrt_pos.mpr (by
        have hsq : α ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hα_lt1)
        linarith)
    simp only [arccotGenericAntideriv, arccotKahanianConst]
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · rw [arccot_of_neg (div_neg_of_neg_of_pos hneg hsz),
        arccot_of_neg (div_neg_of_neg_of_pos hneg hs1)]
      field_simp [hα_ne]
      ring
    · exact absurd rfl hα_ne
    · rw [arccot_of_pos (div_pos hpos hsz), arccot_of_pos (div_pos hpos hs1)]
      field_simp [hα_ne]
      ring
  have hlim_z : Tendsto (fun α : ℝ ↦ -(Real.arctan (α / Real.sqrt (z ^ 2 - α ^ 2)) / α))
      (𝓝[≠] 0) (𝓝 (-1 / Real.sqrt (z ^ 2))) := by
    simpa [Real.sqrt_sq_eq_abs, neg_div] using (tendsto_arctan_div_sqrt_div hz_pos).neg
  have hlim_1 : Tendsto (fun α : ℝ ↦ Real.arctan (α / Real.sqrt (1 - α ^ 2)) / α)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_arctan_div_sqrt_div zero_lt_one
  exact (hlim_z.add hlim_1).congr' heq.symm

/-- `arccotKahanianConst` is a Kahanian constant of integration at `α = 0` on `{z | z ≠ 0}`. -/
theorem isKahanianConstantAt_arccot :
    IsKahanianConstantAt (fun z α : ℝ ↦ 1 / (z * Real.sqrt (z ^ 2 - α ^ 2)))
      arccotGenericAntideriv arccotKahanianConst 0 {z : ℝ | z ≠ 0} := by
  refine isKahanianConstantAt_iff.mpr
    ⟨fun z ↦ -1 / Real.sqrt (z ^ 2) + 1, fun z hz ↦ tendsto_arccotKahanianAntideriv hz, ?_⟩
  intro z hz
  have hz_gt : |0| < |z| := by simpa using abs_pos.mpr hz
  have hd := hasDerivAt_arccotKahanianAntideriv (z := z) (α := 0) hz_gt
  simpa [arccotKahanianAntideriv] using hd

end ArccotExample

section MultiParameterExponential

/-- Integrand `(α^(σ * z) - α^(λ * z))^2` of `arxivKahanian.tex`, Eq. (1.1). -/
noncomputable def expDiffSqIntegrand (z α lam sig : ℝ) : ℝ :=
  (α ^ (sig * z) - α ^ (lam * z)) ^ 2

/-- Generic antiderivative of `(α^(σ * z) - α^(λ * z))^2` (`arxivKahanian.tex`, Eq. (1.1)). -/
noncomputable def expDiffSqGeneric (z α lam sig : ℝ) : ℝ :=
  (1 / (2 * Real.log α)) *
    (α ^ (2 * lam * z) / lam + α ^ (2 * sig * z) / sig -
      4 * α ^ ((lam + sig) * z) / (lam + sig))

/-- Comprehensive piecewise antiderivative of `(α^(σ * z) - α^(λ * z))^2` covering every
finite parameter regime for `α > 0` (`arxivKahanian.tex`, Eq. (1.2)). -/
noncomputable def expDiffSqComprehensive (z α lam sig : ℝ) : ℝ :=
  if α = 1 then 0
  else if lam = 0 ∧ sig = 0 then 0
  else if lam + sig = 0 then
    (1 / (2 * lam * Real.log α)) *
      (α ^ (2 * lam * z) - α ^ (-2 * lam * z) - 4 * z * lam * Real.log α)
  else if sig = 0 then
    z + (1 / (2 * lam * Real.log α)) * (α ^ (lam * z) * (α ^ (lam * z) - 4))
  else if lam = 0 then
    z + (1 / (2 * sig * Real.log α)) * (α ^ (sig * z) * (α ^ (sig * z) - 4))
  else expDiffSqGeneric z α lam sig

private lemma hasDerivAt_const_rpow_mul {α c z : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t : ℝ ↦ α ^ (c * t)) (c * Real.log α * α ^ (c * z)) z :=
  ((hasDerivAt_const z α).rpow ((hasDerivAt_id' z).const_mul c) hα).congr_deriv
    (by simp; ring)

/-- **Generic antiderivative verification** (`arxivKahanian.tex`, Eq. (1.1)): in the generic
regime `α > 0, α ≠ 1, λ ≠ 0, σ ≠ 0, λ + σ ≠ 0`, `expDiffSqGeneric` differentiates to
`(α^(σ * z) - α^(λ * z))^2`. -/
theorem hasDerivAt_expDiffSqGeneric {z α lam sig : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : lam ≠ 0) (hsig : sig ≠ 0) (hsum : lam + sig ≠ 0) :
    HasDerivAt (fun t ↦ expDiffSqGeneric t α lam sig) (expDiffSqIntegrand z α lam sig) z := by
  have hlog : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  have hd1 := (hasDerivAt_const_rpow_mul (c := 2 * lam) (z := z) hα).div_const lam
  have hd2 := (hasDerivAt_const_rpow_mul (c := 2 * sig) (z := z) hα).div_const sig
  have hd3 := ((hasDerivAt_const_rpow_mul (c := lam + sig) (z := z) hα).const_mul 4).div_const
    (lam + sig)
  have hcomb := ((hd1.add hd2).sub hd3).const_mul (1 / (2 * Real.log α))
  refine hcomb.congr_deriv ?_
  simp only [expDiffSqIntegrand]
  have h1 : α ^ (2 * lam * z) = (α ^ (lam * z)) ^ 2 := by
    rw [← Real.rpow_natCast (α ^ (lam * z)) 2, ← Real.rpow_mul hα.le]
    ring_nf
  have h2 : α ^ (2 * z * sig) = (α ^ (z * sig)) ^ 2 := by
    rw [← Real.rpow_natCast (α ^ (z * sig)) 2, ← Real.rpow_mul hα.le]
    ring_nf
  have h3 : α ^ (z * (lam + sig)) = α ^ (lam * z) * α ^ (z * sig) := by
    rw [mul_add, Real.rpow_add hα]
    ring_nf
  field_simp [hlog, hlam, hsig, hsum]
  rw [h1, h2, h3]
  ring

/-- **Comprehensive piecewise antiderivative verification** (`arxivKahanian.tex`, Eq. (1.2)):
for every `α > 0` and all `λ, σ, z : ℝ`, `expDiffSqComprehensive` differentiates to
`(α^(σ * z) - α^(λ * z))^2`. -/
theorem hasDerivAt_expDiffSqComprehensive {z α lam sig : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t ↦ expDiffSqComprehensive t α lam sig)
      (expDiffSqIntegrand z α lam sig) z := by
  by_cases hα1 : α = 1
  · subst hα1
    simpa [expDiffSqComprehensive, expDiffSqIntegrand] using hasDerivAt_const z (0 : ℝ)
  have hlog : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  by_cases hboth : lam = 0 ∧ sig = 0
  · rcases hboth with ⟨rfl, rfl⟩
    simpa [expDiffSqComprehensive, expDiffSqIntegrand] using hasDerivAt_const z (0 : ℝ)
  by_cases hsum : lam + sig = 0
  · have hlam : lam ≠ 0 := by
      intro hl; apply hboth; exact ⟨hl, by linarith⟩
    have hsig_eq : sig = -lam := eq_neg_of_add_eq_zero_right hsum
    have heq : (fun t ↦ expDiffSqComprehensive t α lam sig) =
        fun t ↦ (1 / (2 * lam * Real.log α)) *
          (α ^ (2 * lam * t) - α ^ (-2 * lam * t) - 4 * t * lam * Real.log α) := by
      ext t; simp [expDiffSqComprehensive, hα1, hboth, hsum]
    rw [heq]
    have hd1 := hasDerivAt_const_rpow_mul (c := 2 * lam) (z := z) hα
    have hd2 := hasDerivAt_const_rpow_mul (c := -2 * lam) (z := z) hα
    have hd3 : HasDerivAt (fun t : ℝ ↦ 4 * t * lam * Real.log α) (4 * lam * Real.log α) z := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hasDerivAt_id z).const_mul (4 * lam * Real.log α)
    refine (((hd1.sub hd2).sub hd3).const_mul (1 / (2 * lam * Real.log α))).congr_deriv ?_
    simp only [expDiffSqIntegrand, hsig_eq]
    have hprod : α ^ (-lam * z) * α ^ (lam * z) = 1 := by
      rw [← Real.rpow_add hα]; simp
    field_simp [hlog, hlam]
    have h1 : α ^ (2 * lam * z) = (α ^ (lam * z)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; ring_nf
    have h2 : α ^ (-(2 * lam * z)) = (α ^ (-lam * z)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; ring_nf
    rw [h1, h2]
    simp only [neg_mul] at *
    linear_combination 4 * hprod
  by_cases hsig : sig = 0
  · subst hsig
    have hlam : lam ≠ 0 := by intro hl; exact hboth ⟨hl, rfl⟩
    have heq : (fun t ↦ expDiffSqComprehensive t α lam 0) =
        fun t ↦ t + (1 / (2 * lam * Real.log α)) * (α ^ (lam * t) * (α ^ (lam * t) - 4)) := by
      ext t; simp [expDiffSqComprehensive, hα1, hlam]
    rw [heq]
    have hd0 := hasDerivAt_const_rpow_mul (c := lam) (z := z) hα
    refine ((hasDerivAt_id' z).add ((hd0.mul (hd0.sub_const 4)).const_mul
      (1 / (2 * lam * Real.log α)))).congr_deriv ?_
    simp only [expDiffSqIntegrand, zero_mul, Real.rpow_zero]
    field_simp [hlog, hlam]
    ring
  by_cases hlam : lam = 0
  · subst hlam
    have heq : (fun t ↦ expDiffSqComprehensive t α 0 sig) =
        fun t ↦ t + (1 / (2 * sig * Real.log α)) * (α ^ (sig * t) * (α ^ (sig * t) - 4)) := by
      ext t; simp [expDiffSqComprehensive, hα1, hsig]
    rw [heq]
    have hd0 := hasDerivAt_const_rpow_mul (c := sig) (z := z) hα
    refine ((hasDerivAt_id' z).add ((hd0.mul (hd0.sub_const 4)).const_mul
      (1 / (2 * sig * Real.log α)))).congr_deriv ?_
    simp only [expDiffSqIntegrand, zero_mul, Real.rpow_zero]
    field_simp [hlog, hsig]
    ring
  · have heq : (fun t ↦ expDiffSqComprehensive t α lam sig) =
        fun t ↦ expDiffSqGeneric t α lam sig := by
      ext t; simp [expDiffSqComprehensive, hα1, hsum, hsig, hlam]
    rw [heq]
    exact hasDerivAt_expDiffSqGeneric hα hα1 hlam hsig hsum

/-- Branch family for `expDiffSqComprehensive` indexed by `Fin 6` (`arxivKahanian.tex`,
Eq. (1.2)). -/
noncomputable def expDiffSqBranch (i : Fin 6) (z : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => (1 / (2 * p.2.1 * Real.log p.1)) *
      (p.1 ^ (2 * p.2.1 * z) - p.1 ^ (-2 * p.2.1 * z) - 4 * z * p.2.1 * Real.log p.1)
  | 3 => z + (1 / (2 * p.2.1 * Real.log p.1)) * (p.1 ^ (p.2.1 * z) * (p.1 ^ (p.2.1 * z) - 4))
  | 4 => z + (1 / (2 * p.2.2 * Real.log p.1)) * (p.1 ^ (p.2.2 * z) * (p.1 ^ (p.2.2 * z) - 4))
  | 5 => expDiffSqGeneric z p.1 p.2.1 p.2.2

/-- Parameter regimes for the 6 branches of Eq. (1.2) on `α > 0`. -/
def expDiffSqRegime (i : Fin 6) : Set (ℝ × ℝ × ℝ) :=
  match i with
  | 0 => {p | p.1 = 1}
  | 1 => {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ p.2.1 = 0 ∧ p.2.2 = 0}
  | 2 => {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ ¬(p.2.1 = 0 ∧ p.2.2 = 0) ∧ p.2.1 + p.2.2 = 0}
  | 3 => {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0}
  | 4 => {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ p.2.1 = 0 ∧ p.2.2 ≠ 0}
  | 5 => {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2.1 + p.2.2 ≠ 0}

/-- `expDiffSqComprehensive` is a comprehensive antiderivative of `(α^(σ * z) - α^(λ * z))^2`
across all 6 parameter regimes of Eq. (1.2) on `{p : ℝ × ℝ × ℝ | 0 < p.1}`. -/
theorem isComprehensiveAntiderivative_expDiffSq :
    IsComprehensiveAntiderivative
      (fun z (p : ℝ × ℝ × ℝ) ↦ expDiffSqIntegrand z p.1 p.2.1 p.2.2)
      (fun z (p : ℝ × ℝ × ℝ) ↦ expDiffSqComprehensive z p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1} (fun _ ↦ Set.univ)
      expDiffSqRegime expDiffSqBranch := by
  refine isComprehensiveAntiderivative_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨α, lam, sig⟩ hα
    rw [Set.mem_iUnion]
    by_cases hα1 : α = 1
    · exact ⟨0, hα1⟩
    by_cases hboth : lam = 0 ∧ sig = 0
    · exact ⟨1, hα, hα1, hboth.1, hboth.2⟩
    by_cases hsum : lam + sig = 0
    · exact ⟨2, hα, hα1, hboth, hsum⟩
    by_cases hsig : sig = 0
    · have hlam : lam ≠ 0 := fun hl ↦ hboth ⟨hl, hsig⟩
      exact ⟨3, hα, hα1, hlam, hsig⟩
    by_cases hlam : lam = 0
    · exact ⟨4, hα, hα1, hlam, hsig⟩
    exact ⟨5, hα, hα1, hlam, hsig, hsum⟩
  · intro i
    have h_agree : ∀ p ∈ expDiffSqRegime i, ∀ z ∈ (Set.univ : Set ℝ),
        expDiffSqComprehensive z p.1 p.2.1 p.2.2 = expDiffSqBranch i z p := by
      fin_cases i
      · rintro ⟨α, lam, sig⟩ hα1 z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α = 1 from hα1, ↓reduceIte]
      · rintro ⟨α, lam, sig⟩ ⟨_, hα1, hlam, hsig⟩ z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α ≠ 1 from hα1,
          show lam = 0 from hlam, show sig = 0 from hsig, and_self, ↓reduceIte]
      · rintro ⟨α, lam, sig⟩ ⟨_, hα1, hboth, hsum⟩ z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α ≠ 1 from hα1,
          show ¬(lam = 0 ∧ sig = 0) from hboth, show lam + sig = 0 from hsum, ↓reduceIte]
      · rintro ⟨α, lam, sig⟩ ⟨_, hα1, hlam, hsig⟩ z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α ≠ 1 from hα1,
          show lam ≠ 0 from hlam, show sig = 0 from hsig, add_zero, false_and, ↓reduceIte]
      · rintro ⟨α, lam, sig⟩ ⟨_, hα1, hlam, hsig⟩ z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α ≠ 1 from hα1,
          show lam = 0 from hlam, show sig ≠ 0 from hsig, zero_add, and_false, ↓reduceIte]
      · rintro ⟨α, lam, sig⟩ ⟨_, hα1, hlam, hsig, hsum⟩ z _
        simp only [expDiffSqComprehensive, expDiffSqBranch, show α ≠ 1 from hα1,
          show lam ≠ 0 from hlam, show sig ≠ 0 from hsig, show lam + sig ≠ 0 from hsum,
          false_and, ↓reduceIte]
    refine ⟨h_agree, ?_⟩
    rw [isGenericAntiderivativeOn_iff]
    intro p hp z _
    have hα : 0 < p.1 := by
      fin_cases i
      · rw [show p.1 = 1 from hp]; exact zero_lt_one
      · exact hp.1
      · exact hp.1
      · exact hp.1
      · exact hp.1
      · exact hp.1
    have heq : (fun t ↦ expDiffSqBranch i t p) =
        (fun t ↦ expDiffSqComprehensive t p.1 p.2.1 p.2.2) := by
      ext t
      exact (h_agree p hp t (Set.mem_univ t)).symm
    rw [heq]
    exact hasDerivAt_expDiffSqComprehensive hα

/-- Kahanian constant of integration `- (λ - σ)^2 / (2 * λ * σ * (λ + σ) * ln α)` obtained
from the anchor point `A = 0` (`arxivKahanian.tex`, Section 4.1, Eq. (4.4)). -/
noncomputable def expDiffSqKahanianConst (α lam sig : ℝ) : ℝ :=
  -((lam - sig) ^ 2) / (2 * lam * sig * (lam + sig) * Real.log α)

/-- Kahanian antiderivative of `(α^(σ * z) - α^(λ * z))^2` anchored at `A = 0`
(`arxivKahanian.tex`, Section 4.1, Eq. (4.4)). -/
noncomputable def expDiffSqKahanian (z α lam sig : ℝ) : ℝ :=
  expDiffSqKahanianConst α lam sig + expDiffSqGeneric z α lam sig

/-- Algebraic identity showing that `expDiffSqKahanian` equals `expDiffSqGeneric z -
expDiffSqGeneric 0` (`arxivKahanian.tex`, Section 4.1). -/
theorem expDiffSqKahanian_eq_sub_zero {z α lam sig : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : lam ≠ 0) (hsig : sig ≠ 0) (hsum : lam + sig ≠ 0) :
    expDiffSqKahanian z α lam sig =
      expDiffSqGeneric z α lam sig - expDiffSqGeneric 0 α lam sig := by
  have hlog : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  simp only [expDiffSqKahanian, expDiffSqKahanianConst, expDiffSqGeneric, mul_zero,
    Real.rpow_zero]
  field_simp [hlog, hlam, hsig, hsum]
  ring

/-- `expDiffSqKahanian` equals the semidefinite integral `∫ t in (0 : ℝ)..z, (α^(σ * t) -
α^(λ * t))^2` in the generic regime. -/
theorem expDiffSqKahanian_eq_integral {z α lam sig : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : lam ≠ 0) (hsig : sig ≠ 0) (hsum : lam + sig ≠ 0) :
    expDiffSqKahanian z α lam sig = ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α lam sig := by
  have hf : Continuous (fun t ↦ expDiffSqIntegrand t α lam sig) := by
    unfold expDiffSqIntegrand
    fun_prop (disch := positivity)
  rw [expDiffSqKahanian_eq_sub_zero hα hα1 hlam hsig hsum,
    integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_expDiffSqGeneric hα hα1 hlam hsig hsum) (hf.intervalIntegrable 0 z)]

private lemma tendsto_expDiffSq_integral {z : ℝ} {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {p₀ : P} {s : Set P} (hs_nhds : s ∈ 𝓝 p₀) (hs_comp : IsCompact s)
    {αf lamf sigf : P → ℝ} (hα_cont : ContinuousOn αf s)
    (hα_pos : ∀ p ∈ s, 0 < αf p) (hlam_cont : ContinuousOn lamf s)
    (hsig_cont : ContinuousOn sigf s) :
    Tendsto (fun p ↦ ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t (αf p) (lamf p) (sigf p))
      (𝓝 p₀) (𝓝 (∫ t in (0 : ℝ)..z, expDiffSqIntegrand t (αf p₀) (lamf p₀) (sigf p₀))) := by
  have hsnd : ContinuousOn (Prod.snd : ℝ × P → P) (uIcc 0 z ×ˢ s) := continuousOn_snd
  have hfst : ContinuousOn (Prod.fst : ℝ × P → ℝ) (uIcc 0 z ×ˢ s) := continuousOn_fst
  have hα_prod : ContinuousOn (fun q : ℝ × P ↦ αf q.2) (uIcc 0 z ×ˢ s) :=
    hα_cont.comp hsnd fun _ hq ↦ hq.2
  have hlam_prod : ContinuousOn (fun q : ℝ × P ↦ lamf q.2 * q.1) (uIcc 0 z ×ˢ s) :=
    (hlam_cont.comp hsnd fun _ hq ↦ hq.2).mul hfst
  have hsig_prod : ContinuousOn (fun q : ℝ × P ↦ sigf q.2 * q.1) (uIcc 0 z ×ˢ s) :=
    (hsig_cont.comp hsnd fun _ hq ↦ hq.2).mul hfst
  have hf : ContinuousOn (fun q : ℝ × P ↦ expDiffSqIntegrand q.1 (αf q.2) (lamf q.2) (sigf q.2))
      (uIcc 0 z ×ˢ s) := by
    unfold expDiffSqIntegrand
    exact ((hα_prod.rpow hsig_prod (fun _ hq ↦ Or.inl (hα_pos _ hq.2).ne')).sub
      (hα_prod.rpow hlam_prod (fun _ hq ↦ Or.inl (hα_pos _ hq.2).ne'))).pow 2
  exact continuousAt_parametricSemidefiniteIntegral hs_nhds hs_comp hf

/-- **Special-case limit `λ → -σ`** (`arxivKahanian.tex`, Section 4.1, Eq. (4.4)):
reproduces the `λ + σ = 0` branch of Eq. (1.2). -/
theorem tendsto_expDiffSqKahanian_anti {z α sig : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hsig : sig ≠ 0) :
    Tendsto (fun lam : ℝ ↦ expDiffSqKahanian z α lam sig) (𝓝[≠] (-sig))
      (𝓝 ((1 / (2 * sig * Real.log α)) *
        (α ^ (2 * sig * z) - α ^ (-2 * sig * z) - 4 * z * sig * Real.log α))) := by
  have hlog : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  have heq : (fun lam : ℝ ↦ expDiffSqKahanian z α lam sig) =ᶠ[𝓝[≠] (-sig)]
      (fun lam : ℝ ↦ ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α lam sig) := by
    have hmem : ({0}ᶜ ∩ {-sig}ᶜ : Set ℝ) ∈ 𝓝[≠] (-sig) :=
      inter_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (neg_ne_zero.mpr hsig)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with lam hlam
    have hsum : lam + sig ≠ 0 := by intro h; exact hlam.2 (eq_neg_of_add_eq_zero_left h)
    exact expDiffSqKahanian_eq_integral hα hα1 hlam.1 hsig hsum
  have hint := tendsto_expDiffSq_integral (z := z) (p₀ := -sig)
    (Icc_mem_nhds (by linarith : -sig - 1 < -sig) (by linarith : -sig < -sig + 1))
    isCompact_Icc (continuousOn_const (c := α)) (fun _ _ ↦ hα) continuousOn_id
    (continuousOn_const (c := sig))
  have hval : ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α (-sig) sig =
      (1 / (2 * sig * Real.log α)) *
        (α ^ (2 * sig * z) - α ^ (-2 * sig * z) - 4 * z * sig * Real.log α) := by
    have hf : Continuous (fun t ↦ expDiffSqIntegrand t α (-sig) sig) := by
      unfold expDiffSqIntegrand; fun_prop (disch := positivity)
    have hd : ∀ t ∈ uIcc (0 : ℝ) z,
        HasDerivAt (fun s ↦ expDiffSqComprehensive s α (-sig) sig)
          (expDiffSqIntegrand t α (-sig) sig) t :=
      fun t _ ↦ hasDerivAt_expDiffSqComprehensive hα
    rw [integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable 0 z)]
    have hnot : ¬(-sig = 0 ∧ sig = 0) := fun h ↦ hsig h.2
    simp only [expDiffSqComprehensive, hα1, hnot, neg_add_cancel, ↓reduceIte, mul_zero,
      Real.rpow_zero, zero_mul, sub_self]
    field_simp [hlog, hsig]
    ring
  rw [← hval]
  exact (hint.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- **Special-case limit `σ → 0`** (`arxivKahanian.tex`, Section 4.1, Eq. (4.4)):
reproduces the `σ = 0` branch of Eq. (1.2) normalized at `z = 0`. -/
theorem tendsto_expDiffSqKahanian_sig_zero {z α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : lam ≠ 0) :
    Tendsto (fun sig : ℝ ↦ expDiffSqKahanian z α lam sig) (𝓝[≠] 0)
      (𝓝 ((z + (1 / (2 * lam * Real.log α)) * (α ^ (lam * z) * (α ^ (lam * z) - 4))) -
        (-3 / (2 * lam * Real.log α)))) := by
  have hlog : Real.log α ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hα hα1
  have heq : (fun sig : ℝ ↦ expDiffSqKahanian z α lam sig) =ᶠ[𝓝[≠] 0]
      (fun sig : ℝ ↦ ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α lam sig) := by
    have hmem : ({0}ᶜ ∩ {-lam}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm (neg_ne_zero.mpr hlam))))
    filter_upwards [hmem] with sig hsig
    have hsum : lam + sig ≠ 0 := by intro h; exact hsig.2 (eq_neg_of_add_eq_zero_right h)
    exact expDiffSqKahanian_eq_integral hα hα1 hlam hsig.1 hsum
  have hint := tendsto_expDiffSq_integral (z := z) (p₀ := (0 : ℝ))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    isCompact_Icc (continuousOn_const (c := α)) (fun _ _ ↦ hα)
    (continuousOn_const (c := lam)) continuousOn_id
  have hval : ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α lam 0 =
      (z + (1 / (2 * lam * Real.log α)) * (α ^ (lam * z) * (α ^ (lam * z) - 4))) -
        (-3 / (2 * lam * Real.log α)) := by
    have hf : Continuous (fun t ↦ expDiffSqIntegrand t α lam 0) := by
      unfold expDiffSqIntegrand; fun_prop (disch := positivity)
    have hd : ∀ t ∈ uIcc (0 : ℝ) z,
        HasDerivAt (fun s ↦ expDiffSqComprehensive s α lam 0)
          (expDiffSqIntegrand t α lam 0) t :=
      fun t _ ↦ hasDerivAt_expDiffSqComprehensive hα
    rw [integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable 0 z)]
    simp only [expDiffSqComprehensive, hα1, hlam, add_zero, false_and, ↓reduceIte, mul_zero,
      Real.rpow_zero]
    field_simp [hlog, hlam]
    ring
  rw [← hval]
  exact (hint.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- **Special-case limit `λ → 0`** (`arxivKahanian.tex`, Section 4.1, Eq. (4.4)):
reproduces the `λ = 0` branch of Eq. (1.2) normalized at `z = 0`. -/
theorem tendsto_expDiffSqKahanian_lam_zero {z α sig : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hsig : sig ≠ 0) :
    Tendsto (fun lam : ℝ ↦ expDiffSqKahanian z α lam sig) (𝓝[≠] 0)
      (𝓝 ((z + (1 / (2 * sig * Real.log α)) * (α ^ (sig * z) * (α ^ (sig * z) - 4))) -
        (-3 / (2 * sig * Real.log α)))) := by
  have hsymm : ∀ lam : ℝ, expDiffSqKahanian z α lam sig = expDiffSqKahanian z α sig lam := by
    intro lam
    simp only [expDiffSqKahanian, expDiffSqKahanianConst, expDiffSqGeneric]
    have h1 : (lam - sig) ^ 2 = (sig - lam) ^ 2 := by ring
    have h2 : 2 * lam * sig * (lam + sig) * Real.log α =
        2 * sig * lam * (sig + lam) * Real.log α := by ring
    rw [h1, h2]
    ring_nf
  simp_rw [hsymm]
  exact tendsto_expDiffSqKahanian_sig_zero hα hα1 hsig

/-- **Special-case limit `α → 1`** (`arxivKahanian.tex`, Section 4.1, Eq. (4.4)):
reproduces the `α = 1` branch `0` of Eq. (1.2) from both sides of `α = 1`. -/
theorem tendsto_expDiffSqKahanian_alpha_one {z lam sig : ℝ} (hlam : lam ≠ 0) (hsig : sig ≠ 0)
    (hsum : lam + sig ≠ 0) :
    Tendsto (fun α : ℝ ↦ expDiffSqKahanian z α lam sig) (𝓝[≠] 1) (𝓝 0) := by
  have heq : (fun α : ℝ ↦ expDiffSqKahanian z α lam sig) =ᶠ[𝓝[≠] 1]
      (fun α : ℝ ↦ ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t α lam sig) := by
    have hmem : (Ioo (1 / 2 : ℝ) 2) \ {1} ∈ 𝓝[≠] (1 : ℝ) :=
      sdiff_mem_nhdsWithin_compl
        (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)) {1}
    filter_upwards [hmem] with α hα
    have hα_pos : 0 < α := by linarith [hα.1.1]
    exact expDiffSqKahanian_eq_integral hα_pos hα.2 hlam hsig hsum
  have hint := tendsto_expDiffSq_integral (z := z) (p₀ := (1 : ℝ))
    (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    isCompact_Icc continuousOn_id
    (fun α hα ↦ show 0 < α by linarith [(Set.mem_Icc.mp hα).1])
    (continuousOn_const (c := lam)) (continuousOn_const (c := sig))
  have hval : ∫ t in (0 : ℝ)..z, expDiffSqIntegrand t 1 lam sig = 0 := by
    simp [expDiffSqIntegrand]
  rw [← hval]
  exact (hint.mono_left nhdsWithin_le_nhds).congr' heq.symm

end MultiParameterExponential

end Papers.arxiv_2009_08431
