module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.AkhmedievBreather

/-!
# Spectral Gap Parameters, FPUT Recurrence, and Asymptotic Linearization (`arXiv:2011.11402`)

Formalization of the spectral gap parameters, leading-order multi-breather FPUT recurrence
profile and estimates in Section 1, together with the qualitative uniform asymptotic linearization
around the Akhmediev breather in Section 2 of P. G. Grinevich and P. M. Santini, *"The linear and
nonlinear instability of the Akhmediev breather"* (`arXiv:2011.11402`), built over
`PaperLib.Analysis.PDE.AkhmedievBreather`. All results in this module are proved under the
standard Lean axioms.

## Main declarations

- **Spectral gap parameters (`\eqref{def_alpha_beta}`)**: `abGapAlpha`, `abGapBeta`,
  `abGapAlpha_add`, `abGapBeta_add`, `abGapAlpha_real_smul`, `abGapBeta_real_smul`.
- **FPUT recurrence parameters & profile (`\eqref{unif_sol_Cauchy_1}`, `\eqref{parameters_1n}`)**:
  `fputFirstPos`, `fputShiftPos`, `fputFirstTime`, `fputRecurrenceTime`, `fputAppearancePos`,
  `fputAppearanceTime`, `fputPhase`, `fputCount`, `fputMultiBreather`,
  `one_sub_cexp_four_mul_ne_zero`, `periodic_fputMultiBreather`, `fputRecurrenceTime_eq_add`,
  `fputPhase_telescoping_step`, `fputPhase_telescoping_zero`,
  `norm_fputMultiBreather_zero_sub_one_le`, `norm_fputMultiBreather_at_peak_sub_le`.
- **Asymptotic linearization (§2, Argument 1)**:
  `akhmedievLinearizedPotentials_pos_bound`, `akhmedievLinearizedPotentials_neg_bound`,
  `tendstoUniformly_akhmedievLinearizedPotentials_atTop`,
  `tendstoUniformly_akhmedievLinearizedPotentials_atBot`.
- **Concrete intended-domain witness**: `fputMultiBreather_intended_domain_witness`
  (all inside `namespace Papers.arxiv_2011_11402`).

## Source correspondence

- `\eqref{def_alpha_beta}` (lines 167–172): spectral gap parameters $\alpha_n, \beta_n$.
- `\eqref{unif_sol_Cauchy_1}`, `\eqref{parameters_1n}`, `\eqref{eq:akh1}` (lines 175–204):
  leading-order multi-breather FPUT recurrence over `PDE.akhmedievBreather`, phase telescoping,
  initial-background error bound, and $k$-th peak isolation bound.
- Section 2 (lines 210–215): uniform $O(e^{-\sigma(\theta)|t - T|})$ convergence of the linearized
  shifted NLS coefficients around $e^{\mp 2 i \theta} \tilde{u}_{\mathrm{AB}}$ to $(2, 2)$ as
  $t \to \pm\infty$ (`PDE.akhmedievShiftedBreather`).

## Formalization Notes

None in the scope of this module (`akhm_instability_last_03Dec.tex`, lines 166–220).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE
open scoped Topology

/-! ### 1. Spectral gap parameters and leading-order FPUT recurrence -/

/-- Spectral gap parameter $\alpha_n = \varepsilon(e^{-i\phi}\overline{c_+} - e^{i\phi} c_-)$. -/
def abGapAlpha (φ ε : ℝ) (cPos cNeg : ℂ) : ℂ :=
  (ε : ℂ) *
    (Complex.exp (-Complex.I * φ) * starRingEnd ℂ cPos - Complex.exp (Complex.I * φ) * cNeg)
/-- Spectral gap parameter $\beta_n = \varepsilon(e^{i\phi}\overline{c_-} - e^{-i\phi} c_+)$. -/
def abGapBeta (φ ε : ℝ) (cPos cNeg : ℂ) : ℂ :=
  (ε : ℂ) *
    (Complex.exp (Complex.I * φ) * starRingEnd ℂ cNeg - Complex.exp (-Complex.I * φ) * cPos)

lemma abGapAlpha_def (φ ε : ℝ) (cPos cNeg : ℂ) :
    abGapAlpha φ ε cPos cNeg = (ε : ℂ) *
      (Complex.exp (-Complex.I * φ) * starRingEnd ℂ cPos -
        Complex.exp (Complex.I * φ) * cNeg) := by rfl
lemma abGapBeta_def (φ ε : ℝ) (cPos cNeg : ℂ) :
    abGapBeta φ ε cPos cNeg = (ε : ℂ) *
      (Complex.exp (Complex.I * φ) * starRingEnd ℂ cNeg -
        Complex.exp (-Complex.I * φ) * cPos) := by rfl
@[simp, grind =] lemma abGapAlpha_zero_eps (φ : ℝ) (cPos cNeg : ℂ) :
    abGapAlpha φ 0 cPos cNeg = 0 := by simp [abGapAlpha_def]
@[simp, grind =] lemma abGapBeta_zero_eps (φ : ℝ) (cPos cNeg : ℂ) :
    abGapBeta φ 0 cPos cNeg = 0 := by simp [abGapBeta_def]
@[simp, grind =] lemma abGapAlpha_one_eps (φ : ℝ) (cPos cNeg : ℂ) :
    abGapAlpha φ 1 cPos cNeg =
      Complex.exp (-Complex.I * φ) * starRingEnd ℂ cPos - Complex.exp (Complex.I * φ) * cNeg := by
  simp [abGapAlpha_def]
@[simp, grind =] lemma abGapBeta_one_eps (φ : ℝ) (cPos cNeg : ℂ) :
    abGapBeta φ 1 cPos cNeg =
      Complex.exp (Complex.I * φ) * starRingEnd ℂ cNeg - Complex.exp (-Complex.I * φ) * cPos := by
  simp [abGapBeta_def]

private lemma abGapBeta_eq_abGapAlpha_neg (φ ε : ℝ) (cPos cNeg : ℂ) :
    abGapBeta φ ε cPos cNeg = abGapAlpha (-φ) ε cNeg cPos := by
  simp only [abGapBeta_def, abGapAlpha_def, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- Additivity of `Papers.arxiv_2011_11402.abGapAlpha` in `(cPos, cNeg)`. -/
theorem abGapAlpha_add (φ ε : ℝ) (cPos₁ cNeg₁ cPos₂ cNeg₂ : ℂ) :
    abGapAlpha φ ε (cPos₁ + cPos₂) (cNeg₁ + cNeg₂) =
      abGapAlpha φ ε cPos₁ cNeg₁ + abGapAlpha φ ε cPos₂ cNeg₂ := by
  simp only [abGapAlpha_def, map_add]; ring

/-- Additivity of `Papers.arxiv_2011_11402.abGapBeta` in `(cPos, cNeg)`. -/
theorem abGapBeta_add (φ ε : ℝ) (cPos₁ cNeg₁ cPos₂ cNeg₂ : ℂ) :
    abGapBeta φ ε (cPos₁ + cPos₂) (cNeg₁ + cNeg₂) =
      abGapBeta φ ε cPos₁ cNeg₁ + abGapBeta φ ε cPos₂ cNeg₂ := by
  rw [abGapBeta_eq_abGapAlpha_neg, abGapAlpha_add, ← abGapBeta_eq_abGapAlpha_neg,
    ← abGapBeta_eq_abGapAlpha_neg]

/-- Real-homogeneity of `Papers.arxiv_2011_11402.abGapAlpha` in `(cPos, cNeg)`. -/
theorem abGapAlpha_real_smul (φ ε r : ℝ) (cPos cNeg : ℂ) :
    abGapAlpha φ ε (r • cPos) (r • cNeg) = r • abGapAlpha φ ε cPos cNeg := by
  simp only [abGapAlpha_def, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring

/-- Real-homogeneity of `Papers.arxiv_2011_11402.abGapBeta` in `(cPos, cNeg)`. -/
theorem abGapBeta_real_smul (φ ε r : ℝ) (cPos cNeg : ℂ) :
    abGapBeta φ ε (r • cPos) (r • cNeg) = r • abGapBeta φ ε cPos cNeg := by
  rw [abGapBeta_eq_abGapAlpha_neg, abGapAlpha_real_smul, ← abGapBeta_eq_abGapAlpha_neg]

/-- Spatial position $X^{(1)} = \arg \alpha_1 / k(\phi) + (\pi / \cos\phi) / 4$ of first peak. -/
def fputFirstPos (φ : ℝ) (α₁ : ℂ) : ℝ :=
  Complex.arg α₁ / akhmedievWavenumber φ + (Real.pi / Real.cos φ) / 4
/-- Spatial shift $\Delta X = \arg(\alpha_1 \beta_1) / k(\phi)$ between consecutive appearances. -/
def fputShiftPos (φ : ℝ) (α₁ β₁ : ℂ) : ℝ := Complex.arg (α₁ * β₁) / akhmedievWavenumber φ
/-- First appearance time $T^{(1)} = \sigma(\phi)^{-1} \log(\sigma(\phi)^2 / (2 \|\alpha_1\|))$. -/
def fputFirstTime (φ : ℝ) (α₁ : ℂ) : ℝ :=
  (akhmedievGrowth φ)⁻¹ * Real.log (akhmedievGrowth φ ^ 2 / (2 * ‖α₁‖))
/-- Recurrence time $\Delta T = \sigma(\phi)^{-1}\log(\sigma(\phi)^4 / (4|\alpha_1\beta_1|))$. -/
def fputRecurrenceTime (φ : ℝ) (α₁ β₁ : ℂ) : ℝ :=
  (akhmedievGrowth φ)⁻¹ * Real.log (akhmedievGrowth φ ^ 4 / (4 * ‖α₁ * β₁‖))
/-- Position $x^{(m)} = X^{(1)} + (m - 1) \Delta X$ of the $m$-th FPUT appearance. -/
def fputAppearancePos (φ : ℝ) (α₁ β₁ : ℂ) (m : ℕ) : ℝ :=
  fputFirstPos φ α₁ + ((m : ℝ) - 1) * fputShiftPos φ α₁ β₁
/-- Time $t^{(m)} = T^{(1)} + (m - 1) \Delta T$ of the $m$-th FPUT appearance. -/
def fputAppearanceTime (φ : ℝ) (α₁ β₁ : ℂ) (m : ℕ) : ℝ :=
  fputFirstTime φ α₁ + ((m : ℝ) - 1) * fputRecurrenceTime φ α₁ β₁
/-- Phase offset $\rho^{(m)} = 2\phi + (m - 1) 4\phi$ of the $m$-th FPUT appearance. -/
def fputPhase (φ : ℝ) (m : ℕ) : ℝ := 2 * φ + ((m : ℝ) - 1) * (4 * φ)
/-- Integer appearance count $n = \lceil (T_0 - T_1) / \Delta T + 1 / 2 \rceil$ on $[0, T_0]$. -/
def fputCount (T₀ T₁ dT : ℝ) : ℤ := Int.ceil ((T₀ - T₁) / dT + 1 / 2)

/-- Leading-order multi-breather FPUT recurrence profile (`\eqref{unif_sol_Cauchy_1}`). -/
def fputMultiBreather (φ : ℝ) (α₁ β₁ : ℂ) (n : ℕ) (t x : ℝ) : ℂ :=
  (∑ m ∈ Finset.range (n + 1),
    Complex.exp (Complex.I * fputPhase φ m) *
      akhmedievBreather φ
        (fputAppearancePos φ α₁ β₁ m) (fputAppearanceTime φ α₁ β₁ m) t x) -
    ((1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ))) *
      Complex.exp (2 * Complex.I * t)

lemma fputFirstPos_def (φ : ℝ) (α₁ : ℂ) :
    fputFirstPos φ α₁ =
      Complex.arg α₁ / akhmedievWavenumber φ + (Real.pi / Real.cos φ) / 4 := by rfl
lemma fputShiftPos_def (φ : ℝ) (α₁ β₁ : ℂ) :
    fputShiftPos φ α₁ β₁ = Complex.arg (α₁ * β₁) / akhmedievWavenumber φ := by rfl
lemma fputFirstTime_def (φ : ℝ) (α₁ : ℂ) :
    fputFirstTime φ α₁ =
      (akhmedievGrowth φ)⁻¹ * Real.log (akhmedievGrowth φ ^ 2 / (2 * ‖α₁‖)) := by rfl
lemma fputRecurrenceTime_def (φ : ℝ) (α₁ β₁ : ℂ) :
    fputRecurrenceTime φ α₁ β₁ =
      (akhmedievGrowth φ)⁻¹ * Real.log (akhmedievGrowth φ ^ 4 / (4 * ‖α₁ * β₁‖)) := by rfl
lemma fputAppearancePos_def (φ : ℝ) (α₁ β₁ : ℂ) (m : ℕ) :
    fputAppearancePos φ α₁ β₁ m =
      fputFirstPos φ α₁ + ((m : ℝ) - 1) * fputShiftPos φ α₁ β₁ := by rfl
lemma fputAppearanceTime_def (φ : ℝ) (α₁ β₁ : ℂ) (m : ℕ) :
    fputAppearanceTime φ α₁ β₁ m =
      fputFirstTime φ α₁ + ((m : ℝ) - 1) * fputRecurrenceTime φ α₁ β₁ := by rfl
lemma fputPhase_def (φ : ℝ) (m : ℕ) : fputPhase φ m = 2 * φ + ((m : ℝ) - 1) * (4 * φ) := by rfl
lemma fputCount_def (T₀ T₁ dT : ℝ) :
    fputCount T₀ T₁ dT = Int.ceil ((T₀ - T₁) / dT + 1 / 2) := by rfl
lemma fputMultiBreather_def (φ : ℝ) (α₁ β₁ : ℂ) (n : ℕ) (t x : ℝ) :
    fputMultiBreather φ α₁ β₁ n t x =
      (∑ m ∈ Finset.range (n + 1),
        Complex.exp (Complex.I * fputPhase φ m) *
          akhmedievBreather φ
            (fputAppearancePos φ α₁ β₁ m) (fputAppearanceTime φ α₁ β₁ m) t x) -
        ((1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ))) *
          Complex.exp (2 * Complex.I * t) := by rfl

@[simp, grind =] lemma fputAppearancePos_one (φ : ℝ) (α₁ β₁ : ℂ) :
    fputAppearancePos φ α₁ β₁ 1 = fputFirstPos φ α₁ := by simp [fputAppearancePos_def]
@[simp, grind =] lemma fputAppearanceTime_one (φ : ℝ) (α₁ β₁ : ℂ) :
    fputAppearanceTime φ α₁ β₁ 1 = fputFirstTime φ α₁ := by simp [fputAppearanceTime_def]
@[simp, grind =] lemma fputPhase_zero (φ : ℝ) : fputPhase φ 0 = -2 * φ := by
  rw [fputPhase_def]; push_cast; ring
@[simp, grind =] lemma fputPhase_one (φ : ℝ) : fputPhase φ 1 = 2 * φ := by simp [fputPhase_def]

/-- Nonvanishing denominator $1 - e^{4 i \phi} \neq 0$ for $0 < \phi < \pi / 2$. -/
theorem one_sub_cexp_four_mul_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    1 - Complex.exp (4 * Complex.I * φ) ≠ 0 := fun h ↦ by
  rw [show 4 * Complex.I * (φ : ℂ) = ((4 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
  have hre : (1 - Complex.exp (((4 * φ : ℝ) : ℂ) * Complex.I)).re = 0 := by rw [h, Complex.zero_re]
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    show 4 * φ = 2 * (2 * φ) by ring, Real.cos_two_mul'] at hre
  have hsin : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  nlinarith [sq_pos_of_pos hsin, Real.sin_sq_add_cos_sq (2 * φ)]

/-- Spatial periodicity of `Papers.arxiv_2011_11402.fputMultiBreather` with period
$\pi / \cos\phi$ for $0 < \phi < \pi / 2$. -/
theorem periodic_fputMultiBreather {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (α₁ β₁ : ℂ) (n : ℕ) (t : ℝ) :
    Function.Periodic (fputMultiBreather φ α₁ β₁ n t) (Real.pi / Real.cos φ) := fun x ↦ by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne'
  simp only [fputMultiBreather_def]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [periodic_akhmedievBreather hcos _ _ t x]

/-- Additive decomposition $\Delta T = T^{(1)}(\alpha_1) + T^{(1)}(\beta_1)$ for
$\alpha_1, \beta_1 \ne 0$. -/
theorem fputRecurrenceTime_eq_add (φ : ℝ) {α₁ β₁ : ℂ} (hα : α₁ ≠ 0) (hβ : β₁ ≠ 0) :
    fputRecurrenceTime φ α₁ β₁ = fputFirstTime φ α₁ + fputFirstTime φ β₁ := by
  rw [fputRecurrenceTime_def, fputFirstTime_def, fputFirstTime_def]
  by_cases hσ : akhmedievGrowth φ = 0
  · simp [hσ]
  · have hσ2 : 0 < akhmedievGrowth φ ^ 2 := sq_pos_of_ne_zero hσ
    have hα0 : 0 < 2 * ‖α₁‖ := mul_pos zero_lt_two (norm_pos_iff.mpr hα)
    have hβ0 : 0 < 2 * ‖β₁‖ := mul_pos zero_lt_two (norm_pos_iff.mpr hβ)
    rw [← mul_add, ← Real.log_mul (div_pos hσ2 hα0).ne' (div_pos hσ2 hβ0).ne', norm_mul]
    congr 2; field_simp [hα0.ne', hβ0.ne']; ring

private lemma sum_range_add_sum_Icc_pred {q : ℂ} {k n : ℕ} (hk : k ≤ n) :
    (∑ j ∈ Finset.range k, q ^ j) + ∑ m ∈ Finset.Icc (k + 1) n, q ^ (m - 1) =
      ∑ j ∈ Finset.range n, q ^ j := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, ← add_assoc, ih,
      Finset.sum_range_succ]

private lemma sum_range_succ_split {α : Type*} [AddCommMonoid α] (F : ℕ → α) {k n : ℕ}
    (hk : k ≤ n) :
    ∑ m ∈ Finset.range (n + 1), F m =
      (∑ m ∈ Finset.range (k + 1), F m) + ∑ m ∈ Finset.Icc (k + 1) n, F m := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

private lemma cexp_fputPhase_pos (φ t : ℝ) (m : ℕ) :
    Complex.exp (Complex.I * fputPhase φ m) *
        Complex.exp (2 * Complex.I * t + 2 * Complex.I * φ) =
      (Complex.exp (4 * Complex.I * φ)) ^ m * Complex.exp (2 * Complex.I * t) := by
  rw [fputPhase_def, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma cexp_fputPhase_neg (φ t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (Complex.I * fputPhase φ m) *
        Complex.exp (2 * Complex.I * t - 2 * Complex.I * φ) =
      (Complex.exp (4 * Complex.I * φ)) ^ (m - 1) * Complex.exp (2 * Complex.I * t) := by
  rw [fputPhase_def, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [Nat.cast_sub hm]; push_cast; ring

private lemma geom_sum_cexp_four_mul {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Complex.exp (4 * Complex.I * φ)) ^ j =
      (1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ)) := by
  have hne := one_sub_cexp_four_mul_ne_zero hφ₀ hφ₁
  have hq : Complex.exp (4 * Complex.I * φ) ≠ 1 := fun h ↦ hne (by rw [h, sub_self])
  rw [geom_sum_eq hq, show (Complex.exp (4 * Complex.I * φ)) ^ n =
      Complex.exp (4 * Complex.I * n * φ) by rw [← Complex.exp_nat_mul]; congr 1; ring]
  field_simp [hne, sub_ne_zero.mpr hq]; ring

/-- Generalized homoclinic phase-telescoping identity at step $k \le n$ ($0 < \phi < \pi / 2$). -/
theorem fputPhase_telescoping_step {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {k n : ℕ} (hk : k ≤ n) (t : ℝ) :
    ((∑ m ∈ Finset.range (k + 1), Complex.exp (Complex.I * fputPhase φ m) *
          Complex.exp (2 * Complex.I * t + 2 * Complex.I * φ)) +
      ∑ m ∈ Finset.Icc (k + 1) n, Complex.exp (Complex.I * fputPhase φ m) *
          Complex.exp (2 * Complex.I * t - 2 * Complex.I * φ)) -
      ((1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ))) *
        Complex.exp (2 * Complex.I * t) =
      Complex.exp (2 * Complex.I * t + 4 * Complex.I * k * φ) := by
  let q := Complex.exp (4 * Complex.I * φ)
  have hs1 : ∑ m ∈ Finset.range (k + 1), Complex.exp (Complex.I * fputPhase φ m) *
      Complex.exp (2 * Complex.I * t + 2 * Complex.I * φ) =
      ((∑ j ∈ Finset.range k, q ^ j) + q ^ k) * Complex.exp (2 * Complex.I * t) := by
    rw [Finset.sum_congr rfl fun m _ ↦ cexp_fputPhase_pos φ t m, ← Finset.sum_mul,
      Finset.sum_range_succ]
  have hs2 : ∑ m ∈ Finset.Icc (k + 1) n, Complex.exp (Complex.I * fputPhase φ m) *
      Complex.exp (2 * Complex.I * t - 2 * Complex.I * φ) =
      (∑ m ∈ Finset.Icc (k + 1) n, q ^ (m - 1)) * Complex.exp (2 * Complex.I * t) := by
    rw [Finset.sum_congr rfl fun m hm ↦ cexp_fputPhase_neg φ t
      (by have := (Finset.mem_Icc.mp hm).1; omega), ← Finset.sum_mul]
  rw [hs1, hs2, ← geom_sum_cexp_four_mul hφ₀ hφ₁ n]
  have htel := sum_range_add_sum_Icc_pred (q := q) hk
  have hqk : q ^ k * Complex.exp (2 * Complex.I * t) =
      Complex.exp (2 * Complex.I * t + 4 * Complex.I * k * φ) := by
    dsimp only [q]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  linear_combination Complex.exp (2 * Complex.I * t) * htel + hqk

/-- Initial-stage ($k = 0$) homoclinic phase-telescoping identity (`\eqref{unif_sol_Cauchy_1}`). -/
theorem fputPhase_telescoping_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (n : ℕ)
    (t : ℝ) :
    (Complex.exp (Complex.I * fputPhase φ 0) *
        Complex.exp (2 * Complex.I * t + 2 * Complex.I * φ) +
      ∑ m ∈ Finset.Icc 1 n, Complex.exp (Complex.I * fputPhase φ m) *
          Complex.exp (2 * Complex.I * t - 2 * Complex.I * φ)) -
      ((1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ))) *
        Complex.exp (2 * Complex.I * t) = Complex.exp (2 * Complex.I * t) := by
  simpa using fputPhase_telescoping_step hφ₀ hφ₁ (Nat.zero_le n) t

private lemma norm_cexp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

/-- Quantitative initial-background error bound at $t = 0$ (`\eqref{unif_sol_Cauchy_1}`). -/
theorem norm_fputMultiBreather_zero_sub_one_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {α₁ β₁ : ℂ} (n : ℕ) (ht₀ : fputAppearanceTime φ α₁ β₁ 0 ≤ 0)
    (ht₁ : 0 ≤ fputFirstTime φ α₁) (hdT : 0 ≤ fputRecurrenceTime φ α₁ β₁) (x : ℝ) :
    ‖fputMultiBreather φ α₁ β₁ n 0 x - 1‖ ≤
      4 / (1 - Real.sin φ) *
        (Real.exp (akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ 0) +
          ∑ m ∈ Finset.Icc 1 n, Real.exp (-akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ m)) := by
  have htm : ∀ m ∈ Finset.Icc 1 n, 0 ≤ fputAppearanceTime φ α₁ β₁ m := fun m hm ↦ by
    rw [fputAppearanceTime_def]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 :=
      sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1)
    nlinarith
  rw [show (1 : ℂ) = Complex.exp (2 * Complex.I * (0 : ℝ)) by simp,
    ← fputPhase_telescoping_zero hφ₀ hφ₁ n 0, fputMultiBreather_def,
    sum_range_succ_split _ (Nat.zero_le n), Finset.range_one, Finset.sum_singleton, zero_add,
    sub_sub_sub_cancel_right, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  have hb0 : ‖Complex.exp (Complex.I * fputPhase φ 0) *
      (akhmedievBreather φ (fputAppearancePos φ α₁ β₁ 0)
          (fputAppearanceTime φ α₁ β₁ 0) 0 x -
        Complex.exp (2 * Complex.I * (0 : ℝ) + 2 * Complex.I * φ))‖ ≤
      4 / (1 - Real.sin φ) * Real.exp (akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ 0) := by
    rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    simpa [zero_sub, mul_neg, neg_neg] using
      norm_akhmedievBreather_sub_pos_asymptote_le hφ₀ hφ₁ _ ht₀ x
  have hbm : ‖∑ m ∈ Finset.Icc 1 n,
      (Complex.exp (Complex.I * fputPhase φ m) *
          akhmedievBreather φ (fputAppearancePos φ α₁ β₁ m)
            (fputAppearanceTime φ α₁ β₁ m) 0 x -
        Complex.exp (Complex.I * fputPhase φ m) *
          Complex.exp (2 * Complex.I * (0 : ℝ) - 2 * Complex.I * φ))‖ ≤
      4 / (1 - Real.sin φ) *
        ∑ m ∈ Finset.Icc 1 n, Real.exp (-akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ m) := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [← mul_sub, norm_mul, norm_cexp_I_mul_real, one_mul]
    simpa [zero_sub, mul_neg, neg_mul] using
      norm_akhmedievBreather_sub_neg_asymptote_le hφ₀ hφ₁ _ (htm m hm) x
  exact (norm_add_le _ _).trans (by linarith)

/-- Quantitative $k$-th peak isolation bound ($k \le n$, $0 < \phi < \pi / 2$, $\Delta T \ge 0$). -/
theorem norm_fputMultiBreather_at_peak_sub_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (α₁ β₁ : ℂ) {k n : ℕ} (hk : k ≤ n) (hdT : 0 ≤ fputRecurrenceTime φ α₁ β₁) :
    ‖fputMultiBreather φ α₁ β₁ n (fputAppearanceTime φ α₁ β₁ k)
          (fputAppearancePos φ α₁ β₁ k) -
        Complex.exp (Complex.I * fputPhase φ k +
            2 * Complex.I * fputAppearanceTime φ α₁ β₁ k) *
          ((1 + 2 * Real.sin φ : ℝ) : ℂ)‖ ≤
      (4 * n / (1 - Real.sin φ)) *
        Real.exp (-akhmedievGrowth φ * fputRecurrenceTime φ α₁ β₁) := by
  let tk := fputAppearanceTime φ α₁ β₁ k
  let xk := fputAppearancePos φ α₁ β₁ k
  let dT := fputRecurrenceTime φ α₁ β₁
  have hsin_lt : Real.sin φ < 1 := by
    have hc : 0 < Real.cos φ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩)
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ]
  have hC : 0 ≤ 4 / (1 - Real.sin φ) := div_nonneg (by norm_num) (sub_pos.mpr hsin_lt).le
  have hσ : 0 ≤ akhmedievGrowth φ := (akhmedievGrowth_pos hφ₀ hφ₁).le
  have hpeak : Complex.exp (Complex.I * fputPhase φ k) * akhmedievBreather φ xk tk tk xk =
      Complex.exp (Complex.I * fputPhase φ k + 2 * Complex.I * tk) *
        ((1 + 2 * Real.sin φ : ℝ) : ℂ) := by
    rw [akhmedievBreather_at_peak hsin_lt.ne, ← mul_assoc, ← Complex.exp_add]
  let C : ℂ := (∑ m ∈ Finset.range k, Complex.exp (Complex.I * fputPhase φ m) *
        Complex.exp (2 * Complex.I * tk + 2 * Complex.I * φ)) +
      (∑ m ∈ Finset.Icc (k + 1) n, Complex.exp (Complex.I * fputPhase φ m) *
        Complex.exp (2 * Complex.I * tk - 2 * Complex.I * φ)) -
      ((1 - Complex.exp (4 * Complex.I * n * φ)) / (1 - Complex.exp (4 * Complex.I * φ))) *
        Complex.exp (2 * Complex.I * tk)
  have hcancel : C = 0 := by
    dsimp only [C]
    rw [Finset.sum_congr rfl fun m _ ↦ cexp_fputPhase_pos φ tk m, ← Finset.sum_mul,
      Finset.sum_congr rfl fun m hm ↦ cexp_fputPhase_neg φ tk
        (by have := (Finset.mem_Icc.mp hm).1; omega), ← Finset.sum_mul,
      ← add_mul, sum_range_add_sum_Icc_pred hk, geom_sum_cexp_four_mul hφ₀ hφ₁ n, sub_self]
  have hsplit : fputMultiBreather φ α₁ β₁ n tk xk -
      Complex.exp (Complex.I * fputPhase φ k + 2 * Complex.I * tk) *
        ((1 + 2 * Real.sin φ : ℝ) : ℂ) =
      (∑ m ∈ Finset.range k, Complex.exp (Complex.I * fputPhase φ m) *
        (akhmedievBreather φ (fputAppearancePos φ α₁ β₁ m)
            (fputAppearanceTime φ α₁ β₁ m) tk xk -
          Complex.exp (2 * Complex.I * tk + 2 * Complex.I * φ))) +
      (∑ m ∈ Finset.Icc (k + 1) n, Complex.exp (Complex.I * fputPhase φ m) *
        (akhmedievBreather φ (fputAppearancePos φ α₁ β₁ m)
            (fputAppearanceTime φ α₁ β₁ m) tk xk -
          Complex.exp (2 * Complex.I * tk - 2 * Complex.I * φ))) := by
    rw [fputMultiBreather_def, sum_range_succ_split _ hk, Finset.sum_range_succ, ← hpeak]
    dsimp only [tk, xk] at hcancel ⊢; simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination hcancel
  rw [show fputMultiBreather φ α₁ β₁ n (fputAppearanceTime φ α₁ β₁ k)
      (fputAppearancePos φ α₁ β₁ k) -
      Complex.exp (Complex.I * fputPhase φ k + 2 * Complex.I * fputAppearanceTime φ α₁ β₁ k) *
        ((1 + 2 * Real.sin φ : ℝ) : ℂ) = _ from hsplit]
  let E := 4 / (1 - Real.sin φ) * Real.exp (-akhmedievGrowth φ * dT)
  have hb1 : ‖∑ m ∈ Finset.range k, Complex.exp (Complex.I * fputPhase φ m) *
      (akhmedievBreather φ (fputAppearancePos φ α₁ β₁ m)
          (fputAppearanceTime φ α₁ β₁ m) tk xk -
        Complex.exp (2 * Complex.I * tk + 2 * Complex.I * φ))‖ ≤ (k : ℝ) * E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ E fun m hm ↦ ?_).trans_eq
      (by simp))
    have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    have htdiff : tk - fputAppearanceTime φ α₁ β₁ m = ((k : ℝ) - m) * dT := by
      dsimp only [tk, dT]; rw [fputAppearanceTime_def, fputAppearanceTime_def]; ring
    have hdT_le : dT ≤ ((k : ℝ) - m) * dT := le_mul_of_one_le_left hdT (by linarith)
    have hle : fputAppearanceTime φ α₁ β₁ m ≤ tk := by linarith
    rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    refine (norm_akhmedievBreather_sub_pos_asymptote_le hφ₀ hφ₁ _ hle xk).trans ?_
    rw [htdiff]; exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdT_le (neg_nonpos.mpr hσ))) hC
  have hb2 : ‖∑ m ∈ Finset.Icc (k + 1) n, Complex.exp (Complex.I * fputPhase φ m) *
      (akhmedievBreather φ (fputAppearancePos φ α₁ β₁ m)
          (fputAppearanceTime φ α₁ β₁ m) tk xk -
        Complex.exp (2 * Complex.I * tk - 2 * Complex.I * φ))‖ ≤ ((n - k : ℕ) : ℝ) * E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ E fun m hm ↦ ?_).trans_eq ?_)
    · have hmk : (k : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have htdiff : tk - fputAppearanceTime φ α₁ β₁ m = -(((m : ℝ) - k) * dT) := by
        dsimp only [tk, dT]; rw [fputAppearanceTime_def, fputAppearanceTime_def]; ring
      have hdT_le : dT ≤ ((m : ℝ) - k) * dT := le_mul_of_one_le_left hdT (by linarith)
      have hle : tk ≤ fputAppearanceTime φ α₁ β₁ m := by linarith
      rw [norm_mul, norm_cexp_I_mul_real, one_mul]
      refine (norm_akhmedievBreather_sub_neg_asymptote_le hφ₀ hφ₁ _ hle xk).trans ?_
      rw [htdiff, mul_neg, ← neg_mul]; exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdT_le (neg_nonpos.mpr hσ))) hC
    · simp only [Nat.card_Icc, nsmul_eq_mul, Nat.succ_sub_succ_eq_sub]
  refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  dsimp only [E]; rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hk]; ring

/-! ### 2. Section 2 qualitative asymptotic linearization around the breather -/

private lemma norm_phaseAligned_shiftedBreather_pos_sub_one_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : T ≤ t) (x : ℝ) :
    ‖Complex.exp (-2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x - 1‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * |t - T|) := by
  have hunit : ‖Complex.exp (2 * Complex.I * (t : ℂ) + 2 * Complex.I * θ)‖ = 1 := by
    rw [show 2 * Complex.I * (t : ℂ) + 2 * Complex.I * θ =
      ((2 * t + 2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have heq : ‖Complex.exp (-2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x - 1‖ =
      ‖akhmedievBreather θ X T t x - Complex.exp (2 * Complex.I * t + 2 * Complex.I * θ)‖ := by
    rw [← one_mul ‖_ * _ - 1‖, ← hunit, ← norm_mul, mul_sub, mul_one, ← mul_assoc,
      ← Complex.exp_add,
      show 2 * Complex.I * (t : ℂ) + 2 * Complex.I * θ + -2 * Complex.I * θ =
        2 * Complex.I * t by ring,
      ← akhmedievBreather_def]
  rw [heq, abs_of_nonneg (sub_nonneg.mpr ht)]
  exact norm_akhmedievBreather_sub_pos_asymptote_le hθ₀ hθ₁ X ht x

private lemma norm_phaseAligned_shiftedBreather_neg_sub_one_le {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X : ℝ) {T t : ℝ} (ht : t ≤ T) (x : ℝ) :
    ‖Complex.exp (2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x - 1‖ ≤
      4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * |t - T|) := by
  have hunit : ‖Complex.exp (2 * Complex.I * (t : ℂ) - 2 * Complex.I * θ)‖ = 1 := by
    rw [show 2 * Complex.I * (t : ℂ) - 2 * Complex.I * θ =
      ((2 * t - 2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have heq : ‖Complex.exp (2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x - 1‖ =
      ‖akhmedievBreather θ X T t x - Complex.exp (2 * Complex.I * t - 2 * Complex.I * θ)‖ := by
    rw [← one_mul ‖_ * _ - 1‖, ← hunit, ← norm_mul, mul_sub, mul_one, ← mul_assoc,
      ← Complex.exp_add,
      show 2 * Complex.I * (t : ℂ) - 2 * Complex.I * θ + 2 * Complex.I * θ =
        2 * Complex.I * t by ring,
      ← akhmedievBreather_def]
  rw [heq, abs_of_nonpos (sub_nonpos.mpr ht), mul_neg, neg_mul, neg_neg]
  exact norm_akhmedievBreather_sub_neg_asymptote_le hθ₀ hθ₁ X ht x

private lemma akhmedievLinearizedPotentials_of_sub_bound {θ T t : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) {u : ℂ}
    (hsub : ‖u - 1‖ ≤ 4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * |t - T|)) :
    |(4 * ‖u‖ ^ 2 - 2) - 2| ≤
        (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) ∧
      ‖2 * u ^ 2 - 2‖ ≤
        (48 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) := by
  have hsin_lt : Real.sin θ < 1 := by
    have hc : 0 < Real.cos θ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩)
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_le_one θ]
  have h1s : 0 < 1 - Real.sin θ := sub_pos.mpr hsin_lt
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hexp_le : Real.exp (-akhmedievGrowth θ * |t - T|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (akhmedievGrowth_pos hθ₀ hθ₁).le) (abs_nonneg _))
  have hM : ‖u - 1‖ ≤ 4 / (1 - Real.sin θ) :=
    hsub.trans (mul_le_of_le_one_right (by positivity) hexp_le)
  have hM2 : 4 / (1 - Real.sin θ) + 2 ≤ 6 / (1 - Real.sin θ) := by
    rw [show 4 / (1 - Real.sin θ) + 2 = (6 - 2 * Real.sin θ) / (1 - Real.sin θ) by
      field_simp [h1s.ne']; ring]
    exact (div_le_div_iff_of_pos_right h1s).mpr (by linarith)
  have hnorm_le : ‖u‖ ≤ 4 / (1 - Real.sin θ) + 1 := by
    have := norm_sub_norm_le u 1; rw [norm_one] at this; linarith
  have hdiff_norm : |‖u‖ - 1| ≤ ‖u - 1‖ := by simpa only [norm_one] using abs_norm_sub_norm_le u 1
  constructor
  · calc |(4 * ‖u‖ ^ 2 - 2) - 2|
        = 4 * (‖u‖ + 1) * |‖u‖ - 1| := by
          rw [show (4 * ‖u‖ ^ 2 - 2) - 2 = 4 * (‖u‖ + 1) * (‖u‖ - 1) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
      _ ≤ (4 * (6 / (1 - Real.sin θ))) *
            (4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * |t - T|)) :=
          mul_le_mul (by linarith) (hdiff_norm.trans hsub) (abs_nonneg _) (by positivity)
      _ = (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) := by
          field_simp [h1s.ne']; norm_num
  · have hu1 : ‖u + 1‖ ≤ 6 / (1 - Real.sin θ) :=
      (norm_add_le u 1).trans (by rw [norm_one]; linarith)
    calc ‖2 * u ^ 2 - 2‖
        = 2 * ‖u + 1‖ * ‖u - 1‖ := by
          rw [show (2 * u ^ 2 - 2 : ℂ) = (2 : ℂ) * (u + 1) * (u - 1) by ring,
            norm_mul, norm_mul, Complex.norm_ofNat]
      _ ≤ (2 * (6 / (1 - Real.sin θ))) *
            (4 / (1 - Real.sin θ) * Real.exp (-akhmedievGrowth θ * |t - T|)) :=
          mul_le_mul (by linarith) hsub (norm_nonneg _) (by positivity)
      _ = (48 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) := by
          field_simp [h1s.ne']; norm_num

/-- Forward-time ($t \ge T$) uniform $O(e^{-\sigma(\theta)|t - T|})$ convergence bound of
$(4 \|u_+\|^2 - 2, 2 u_+^2)$ around $u_+ = e^{-2 i \theta} \tilde{u}_{\mathrm{AB}}$ to $(2, 2)$. -/
theorem akhmedievLinearizedPotentials_pos_bound {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (X : ℝ) {T t : ℝ} (ht : T ≤ t) (x : ℝ) :
    let u := Complex.exp (-2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x
    |(4 * ‖u‖ ^ 2 - 2) - 2| ≤
        (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) ∧
      ‖2 * u ^ 2 - 2‖ ≤
        (48 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) :=
  akhmedievLinearizedPotentials_of_sub_bound hθ₀ hθ₁
    (norm_phaseAligned_shiftedBreather_pos_sub_one_le hθ₀ hθ₁ X ht x)

/-- Backward-time ($t \le T$) uniform $O(e^{-\sigma(\theta)|t - T|})$ convergence bound of
$(4 \|u_-\|^2 - 2, 2 u_-^2)$ around $u_- = e^{2 i \theta} \tilde{u}_{\mathrm{AB}}$ to $(2, 2)$. -/
theorem akhmedievLinearizedPotentials_neg_bound {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (X : ℝ) {T t : ℝ} (ht : t ≤ T) (x : ℝ) :
    let u := Complex.exp (2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x
    |(4 * ‖u‖ ^ 2 - 2) - 2| ≤
        (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) ∧
      ‖2 * u ^ 2 - 2‖ ≤
        (48 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) :=
  akhmedievLinearizedPotentials_of_sub_bound hθ₀ hθ₁
    (norm_phaseAligned_shiftedBreather_neg_sub_one_le hθ₀ hθ₁ X ht x)

private lemma tendstoUniformly_of_potentials_bound {l : Filter ℝ} {u : ℝ → ℝ → ℂ} {θ T : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦
      (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|)) l (𝓝 0))
    (hb : ∀ᶠ t in l, ∀ x : ℝ,
      |(4 * ‖u t x‖ ^ 2 - 2) - 2| ≤
          (96 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|) ∧
        ‖2 * (u t x) ^ 2 - 2‖ ≤
          (48 / (1 - Real.sin θ) ^ 2) * Real.exp (-akhmedievGrowth θ * |t - T|)) :
    TendstoUniformly (fun t x : ℝ ↦ (4 * ‖u t x‖ ^ 2 - 2, 2 * (u t x) ^ 2))
      (fun _ : ℝ ↦ ((2 : ℝ), (2 : ℂ))) l := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 ε hε, hb] with t ht_lt hbt x
  obtain ⟨hb1, hb2⟩ := hbt x
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev]
  exact ⟨hb1.trans_lt ht_lt, (hb2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le)).trans_lt ht_lt⟩

/-- Uniform spatial convergence as $t \to +\infty$ of $(4 \|u_+\|^2 - 2, 2 u_+^2)$ around
$u_+(t, x) = e^{-2 i \theta} \tilde{u}_{\mathrm{AB}}$ to $(2, 2)$ (§2, Argument 1). -/
theorem tendstoUniformly_akhmedievLinearizedPotentials_atTop {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X T : ℝ) :
    TendstoUniformly
      (fun t x : ℝ ↦
        let u := Complex.exp (-2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x
        (4 * ‖u‖ ^ 2 - 2, 2 * u ^ 2))
      (fun _ : ℝ ↦ ((2 : ℝ), (2 : ℂ))) atTop := by
  refine tendstoUniformly_of_potentials_bound ?_
    ((eventually_ge_atTop T).mono fun t ht x ↦
      akhmedievLinearizedPotentials_pos_bound hθ₀ hθ₁ X ht x)
  have hexp : Tendsto (fun t : ℝ ↦ -akhmedievGrowth θ * (t - T)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop_of_neg
      (neg_neg_of_pos (akhmedievGrowth_pos hθ₀ hθ₁))
  have h0 := (Real.tendsto_exp_atBot.comp hexp).const_mul (96 / (1 - Real.sin θ) ^ 2)
  rw [mul_zero] at h0
  exact h0.congr' ((eventually_ge_atTop T).mono fun t ht ↦ by
    dsimp only [Function.comp_def]; rw [abs_of_nonneg (sub_nonneg.mpr ht)])

/-- Uniform spatial convergence as $t \to -\infty$ of $(4 \|u_-\|^2 - 2, 2 u_-^2)$ around
$u_-(t, x) = e^{2 i \theta} \tilde{u}_{\mathrm{AB}}$ to $(2, 2)$ (§2, Argument 1). -/
theorem tendstoUniformly_akhmedievLinearizedPotentials_atBot {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (X T : ℝ) :
    TendstoUniformly
      (fun t x : ℝ ↦
        let u := Complex.exp (2 * Complex.I * θ) * akhmedievShiftedBreather θ X T t x
        (4 * ‖u‖ ^ 2 - 2, 2 * u ^ 2))
      (fun _ : ℝ ↦ ((2 : ℝ), (2 : ℂ))) atBot := by
  refine tendstoUniformly_of_potentials_bound ?_
    ((eventually_le_atBot T).mono fun t ht x ↦
      akhmedievLinearizedPotentials_neg_bound hθ₀ hθ₁ X ht x)
  have hexp : Tendsto (fun t : ℝ ↦ akhmedievGrowth θ * (t - T)) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (-T) tendsto_id).const_mul_atBot
      (akhmedievGrowth_pos hθ₀ hθ₁)
  have h0 := (Real.tendsto_exp_atBot.comp hexp).const_mul (96 / (1 - Real.sin θ) ^ 2)
  rw [mul_zero] at h0
  exact h0.congr' ((eventually_le_atBot T).mono fun t ht ↦ by
    dsimp only [Function.comp_def]
    rw [abs_of_nonpos (sub_nonpos.mpr ht), mul_neg, neg_mul, neg_neg])

/-! ### 3. Concrete intended-domain parameter witness -/

/-- Joint non-vacuity and intended-domain witness for `norm_fputMultiBreather_zero_sub_one_le`
and `norm_fputMultiBreather_at_peak_sub_le` at $\phi = \pi / 4$ ($\sigma(\pi/4) = 2$) and
$\alpha_1 = \beta_1 = 1 / 10$, where $T^{(1)} = \frac{1}{2}\log 20 > 0$,
$\Delta T = \log 20 > 0$, and $t^{(0)} = -\frac{1}{2}\log 20 < 0$. -/
theorem fputMultiBreather_intended_domain_witness :
    let φ : ℝ := Real.pi / 4
    let α₁ : ℂ := 1 / 10
    let β₁ : ℂ := 1 / 10
    (0 < φ ∧ φ < Real.pi / 2) ∧
      0 ≤ fputFirstTime φ α₁ ∧
      0 ≤ fputRecurrenceTime φ α₁ β₁ ∧
      fputAppearanceTime φ α₁ β₁ 0 ≤ 0 ∧
      (∀ (n : ℕ) (x : ℝ), ‖fputMultiBreather φ α₁ β₁ n 0 x - 1‖ ≤
        4 / (1 - Real.sin φ) *
          (Real.exp (akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ 0) +
            ∑ m ∈ Finset.Icc 1 n,
              Real.exp (-akhmedievGrowth φ * fputAppearanceTime φ α₁ β₁ m))) ∧
      (∀ {k n : ℕ}, k ≤ n →
        ‖fputMultiBreather φ α₁ β₁ n (fputAppearanceTime φ α₁ β₁ k)
            (fputAppearancePos φ α₁ β₁ k) -
          Complex.exp (Complex.I * fputPhase φ k +
              2 * Complex.I * fputAppearanceTime φ α₁ β₁ k) *
            ((1 + 2 * Real.sin φ : ℝ) : ℂ)‖ ≤
          (4 * n / (1 - Real.sin φ)) *
            Real.exp (-akhmedievGrowth φ * fputRecurrenceTime φ α₁ β₁)) := by
  intro φ α₁ β₁
  have hφ₀ : 0 < φ := by dsimp [φ]; positivity
  have hφ₁ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hσ : akhmedievGrowth φ = 2 := by
    dsimp [φ]; rw [akhmedievGrowth_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]; norm_num
  have hα : ‖α₁‖ = 1 / 10 := by
    dsimp [α₁]
    rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
  have ht₁ : fputFirstTime φ α₁ = 2⁻¹ * Real.log 20 := by
    rw [fputFirstTime_def, hσ, hα]; norm_num
  have hdT : fputRecurrenceTime φ α₁ β₁ = 2⁻¹ * Real.log 400 := by
    rw [fputRecurrenceTime_def, hσ, norm_mul, hα]; norm_num
  have ht₁_nn : 0 ≤ fputFirstTime φ α₁ := by
    rw [ht₁]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hdT_nn : 0 ≤ fputRecurrenceTime φ α₁ β₁ := by
    rw [hdT]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have ht₀_le : fputAppearanceTime φ α₁ β₁ 0 ≤ 0 := by
    rw [fputAppearanceTime_def, ht₁, hdT]
    have hlog_lt : Real.log 20 < Real.log 400 := Real.log_lt_log (by norm_num) (by norm_num)
    push_cast; linarith
  exact ⟨⟨hφ₀, hφ₁⟩, ht₁_nn, hdT_nn, ht₀_le,
    fun n x ↦ norm_fputMultiBreather_zero_sub_one_le hφ₀ hφ₁ n ht₀_le ht₁_nn hdT_nn x,
    fun hk ↦ norm_fputMultiBreather_at_peak_sub_le hφ₀ hφ₁ α₁ β₁ hk hdT_nn⟩

end Papers.arxiv_2011_11402
