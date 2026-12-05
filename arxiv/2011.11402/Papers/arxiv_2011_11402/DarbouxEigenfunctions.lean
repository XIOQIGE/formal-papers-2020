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

public import PaperLib.Analysis.PDE.DarbouxNLS
public import Papers.arxiv_2011_11402.ModulationSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Darboux Eigenfunctions and $D_\mu$-Jets for the Akhmediev Breather (`arXiv:2011.11402`)

Smooth real-$\mu$ spectral curve parametrization on $(-1, 1)$, ZS plane-wave seeds and
$D_\mu$-jets, Darboux AB `\eqref{AB1}`, dressed eigenfunctions `\eqref{def_chi_1}` and neutral
symmetries `(347)/(349)`, corrected `(404)–(420)` $D_\mu$-jets with erratum counterexamples,
branch-point eigenfunctions `(427)–(450)`, and parametric linearization bridge (§3.1–§3.2 of
Grinevich–Santini, `arXiv:2011.11402`). Standard Lean axioms only.

## Source correspondence & errata
- `(405)–(409)`, `(416)`, `(419)`: `\sinh(\theta)`/`\cosh(\theta)` miss factor `2` in `2\theta`
  (`abProj_single_theta_erratum`).
- `(420)`: `\cos(kx)` replaces `\cosh(2\theta)` (`abChiPlus₂_cos_erratum`).
- `(491)`: `\lambda=\lambda_1` misprints `\lambda=i` (`hasDerivAt_abBranchDressed_zero`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE PaperLib.PDE TauCeti
open scoped ContDiff Topology

/-! ### 1. Smooth real-$\mu$ parametrization on $(-1, 1)$ -/
/-- Spectral parameter $\lambda(\mu) = i\sqrt{1 - \mu^2}$ on the branch $\mu^2 = \lambda^2 + 1$. -/
def abCurveLam (μ : ℝ) : ℂ := Complex.I * Real.sqrt (1 - μ ^ 2)
lemma abCurveLam_def (μ : ℝ) : abCurveLam μ = Complex.I * Real.sqrt (1 - μ ^ 2) := by rfl
/-- Square-root branch $\sqrt{\mu - \lambda(\mu)} = e^{-i \arccos(\mu) / 2}$. -/
def abCurveSMinus (μ : ℝ) : ℂ := Complex.exp (-Complex.I * Real.arccos μ / 2)
lemma abCurveSMinus_def (μ : ℝ) :
    abCurveSMinus μ = Complex.exp (-Complex.I * Real.arccos μ / 2) := by rfl
/-- Square-root branch $\sqrt{\mu + \lambda(\mu)} = e^{i \arccos(\mu) / 2}$. -/
def abCurveSPlus (μ : ℝ) : ℂ := Complex.exp (Complex.I * Real.arccos μ / 2)
lemma abCurveSPlus_def (μ : ℝ) :
    abCurveSPlus μ = Complex.exp (Complex.I * Real.arccos μ / 2) := by rfl
@[simp, grind =] lemma abCurveSMinus_mul_sPlus (μ : ℝ) : abCurveSMinus μ * abCurveSPlus μ = 1 := by
  rw [abCurveSMinus_def, abCurveSPlus_def, ← Complex.exp_add]; convert Complex.exp_zero; ring
@[simp, grind =] lemma abCurveSPlus_mul_sMinus (μ : ℝ) : abCurveSPlus μ * abCurveSMinus μ = 1 := by
  rw [mul_comm, abCurveSMinus_mul_sPlus]
@[simp, grind =] lemma conj_abCurveLam (μ : ℝ) : starRingEnd ℂ (abCurveLam μ) = -abCurveLam μ := by
  rw [abCurveLam_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
theorem abCurveLam_sq_add_one {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    abCurveLam μ ^ 2 + 1 = (μ : ℂ) ^ 2 := by
  rw [abCurveLam_def, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by nlinarith [hμ.1, hμ.2])]; push_cast; ring
theorem abCurveSMinus_sq {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    abCurveSMinus μ ^ 2 = (μ : ℂ) - abCurveLam μ := by
  rw [abCurveSMinus_def, ← Complex.exp_nat_mul, show (2 : ℕ) * (-Complex.I * Real.arccos μ / 2) =
    ((-Real.arccos μ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  simp [Real.cos_arccos hμ.1 hμ.2, Real.sin_arccos, abCurveLam_def]; ring
theorem abCurveSPlus_sq {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    abCurveSPlus μ ^ 2 = (μ : ℂ) + abCurveLam μ := by
  rw [abCurveSPlus_def, ← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * Real.arccos μ / 2) =
    (Real.arccos μ : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  simp [Real.cos_arccos hμ.1 hμ.2, Real.sin_arccos, abCurveLam_def]; ring
lemma abCurveLam_ne_zero {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) : abCurveLam μ ≠ 0 := mul_ne_zero
  Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [hμ.1, hμ.2])).ne')
theorem abCurveLam_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    abCurveLam (Real.cos φ) = Complex.I * Real.sin φ := by
  rw [abCurveLam_def, ← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hφ₀ hφ₁)]
theorem abCurveSMinus_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) : abCurveSMinus (Real.cos φ) =
    Complex.exp (-Complex.I * φ / 2) := by rw [abCurveSMinus_def, Real.arccos_cos hφ₀ hφ₁]
theorem abCurveSPlus_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) : abCurveSPlus (Real.cos φ) =
    Complex.exp (Complex.I * φ / 2) := by rw [abCurveSPlus_def, Real.arccos_cos hφ₀ hφ₁]
@[simp, grind =] lemma abCurveLam_zero : abCurveLam 0 = Complex.I := by simp [abCurveLam_def]
@[simp, grind =] lemma abCurveSMinus_zero : abCurveSMinus 0 = Complex.exp (-Complex.I * Real.pi / 4)
  := by rw [abCurveSMinus_def, Real.arccos_zero]; congr 1; push_cast; ring
@[simp, grind =] lemma abCurveSPlus_zero : abCurveSPlus 0 = Complex.exp (Complex.I * Real.pi / 4)
  := by rw [abCurveSPlus_def, Real.arccos_zero]; congr 1; push_cast; ring
theorem contDiffAt_abCurveLam {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (n : ℕ∞ω) :
    ContDiffAt ℝ n abCurveLam μ := contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp
  μ ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by dsimp; nlinarith [hμ.1, hμ.2])))
private lemma contDiffAt_exp_arccos {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (n : ℕ∞ω) (c : ℂ) :
    ContDiffAt ℝ n (fun ν ↦ Complex.exp (c * (Real.arccos ν : ℂ) / 2)) μ :=
  ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp μ
    (Real.contDiffAt_arccos (by linarith [hμ.1]) (by linarith [hμ.2])))).div_const 2).cexp
theorem contDiffAt_abCurveSMinus {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (n : ℕ∞ω) :
    ContDiffAt ℝ n abCurveSMinus μ := contDiffAt_exp_arccos hμ n (-Complex.I)
theorem contDiffAt_abCurveSPlus {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (n : ℕ∞ω) :
    ContDiffAt ℝ n abCurveSPlus μ := contDiffAt_exp_arccos hμ n Complex.I
theorem hasDerivAt_abCurveLam {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) :
    HasDerivAt abCurveLam ((μ : ℂ) / abCurveLam μ) μ := by
  have hpos : 0 < 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  refine (((Real.hasDerivAt_sqrt hpos.ne').comp μ ((hasDerivAt_const μ (1 : ℝ)).fun_sub
    (hasDerivAt_pow 2 μ))).ofReal_comp.const_mul Complex.I).congr_deriv ?_
  rw [abCurveLam_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne', Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq]
private lemma hasDerivAt_exp_arccos {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (c : ℂ) :
    HasDerivAt (fun ν ↦ Complex.exp (c * (Real.arccos ν : ℂ) / 2))
      ((c / (2 * Complex.I)) * Complex.exp (c * (Real.arccos μ : ℂ) / 2) / abCurveLam μ) μ := by
  have hsc : (Real.sqrt (1 - μ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [hμ.1, hμ.2])).ne'
  have harg : HasDerivAt (fun ν ↦ c * (Real.arccos ν : ℂ) / 2)
      (c / (2 * Complex.I) / abCurveLam μ) μ :=
    (((Real.hasDerivAt_arccos (by linarith [hμ.1])
      (by linarith [hμ.2])).ofReal_comp.const_mul c).div_const 2).congr_deriv (by
      rw [abCurveLam_def]; push_cast; field_simp [hsc, Complex.I_ne_zero]
      linear_combination -c * Complex.I_sq)
  exact ((Complex.hasDerivAt_exp _).comp μ harg).congr_deriv (by ring)
theorem hasDerivAt_abCurveSMinus {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) :
    HasDerivAt abCurveSMinus (-abCurveSMinus μ / (2 * abCurveLam μ)) μ :=
  (hasDerivAt_exp_arccos hμ (-Complex.I)).congr_deriv
    (by rw [abCurveSMinus_def]; field_simp [abCurveLam_ne_zero hμ, Complex.I_ne_zero])
theorem hasDerivAt_abCurveSPlus {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) :
    HasDerivAt abCurveSPlus (abCurveSPlus μ / (2 * abCurveLam μ)) μ :=
  (hasDerivAt_exp_arccos hμ Complex.I).congr_deriv
    (by rw [abCurveSPlus_def]; field_simp [abCurveLam_ne_zero hμ, Complex.I_ne_zero])

/-! ### 2. Background seeds `\eqref{def_psi_0}`, $\vec q(\mu)$, $\vec r(\mu)$, and `(382)–(388)` -/
/-- Positive plane-wave background ZS eigenfunction $\vec\psi_0^+(\mu; t, x)$. -/
def abSeedPlus (μ t x : ℝ) : Fin 2 → ℂ :=
  zsPlaneWaveSeedPlus (abCurveLam μ) μ (abCurveSMinus μ) (abCurveSPlus μ) t x
lemma abSeedPlus_def (μ t x : ℝ) : abSeedPlus μ t x =
    zsPlaneWaveSeedPlus (abCurveLam μ) μ (abCurveSMinus μ) (abCurveSPlus μ) t x := by rfl
/-- Negative plane-wave background ZS eigenfunction $\vec\psi_0^-(\mu; t, x)$. -/
def abSeedMinus (μ t x : ℝ) : Fin 2 → ℂ :=
  zsPlaneWaveSeedMinus (abCurveLam μ) μ (abCurveSMinus μ) (abCurveSPlus μ) t x
lemma abSeedMinus_def (μ t x : ℝ) : abSeedMinus μ t x =
    zsPlaneWaveSeedMinus (abCurveLam μ) μ (abCurveSMinus μ) (abCurveSPlus μ) t x := by rfl
/-- Sum background eigenfunction $\vec q(\mu) = \vec\psi_0^+ + \vec\psi_0^-$. -/
def abSeedQ (μ t x : ℝ) : Fin 2 → ℂ := abSeedPlus μ t x + abSeedMinus μ t x
lemma abSeedQ_def (μ t x : ℝ) : abSeedQ μ t x = abSeedPlus μ t x + abSeedMinus μ t x := by rfl
/-- Difference background eigenfunction $\vec r(\mu) = \vec\psi_0^+ - \vec\psi_0^-$. -/
def abSeedR (μ t x : ℝ) : Fin 2 → ℂ := abSeedPlus μ t x - abSeedMinus μ t x
lemma abSeedR_def (μ t x : ℝ) : abSeedR μ t x = abSeedPlus μ t x - abSeedMinus μ t x := by rfl
theorem abSeedQ_cos_eq_akhmedievDarbouxSeed {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (t x : ℝ) : abSeedQ (Real.cos φ) t x = akhmedievDarbouxSeed φ t x := by
  rw [abSeedQ_def, abSeedPlus_def, abSeedMinus_def, akhmedievDarbouxSeed_def,
    abCurveLam_cos hφ₀ hφ₁, abCurveSMinus_cos hφ₀ hφ₁, abCurveSPlus_cos hφ₀ hφ₁]
theorem isShiftedZSLaxEigenfunction_abSeedPlus {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (abCurveLam μ) (abSeedPlus μ) :=
  isShiftedZSLaxEigenfunction_planeWaveSeedPlus
    (abCurveSMinus_sq hμ) (abCurveSPlus_sq hμ) (abCurveSMinus_mul_sPlus μ)
theorem isShiftedZSLaxEigenfunction_abSeedMinus {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (abCurveLam μ) (abSeedMinus μ) :=
  isShiftedZSLaxEigenfunction_planeWaveSeedMinus
    (abCurveSMinus_sq hμ) (abCurveSPlus_sq hμ) (abCurveSMinus_mul_sPlus μ)
theorem isShiftedZSLaxEigenfunction_abSeedQ {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (abCurveLam μ) (abSeedQ μ) :=
  (isShiftedZSLaxEigenfunction_abSeedPlus hμ).add (isShiftedZSLaxEigenfunction_abSeedMinus hμ)
theorem isShiftedZSLaxEigenfunction_abSeedR {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (abCurveLam μ) (abSeedR μ) :=
  (isShiftedZSLaxEigenfunction_abSeedPlus hμ).sub (isShiftedZSLaxEigenfunction_abSeedMinus hμ)
/-- First $\mu$-derivative $D_\mu \theta(\mu; t, x)$ of the plane-wave phase. -/
def abPhaseDeriv₁ (μ t x : ℝ) : ℂ :=
  Complex.I * x + 2 * Complex.I * (abCurveLam μ + (μ : ℂ) ^ 2 / abCurveLam μ) * t
lemma abPhaseDeriv₁_def (μ t x : ℝ) : abPhaseDeriv₁ μ t x =
    Complex.I * x + 2 * Complex.I * (abCurveLam μ + (μ : ℂ) ^ 2 / abCurveLam μ) * t := by rfl
/-- Second $\mu$-derivative $D_\mu^2 \theta(\mu; t, x)$ of the plane-wave phase. -/
def abPhaseDeriv₂ (μ t : ℝ) : ℂ :=
  2 * Complex.I * t * (3 * (μ : ℂ) / abCurveLam μ - (μ : ℂ) ^ 3 / abCurveLam μ ^ 3)
lemma abPhaseDeriv₂_def (μ t : ℝ) : abPhaseDeriv₂ μ t =
    2 * Complex.I * t * (3 * (μ : ℂ) / abCurveLam μ - (μ : ℂ) ^ 3 / abCurveLam μ ^ 3) := by rfl
private lemma hasDerivAt_ofReal_id (μ : ℝ) : HasDerivAt (fun ν : ℝ ↦ (ν : ℂ)) 1 μ := by
  simpa using (hasDerivAt_id μ).ofReal_comp
theorem hasDerivAt_abPlaneWavePhase {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ zsPlaneWavePhase (abCurveLam ν) ν t x) (abPhaseDeriv₁ μ t x) μ := by
  simp only [zsPlaneWavePhase_def]
  refine ((((hasDerivAt_ofReal_id μ).const_mul Complex.I).mul_const (x : ℂ)).fun_add
    ((((hasDerivAt_ofReal_id μ).const_mul (2 * Complex.I)).fun_mul
      (hasDerivAt_abCurveLam hμ)).mul_const (t : ℂ))).congr_deriv ?_
  rw [abPhaseDeriv₁_def]; ring
theorem hasDerivAt_abPhaseDeriv₁ {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abPhaseDeriv₁ ν t x) (abPhaseDeriv₂ μ t) μ := by
  have hlam := hasDerivAt_abCurveLam hμ; have hne := abCurveLam_ne_zero hμ
  simp only [abPhaseDeriv₁_def]
  refine ((hasDerivAt_const μ _).fun_add (((hlam.fun_add (((hasDerivAt_ofReal_id μ).fun_pow
    2).fun_div hlam hne)).const_mul _).mul_const _)).congr_deriv
    (by rw [abPhaseDeriv₂_def]; field_simp [hne]; ring)
private lemma hasDerivAt_finTwo {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {μ : ℝ}
    (h0 : HasDerivAt (fun ν ↦ f ν 0) (f' 0) μ) (h1 : HasDerivAt (fun ν ↦ f ν 1) (f' 1) μ) :
    HasDerivAt f f' μ := by
  rw [hasDerivAt_iff_hasFDerivAt] at h0 h1 ⊢
  exact ((hasFDerivAt_pi (φ' := fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i))).mpr
    fun i ↦ by fin_cases i <;> assumption).congr_fderiv
    (ContinuousLinearMap.ext fun r ↦ by ext i; fin_cases i <;> simp)
private lemma hasDerivAt_apply_finTwo {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {μ : ℝ}
    (hf : HasDerivAt f f' μ) (i : Fin 2) : HasDerivAt (fun ν ↦ f ν i) (f' i) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
    μ hf
private lemma hasDerivAt_vecTwo {a b : ℝ → ℂ} {a' b' : ℂ} {μ : ℝ} (ha : HasDerivAt a a' μ)
    (hb : HasDerivAt b b' μ) : HasDerivAt (fun ν ↦ ![a ν, b ν]) ![a', b'] μ :=
  hasDerivAt_finTwo (by simpa using ha) (by simpa using hb)
private lemma hasDerivAt_abSeed_pm {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abSeedPlus ν t x) ((1 / (2 * abCurveLam μ)) •
        ![-abSeedPlus μ t x 0, abSeedPlus μ t x 1] + abPhaseDeriv₁ μ t x • abSeedPlus μ t x) μ ∧
      HasDerivAt (fun ν ↦ abSeedMinus ν t x) ((1 / (2 * abCurveLam μ)) •
        ![abSeedMinus μ t x 0, -abSeedMinus μ t x 1] -
        abPhaseDeriv₁ μ t x • abSeedMinus μ t x) μ := by
  have hp := ((Complex.hasDerivAt_exp _).comp μ (hasDerivAt_abPlaneWavePhase hμ t x)).congr_deriv
    (mul_comm _ _)
  have hm := ((Complex.hasDerivAt_exp _).comp μ
    (hasDerivAt_abPlaneWavePhase hμ t x).neg).congr_deriv (mul_comm _ _)
  have hne := abCurveLam_ne_zero hμ; have hsm := hasDerivAt_abCurveSMinus hμ
  have hsp := hasDerivAt_abCurveSPlus hμ; simp only [Function.comp_def, Pi.neg_def] at hp hm
  refine ⟨hasDerivAt_finTwo ?_ ?_, hasDerivAt_finTwo ?_ ?_⟩ <;> simp only [abSeedPlus_def,
    abSeedMinus_def, zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedPlus_apply_one,
    zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exacts [(hsm.fun_mul hp).congr_deriv (by field_simp [hne]),
    (hsp.fun_mul hp).congr_deriv (by field_simp [hne]),
    (hsp.fun_mul hm).congr_deriv (by field_simp [hne]; ring),
    (hsm.neg.fun_mul hm).congr_deriv (by simp only [Pi.neg_apply]; field_simp [hne]; ring)]
/-- First $D_\mu$-jet `(382)` of $\vec q(\mu; t, x)$ on $(-1, 1)$. -/
theorem hasDerivAt_abSeedQ {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abSeedQ ν t x) ((1 / (2 * abCurveLam μ)) •
      ![-abSeedR μ t x 0, abSeedR μ t x 1] + abPhaseDeriv₁ μ t x • abSeedR μ t x) μ := by
  refine ((hasDerivAt_abSeed_pm hμ t x).1.fun_add (hasDerivAt_abSeed_pm hμ t x).2).congr_deriv ?_
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, abSeedR_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring
/-- First $D_\mu$-jet `(384)` of $\vec r(\mu; t, x)$ on $(-1, 1)$. -/
theorem hasDerivAt_abSeedR {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abSeedR ν t x) ((1 / (2 * abCurveLam μ)) •
      ![-abSeedQ μ t x 0, abSeedQ μ t x 1] + abPhaseDeriv₁ μ t x • abSeedQ μ t x) μ := by
  refine ((hasDerivAt_abSeed_pm hμ t x).1.fun_sub (hasDerivAt_abSeed_pm hμ t x).2).congr_deriv ?_
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, abSeedQ_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring
/-- Second $D_\mu$-jet `(386)–(387)` of $\vec q(\mu; t, x)$ on $(-1, 1)$. -/
theorem hasDerivAt_abSeedQ_deriv {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ (1 / (2 * abCurveLam ν)) • ![-abSeedR ν t x 0, abSeedR ν t x 1] +
        abPhaseDeriv₁ ν t x • abSeedR ν t x)
      ((1 / (4 * abCurveLam μ ^ 2) + abPhaseDeriv₁ μ t x ^ 2) • abSeedQ μ t x -
        ((μ : ℂ) / (2 * abCurveLam μ ^ 3)) • ![-abSeedR μ t x 0, abSeedR μ t x 1] +
        (abPhaseDeriv₁ μ t x / abCurveLam μ) • ![-abSeedQ μ t x 0, abSeedQ μ t x 1] +
        abPhaseDeriv₂ μ t • abSeedR μ t x) μ := by
  have hne := abCurveLam_ne_zero hμ; have hr := hasDerivAt_abSeedR hμ t x
  have hc : HasDerivAt (fun ν ↦ 1 / (2 * abCurveLam ν)) (-(μ : ℂ) / (2 * abCurveLam μ ^ 3)) μ := by
    simpa only [one_div] using (((hasDerivAt_abCurveLam hμ).const_mul 2).fun_inv
      (mul_ne_zero two_ne_zero hne)).congr_deriv (by field_simp [hne])
  have hflipR := hasDerivAt_vecTwo (hasDerivAt_apply_finTwo hr 0).fun_neg
    (hasDerivAt_apply_finTwo hr 1)
  refine ((hc.smul hflipR).fun_add ((hasDerivAt_abPhaseDeriv₁ hμ t x).smul hr)).congr_deriv ?_
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hne] <;> ring

/-! ### 3. Darboux AB `\eqref{AB1}`, dressed eigenfunctions, and `(347)/(349)` -/
/-- Darboux-dressed background-shifted Akhmediev breather potential `\eqref{AB1}`. -/
def abDarbouxProfile (φ t x : ℝ) : ℂ :=
  zsDarbouxPotential (Complex.I * Real.sin φ) 1 (akhmedievDarbouxSeed φ t x)
lemma abDarbouxProfile_def (φ t x : ℝ) : abDarbouxProfile φ t x =
    zsDarbouxPotential (Complex.I * Real.sin φ) 1 (akhmedievDarbouxSeed φ t x) := by rfl
private lemma abDarbouxDenom_eq_four_cosh_sub (φ t x : ℝ) :
    (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ) = 4 * (Real.cosh (akhmedievGrowth φ * t) -
      Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x)) := by
  rw [zsSpinorNormSq_akhmedievDarbouxSeed]; push_cast; ring_nf; simp [Complex.I_sq]
/-- Exact denominator formulas `(334)` for `akhmedievDarbouxSeed φ t x`. -/
theorem abDarbouxDenom_eq_explicit {φ : ℝ} (hcos : Real.cos φ ≠ 0) (t x : ℝ) :
    (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ) =
        4 * (Real.cosh (akhmedievGrowth φ * t) -
          Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x)) ∧
      (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ) =
        (2 / (akhmedievWavenumber φ : ℂ)) * (2 * akhmedievWavenumber φ *
          Real.cosh (akhmedievGrowth φ * t) +
          akhmedievGrowth φ * Real.sin (akhmedievWavenumber φ * x)) := by
  have hcosc : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  refine ⟨abDarbouxDenom_eq_four_cosh_sub φ t x, ?_⟩
  rw [abDarbouxDenom_eq_four_cosh_sub, akhmedievGrowth_eq_four_sin_cos, akhmedievWavenumber_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hcosc]; ring_nf; simp [Complex.I_sq]
/-- Explicit Akhmediev breather quotient `(330)` for `abDarbouxProfile`. -/
theorem abDarbouxProfile_eq_explicit {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abDarbouxProfile φ t x =
      let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
      let k := akhmedievWavenumber φ; let sigma := akhmedievGrowth φ
      ((lam1 ^ 2 + mu1 ^ 2) * Real.cosh (sigma * t) + Complex.I * lam1 * Real.sin (k * x) +
        2 * mu1 * lam1 * Real.sinh (sigma * t)) /
        (Real.cosh (sigma * t) - Complex.I * lam1 * Real.sin (k * x)) := by
  rw [abDarbouxProfile_def, zsDarbouxPotential_akhmedievDarbouxSeed hφ₀ hφ₁,
    show Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 by
      rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq φ, Real.sin_two_mul]
  push_cast; congr 1 <;> (ring_nf; simp only [Complex.I_sq]; ring)
theorem abDarbouxProfile_shift_quarter_period {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) : abDarbouxProfile φ t (x - (Real.pi / Real.cos φ) / 4) =
      akhmedievShiftedBreather φ 0 0 t x := by
  rw [abDarbouxProfile_def, show (Real.pi / Real.cos φ) / 4 = Real.pi / (2 * akhmedievWavenumber φ)
    by rw [akhmedievWavenumber_def]; ring, zsDarbouxPotential_akhmedievDarbouxSeed_shift hφ₀ hφ₁]
private lemma conj_I_mul_sin (φ : ℝ) : starRingEnd ℂ (Complex.I * Real.sin φ) =
    -(Complex.I * Real.sin φ) := by rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
theorem isNLSSolution_shifted_abDarbouxProfile {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    IsNLSSolution 2 (fun s ↦ s - 1) (abDarbouxProfile φ) :=
  isShiftedNLSSolution_darbouxPotential (conj_I_mul_sin φ) isNLSSolution_const_one_shifted
    (fun t x h ↦ (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne' (by simp [h]))
    (isShiftedZSLaxEigenfunction_akhmedievDarbouxSeed φ)
/-- Darboux-dressed eigenfunction $\vec\chi_+(\mu) = \hat D(\lambda(\mu)) \vec q(\mu)$. -/
def abChiPlus (φ μ t x : ℝ) : Fin 2 → ℂ :=
  (zsDarbouxMatrix (abCurveLam μ) (Complex.I * Real.sin φ)
    (akhmedievDarbouxSeed φ t x)).mulVec (abSeedQ μ t x)
lemma abChiPlus_def (φ μ t x : ℝ) : abChiPlus φ μ t x =
    (zsDarbouxMatrix (abCurveLam μ) (Complex.I * Real.sin φ)
      (akhmedievDarbouxSeed φ t x)).mulVec (abSeedQ μ t x) := by rfl
/-- Darboux-dressed eigenfunction $\vec\chi_-(\mu) = \hat D(\lambda(\mu)) \vec r(\mu)$. -/
def abChiMinus (φ μ t x : ℝ) : Fin 2 → ℂ :=
  (zsDarbouxMatrix (abCurveLam μ) (Complex.I * Real.sin φ)
    (akhmedievDarbouxSeed φ t x)).mulVec (abSeedR μ t x)
lemma abChiMinus_def (φ μ t x : ℝ) : abChiMinus φ μ t x =
    (zsDarbouxMatrix (abCurveLam μ) (Complex.I * Real.sin φ)
      (akhmedievDarbouxSeed φ t x)).mulVec (abSeedR μ t x) := by rfl
theorem isShiftedZSLaxEigenfunction_abChiPlus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (abDarbouxProfile φ) (abCurveLam μ) (abChiPlus φ μ) :=
  isShiftedZSLaxEigenfunction_darboux (conj_I_mul_sin φ) (fun _ ↦ differentiable_const _)
    (fun t x h ↦ (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne' (by simp [h]))
    (isShiftedZSLaxEigenfunction_akhmedievDarbouxSeed φ) (isShiftedZSLaxEigenfunction_abSeedQ hμ)
theorem isShiftedZSLaxEigenfunction_abChiMinus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (abDarbouxProfile φ) (abCurveLam μ) (abChiMinus φ μ) :=
  isShiftedZSLaxEigenfunction_darboux (conj_I_mul_sin φ) (fun _ ↦ differentiable_const _)
    (fun t x h ↦ (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne' (by simp [h]))
    (isShiftedZSLaxEigenfunction_akhmedievDarbouxSeed φ) (isShiftedZSLaxEigenfunction_abSeedR hμ)
@[simp, grind =] theorem abChiPlus_eval_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (t x : ℝ) : abChiPlus φ (Real.cos φ) t x = 0 := by
  rw [abChiPlus_def, abCurveLam_cos hφ₀ hφ₁, abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀ hφ₁,
    zsDarbouxMatrix_self_mulVec_self]
/-- Zeroth-order dressed eigenfunction $\vec\chi_-^{(0)} = \vec\chi_-(\cos\phi)$. -/
def abChiMinus₀ (φ t x : ℝ) : Fin 2 → ℂ := abChiMinus φ (Real.cos φ) t x
lemma abChiMinus₀_def (φ t x : ℝ) : abChiMinus₀ φ t x = abChiMinus φ (Real.cos φ) t x := by rfl
private lemma zsDarbouxMatrix_mulVec_eq (lam lam1 : ℂ) (q v : Fin 2 → ℂ) :
    (zsDarbouxMatrix lam lam1 q).mulVec v = (lam - lam1) • v +
      (2 * lam1 * (-q 1 * v 0 + q 0 * v 1) / (zsSpinorNormSq q : ℂ)) • zsSpinorConj q := by
  by_cases hq : q = 0
  · subst hq; simp [zsDarbouxMatrix_eq_proj, Matrix.smul_mulVec]
  · have hne : (zsSpinorNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_ne_zero hq)
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj] <;> field_simp [hne] <;>
      rw [ofReal_zsSpinorNormSq q] <;> ring
private lemma abCosSeed_decomp {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    let q₀ := akhmedievDarbouxSeed φ t x; let r₀ := abSeedR (Real.cos φ) t x
    let s := Complex.exp (Complex.I * φ / 2)
    let e := Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x)
    q₀ 0 = s⁻¹ * e + s * e⁻¹ ∧ q₀ 1 = s * e - s⁻¹ * e⁻¹ ∧ r₀ 0 = s⁻¹ * e - s * e⁻¹ ∧
      r₀ 1 = s * e + s⁻¹ * e⁻¹ ∧ s⁻¹ ^ 2 = (Real.cos φ : ℂ) - Complex.I * Real.sin φ ∧
      s ^ 2 = (Real.cos φ : ℂ) + Complex.I * Real.sin φ := by
  intro q₀ r₀ s e
  have hsi : Complex.exp (-Complex.I * φ / 2) = s⁻¹ := by
    dsimp [s]; rw [← Complex.exp_neg]; congr 1; ring
  have hbd : Real.cos φ ∈ Icc (-1) 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hs1 := abCurveSMinus_sq hbd; have hs2 := abCurveSPlus_sq hbd
  rw [abCurveSMinus_cos hφ₀ hφ₁, hsi, abCurveLam_cos hφ₀ hφ₁] at hs1
  rw [abCurveSPlus_cos hφ₀ hφ₁, abCurveLam_cos hφ₀ hφ₁] at hs2
  refine ⟨?_, ?_, ?_, ?_, hs1, hs2⟩ <;> simp only [q₀, r₀, akhmedievDarbouxSeed_def, abSeedR_def,
    abSeedPlus_def, abSeedMinus_def, abCurveSMinus_cos hφ₀ hφ₁, abCurveSPlus_cos hφ₀ hφ₁,
    abCurveLam_cos hφ₀ hφ₁, Pi.add_apply, Pi.sub_apply, zsPlaneWaveSeedPlus_apply_zero,
    zsPlaneWaveSeedPlus_apply_one, zsPlaneWaveSeedMinus_apply_zero,
    zsPlaneWaveSeedMinus_apply_one, Complex.exp_neg, hsi] <;> dsimp only [s, e] <;> ring
private lemma abProjMinus_cos_eq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    -akhmedievDarbouxSeed φ t x 1 * abSeedR (Real.cos φ) t x 0 +
      akhmedievDarbouxSeed φ t x 0 * abSeedR (Real.cos φ) t x 1 = 4 * Real.cos φ := by
  obtain ⟨hq0, hq1, hr0, hr1, hs1, hs2⟩ := abCosSeed_decomp hφ₀ hφ₁ t x; rw [hq0, hq1, hr0, hr1]
  have h1 : Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) *
      (Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  linear_combination 2 * ((Complex.exp (Complex.I * φ / 2))⁻¹ ^ 2 +
    Complex.exp (Complex.I * φ / 2) ^ 2) * h1 + 2 * (hs1 + hs2)
/-- Spinor formula `(415)` for $\vec\chi_-^{(0)}$ at $\mu = \cos\phi$ ($\phi \in [0, \pi]$). -/
theorem abChiMinus₀_eq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    abChiMinus₀ φ t x =
      (8 * (Complex.I * Real.sin φ) * Real.cos φ /
        (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) •
        zsSpinorConj (akhmedievDarbouxSeed φ t x) := by
  rw [abChiMinus₀_def, abChiMinus_def, zsDarbouxMatrix_mulVec_eq, abCurveLam_cos hφ₀ hφ₁,
    sub_self, zero_smul, zero_add, abProjMinus_cos_eq hφ₀ hφ₁]; congr 1; ring
private lemma abCosPhase_identities {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    let q₀ := akhmedievDarbouxSeed φ t x; let k := akhmedievWavenumber φ
    let σ := akhmedievGrowth φ; let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
    q₀ 0 ^ 2 + starRingEnd ℂ (q₀ 1) ^ 2 = 4 * Real.cos (k * x) * (mu1 * Real.cosh (σ * t) +
        lam1 * Real.sinh (σ * t)) ∧ starRingEnd ℂ (q₀ 1) ^ 2 - q₀ 0 ^ 2 =
      -4 * (1 - Complex.I * Real.sin (k * x) * (mu1 * Real.sinh (σ * t) +
        lam1 * Real.cosh (σ * t))) ∧ ((‖q₀ 0‖ ^ 2 : ℝ) : ℂ) - ((‖q₀ 1‖ ^ 2 : ℝ) : ℂ) =
      4 * mu1 * Real.cos (k * x) ∧ q₀ 0 * starRingEnd ℂ (q₀ 1) =
      -2 * (lam1 * Real.cosh (σ * t) + Complex.I * Real.sin (k * x) + mu1 * Real.sinh (σ * t)) := by
  intro q₀ k σ lam1 mu1; let s := Complex.exp (Complex.I * φ / 2)
  let a := Complex.exp (Complex.I * ((k * x / 2 : ℝ) : ℂ))
  let b := Complex.exp (-((σ * t / 2 : ℝ) : ℂ))
  have hs : s ≠ 0 := Complex.exp_ne_zero _; have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hq0, hq1, _, _, hs1, hs2⟩ := abCosSeed_decomp hφ₀ hφ₁ t x
  change q₀ 0 = _ at hq0; change q₀ 1 = _ at hq1
  have he1 : Complex.exp (zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) = a * b := by
    dsimp only [a, b, k, σ]; rw [← Complex.exp_add, zsPlaneWavePhase_def, akhmedievWavenumber_def,
      akhmedievGrowth_eq_four_sin_cos]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf; simp [Complex.I_sq]; ring
  rw [he1, show Complex.exp (Complex.I * φ / 2) = s from rfl] at hq0 hq1
  have hce {z : ℂ} (hz : starRingEnd ℂ z = -z) : starRingEnd ℂ (Complex.exp z) = (Complex.exp z)⁻¹
    := by rw [← Complex.exp_conj, hz, Complex.exp_neg]
  have hcs : starRingEnd ℂ s = s⁻¹ := hce (by simp [Complex.conj_I, map_ofNat]; ring)
  have hca : starRingEnd ℂ a = a⁻¹ := hce (by simp [Complex.conj_I, map_ofNat])
  have hcb : starRingEnd ℂ b = b := by
    dsimp [b]; rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  have hq1c : starRingEnd ℂ (q₀ 1) = s⁻¹ * (a⁻¹ * b) - s * (a * b⁻¹) := by
    rw [hq1]; simp only [map_sub, map_mul, map_inv₀, mul_inv, hcs, hca, hcb, inv_inv]
  have ha1 : a ^ 2 = (Real.cos (k * x) : ℂ) + (Real.sin (k * x) : ℂ) * Complex.I := by
    dsimp [a]; rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * ↑(k * x / 2)) =
      ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  have ha2 : a⁻¹ ^ 2 = (Real.cos (k * x) : ℂ) - (Real.sin (k * x) : ℂ) * Complex.I := by
    rw [← hca, ← map_pow, ha1]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hb1 : b ^ 2 = ((Real.exp (-(σ * t)) : ℝ) : ℂ) := by
    dsimp [b]; rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hb2 : b⁻¹ ^ 2 = ((Real.exp (σ * t) : ℝ) : ℂ) := by
    rw [inv_pow, hb1, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have hcos : (Real.cos (k * x) : ℂ) = (a ^ 2 + a⁻¹ ^ 2) / 2 := by rw [ha1, ha2]; ring
  have hsin : (Real.sin (k * x) : ℂ) = (a ^ 2 - a⁻¹ ^ 2) / (2 * Complex.I) := by
    rw [ha1, ha2]; field_simp [Complex.I_ne_zero]; ring
  have hch : (Real.cosh (σ * t) : ℂ) = (b⁻¹ ^ 2 + b ^ 2) / 2 :=
    by rw [hb1, hb2, Real.cosh_eq]; push_cast; ring
  have hsh : (Real.sinh (σ * t) : ℂ) = (b⁻¹ ^ 2 - b ^ 2) / 2 :=
    by rw [hb1, hb2, Real.sinh_eq]; push_cast; ring
  have hmu : mu1 = (s ^ 2 + s⁻¹ ^ 2) / 2 := by rw [hs1, hs2]; ring
  have hlam : lam1 = (s ^ 2 - s⁻¹ ^ 2) / 2 := by rw [hs1, hs2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq0, hq1c, hcos, hch, hsh, hmu, hlam]; field_simp [hs, ha, hb]; ring
  · rw [hq0, hq1c, hsin, hch, hsh, hmu, hlam]; field_simp [hs, ha, hb, Complex.I_ne_zero]; ring
  · simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [hq1c, hq0, hq1]; simp only [map_add, map_mul, map_inv₀, mul_inv, hcs, hca, hcb, inv_inv]
    rw [hcos, hmu]; field_simp [hs, ha, hb]; ring
  · rw [hq0, hq1c, hsin, hch, hsh, hmu, hlam]; field_simp [hs, ha, hb, Complex.I_ne_zero]; ring
private lemma abChiMinus₀_pair_prefactor {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    let c := 2 * (Complex.I * Real.sin φ) * Real.cos φ / (Real.cosh (akhmedievGrowth φ * t) -
      Complex.I * (Complex.I * Real.sin φ) * Real.sin (akhmedievWavenumber φ * x))
    abChiMinus₀ φ t x = c • zsSpinorConj (akhmedievDarbouxSeed φ t x) ∧ starRingEnd ℂ c = -c :=
  ⟨by rw [abChiMinus₀_eq hφ₀ hφ₁, abDarbouxDenom_eq_four_cosh_sub,
      show 8 * (Complex.I * Real.sin φ) * Real.cos φ = 4 * (2 * (Complex.I * Real.sin φ) *
        Real.cos φ) by ring, mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)],
    by simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring⟩
private lemma aknsPair_smul_conj {c : ℂ} (hc : starRingEnd ℂ c = -c) (q : Fin 2 → ℂ) :
    aknsPairPlus (c • zsSpinorConj q) (c • zsSpinorConj q) =
        c ^ 2 * (q 0 ^ 2 + starRingEnd ℂ (q 1) ^ 2) ∧
      aknsPairMinus (c • zsSpinorConj q) (c • zsSpinorConj q) =
        Complex.I * c ^ 2 * (starRingEnd ℂ (q 1) ^ 2 - q 0 ^ 2) := by
  simp only [aknsPairPlus_def, aknsPairMinus_def, Pi.smul_apply, smul_eq_mul,
    zsSpinorConj_apply_zero, zsSpinorConj_apply_one, map_mul, hc, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; exact ⟨by ring, by ring⟩
/-- Neutral squared-eigenfunction symmetry `(347)` for $\langle \chi_-^{(0)}, \chi_-^{(0)}
\rangle_+$. -/
theorem aknsPairPlus_abChiMinus₀_eq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) =
      let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ);
      16 * lam1 ^ 2 * mu1 ^ 2 * (Real.cos (akhmedievWavenumber φ * x) *
        (mu1 * Real.cosh (akhmedievGrowth φ * t) + lam1 * Real.sinh (akhmedievGrowth φ * t))) /
        (Real.cosh (akhmedievGrowth φ * t) -
          Complex.I * lam1 * Real.sin (akhmedievWavenumber φ * x)) ^ 2 := by
  obtain ⟨hchi, hc⟩ := abChiMinus₀_pair_prefactor hφ₀ hφ₁ t x
  rw [hchi, (aknsPair_smul_conj hc _).1, (abCosPhase_identities hφ₀ hφ₁ t x).1, div_pow]; ring
/-- Neutral squared-eigenfunction symmetry `(349)` for $\langle \chi_-^{(0)}, \chi_-^{(0)}
\rangle_-$. -/
theorem aknsPairMinus_abChiMinus₀_eq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x) =
      let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ);
      -16 * Complex.I * lam1 ^ 2 * mu1 ^ 2 *
        (1 - Complex.I * Real.sin (akhmedievWavenumber φ * x) *
          (mu1 * Real.sinh (akhmedievGrowth φ * t) + lam1 * Real.cosh (akhmedievGrowth φ * t))) /
        (Real.cosh (akhmedievGrowth φ * t) -
          Complex.I * lam1 * Real.sin (akhmedievWavenumber φ * x)) ^ 2 := by
  obtain ⟨hchi, hc⟩ := abChiMinus₀_pair_prefactor hφ₀ hφ₁ t x
  rw [hchi, (aknsPair_smul_conj hc _).2, (abCosPhase_identities hφ₀ hφ₁ t x).2.1, div_pow]; ring
private lemma abWavenumber_period_arg {φ : ℝ} (hcos : Real.cos φ ≠ 0) (x : ℝ) :
    akhmedievWavenumber φ * (x + Real.pi / Real.cos φ) = akhmedievWavenumber φ * x + 2 * Real.pi :=
  by rw [akhmedievWavenumber_def]; field_simp [hcos]
theorem periodic_aknsPairPlus_abChiMinus₀ {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hcos : Real.cos φ ≠ 0) (t : ℝ) : Function.Periodic
      (fun x ↦ aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)) (Real.pi / Real.cos φ) :=
  fun x ↦ by
    dsimp only; rw [aknsPairPlus_abChiMinus₀_eq hφ₀ hφ₁, aknsPairPlus_abChiMinus₀_eq hφ₀ hφ₁]
    simp only [abWavenumber_period_arg hcos x, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem periodic_aknsPairMinus_abChiMinus₀ {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hcos : Real.cos φ ≠ 0) (t : ℝ) : Function.Periodic
      (fun x ↦ aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)) (Real.pi / Real.cos φ) :=
  fun x ↦ by
    dsimp only; rw [aknsPairMinus_abChiMinus₀_eq hφ₀ hφ₁, aknsPairMinus_abChiMinus₀_eq hφ₀ hφ₁]
    simp only [abWavenumber_period_arg hcos x, Real.sin_add_two_pi]
private lemma abChiMinus₀_trig_amp_le (φ t : ℝ) :
    ‖(Real.cos φ : ℂ) * Real.cosh (akhmedievGrowth φ * t) +
      Complex.I * Real.sin φ * Real.sinh (akhmedievGrowth φ * t)‖ ≤
      Real.cosh (akhmedievGrowth φ * t) ∧
    ‖(Real.cos φ : ℂ) * Real.sinh (akhmedievGrowth φ * t) +
      Complex.I * Real.sin φ * Real.cosh (akhmedievGrowth φ * t)‖ ≤
      Real.cosh (akhmedievGrowth φ * t) := by
  set τ := akhmedievGrowth φ * t
  have hsh : Real.sinh τ ^ 2 ≤ Real.cosh τ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
  have hcs := Real.sin_sq_add_cos_sq φ
  constructor; all_goals
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero,
      zero_add, ← sq]
    exact Real.sqrt_le_iff.mpr ⟨(Real.cosh_pos τ).le,
      by nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ), hsh]⟩
private lemma abChiMinus₀_decay_bound {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {t x M : ℝ} (hM : 0 ≤ M) {z : ℂ} (hz : ‖z‖ ≤ M * Real.cosh (akhmedievGrowth φ * t)) :
    ‖16 * (Complex.I * Real.sin φ) ^ 2 * (Real.cos φ : ℂ) ^ 2 * z /
      ((Real.cosh (akhmedievGrowth φ * t) : ℂ) - Complex.I * (Complex.I * Real.sin φ) *
        Real.sin (akhmedievWavenumber φ * x)) ^ 2‖ ≤
      (32 * M * Real.sin φ ^ 2 * Real.cos φ ^ 2 / (1 - Real.sin φ) ^ 2) *
        Real.exp (-akhmedievGrowth φ * |t|) := by
  set σ := akhmedievGrowth φ; set k := akhmedievWavenumber φ
  have h1s : 0 < 1 - Real.sin φ := sub_pos.mpr (by
    nlinarith [sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩),
      Real.sin_sq_add_cos_sq φ, Real.sin_le_one φ])
  have hsn : 0 ≤ Real.sin φ := (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)).le
  have hch : 0 < Real.cosh (σ * t) := Real.cosh_pos _
  have hden_ge : (1 - Real.sin φ) * Real.cosh (σ * t) ≤
      ‖(Real.cosh (σ * t) : ℂ) - Complex.I * (Complex.I * Real.sin φ) * Real.sin (k * x)‖ := by
    rw [show (Real.cosh (σ * t) : ℂ) - Complex.I * (Complex.I * Real.sin φ) * Real.sin (k * x) =
        ((Real.cosh (σ * t) + Real.sin φ * Real.sin (k * x) : ℝ) : ℂ) by
      simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring_nf; simp [Complex.I_sq]]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (by nlinarith [Real.neg_one_le_sin (k * x), Real.one_le_cosh (σ * t)] :
      (1 - Real.sin φ) * Real.cosh (σ * t) ≤
        Real.cosh (σ * t) + Real.sin φ * Real.sin (k * x)).trans (le_abs_self _)
  have hnum : ‖16 * (Complex.I * Real.sin φ) ^ 2 * (Real.cos φ : ℂ) ^ 2 * z‖ ≤
      16 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (M * Real.cosh (σ * t)) := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]; exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hexp : (Real.cosh (σ * t))⁻¹ ≤ 2 * Real.exp (-σ * |t|) := by
    rw [show -σ * |t| = -|σ * t| by rw [abs_mul, abs_of_pos (akhmedievGrowth_pos hφ₀ hφ₁)]; ring,
      Real.exp_neg, ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (by positivity)
      (by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|σ * t|)])
  rw [norm_div, norm_pow]
  calc _ ≤ 16 * Real.sin φ ^ 2 * Real.cos φ ^ 2 * (M * Real.cosh (σ * t)) /
        ((1 - Real.sin φ) * Real.cosh (σ * t)) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ (by positivity) hden_ge 2)
    _ = (16 * M * Real.sin φ ^ 2 * Real.cos φ ^ 2 / (1 - Real.sin φ) ^ 2) * (Real.cosh (σ * t))⁻¹
      := by field_simp [h1s.ne', hch.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
theorem norm_aknsPairPlus_abChiMinus₀_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) : ‖aknsPairPlus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)‖ ≤
      (32 * Real.sin φ ^ 2 * Real.cos φ ^ 2 / (1 - Real.sin φ) ^ 2) *
        Real.exp (-akhmedievGrowth φ * |t|) := by
  rw [aknsPairPlus_abChiMinus₀_eq hφ₀.le (by linarith [Real.pi_pos])]; dsimp only
  simpa only [mul_one, one_mul] using abChiMinus₀_decay_bound hφ₀ hφ₁ zero_le_one (x := x) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (Real.abs_cos_le_one _) (abChiMinus₀_trig_amp_le φ t).1
      (norm_nonneg _) zero_le_one)
theorem norm_aknsPairMinus_abChiMinus₀_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (t x : ℝ) : ‖aknsPairMinus (abChiMinus₀ φ t x) (abChiMinus₀ φ t x)‖ ≤
      (64 * Real.sin φ ^ 2 * Real.cos φ ^ 2 / (1 - Real.sin φ) ^ 2) *
        Real.exp (-akhmedievGrowth φ * |t|) := by
  rw [aknsPairMinus_abChiMinus₀_eq hφ₀.le (by linarith [Real.pi_pos])]; dsimp only
  set w := Complex.I * Real.sin (akhmedievWavenumber φ * x) * ((Real.cos φ : ℂ) *
    Real.sinh (akhmedievGrowth φ * t) + Complex.I * Real.sin φ * Real.cosh (akhmedievGrowth φ * t))
  rw [show -16 * Complex.I * (Complex.I * Real.sin φ) ^ 2 * (Real.cos φ : ℂ) ^ 2 * (1 - w) =
    16 * (Complex.I * Real.sin φ) ^ 2 * (Real.cos φ : ℂ) ^ 2 * (-Complex.I * (1 - w)) by ring]
  have hw : ‖w‖ ≤ Real.cosh (akhmedievGrowth φ * t) := by
    simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul (Real.abs_sin_le_one _) (abChiMinus₀_trig_amp_le φ t).2
      (norm_nonneg _) zero_le_one
  simpa [show (32 : ℝ) * 2 = 64 by norm_num] using abChiMinus₀_decay_bound hφ₀ hφ₁ zero_le_two
    (x := x) (by linarith [norm_sub_le (1 : ℂ) w, norm_one (α := ℂ),
      Real.one_le_cosh (akhmedievGrowth φ * t)])

/-! ### 4. $D_\mu$-jets `(399)–(420)`, errata counterexamples, and branch-point `(427)–(450)` -/
/-- Darboux symplectic pairing $-q_2 q_1(\mu) + q_1 q_2(\mu)$ for `abSeedQ`. -/
def abProjPlus (φ μ t x : ℝ) : ℂ := -akhmedievDarbouxSeed φ t x 1 * abSeedQ μ t x 0 +
  akhmedievDarbouxSeed φ t x 0 * abSeedQ μ t x 1
lemma abProjPlus_def (φ μ t x : ℝ) : abProjPlus φ μ t x = -akhmedievDarbouxSeed φ t x 1 *
    abSeedQ μ t x 0 + akhmedievDarbouxSeed φ t x 0 * abSeedQ μ t x 1 := by rfl
/-- Darboux symplectic pairing $-q_2 r_1(\mu) + q_1 r_2(\mu)$ for `abSeedR`. -/
def abProjMinus (φ μ t x : ℝ) : ℂ := -akhmedievDarbouxSeed φ t x 1 * abSeedR μ t x 0 +
  akhmedievDarbouxSeed φ t x 0 * abSeedR μ t x 1
lemma abProjMinus_def (φ μ t x : ℝ) : abProjMinus φ μ t x = -akhmedievDarbouxSeed φ t x 1 *
    abSeedR μ t x 0 + akhmedievDarbouxSeed φ t x 0 * abSeedR μ t x 1 := by rfl
/-- Zeroth-order value `4 cos φ` of `abProjMinus` at $\mu = \cos\phi$. -/
def abProjMinus₀ (φ : ℝ) : ℂ := 4 * Real.cos φ
lemma abProjMinus₀_def (φ : ℝ) : abProjMinus₀ φ = 4 * Real.cos φ := by rfl
/-- Corrected first $D_\mu$-jet of `abProjMinus` at $\mu = \cos\phi$ (with $\sinh(2\theta)$). -/
def abProjMinus₁ (φ t x : ℝ) : ℂ := 2 * (1 + Complex.sinh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x) / (Complex.I * Real.sin φ))
lemma abProjMinus₁_def (φ t x : ℝ) : abProjMinus₁ φ t x = 2 * (1 + Complex.sinh (2 *
  zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) / (Complex.I * Real.sin φ)) := by rfl
/-- Corrected first $D_\mu$-jet of `abProjPlus` at $\mu = \cos\phi$ (with $\cosh(2\theta)$). -/
def abProjPlus₁ (φ t x : ℝ) : ℂ := 2 * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
  (Real.cos φ) t x) / (Complex.I * Real.sin φ) + 4 * Real.cos φ * abPhaseDeriv₁ (Real.cos φ) t x
lemma abProjPlus₁_def (φ t x : ℝ) : abProjPlus₁ φ t x = 2 * Complex.cosh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x) / (Complex.I * Real.sin φ) + 4 * Real.cos φ *
  abPhaseDeriv₁ (Real.cos φ) t x := by rfl
/-- Corrected second $D_\mu$-jet of `abProjPlus` at $\mu = \cos\phi$. -/
def abProjPlus₂ (φ t x : ℝ) : ℂ := -2 * Real.cos φ * Complex.cosh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x) / (Complex.I * Real.sin φ) ^ 3 + 2 * abProjMinus₁ φ
  t x * abPhaseDeriv₁ (Real.cos φ) t x + abProjMinus₀ φ * abPhaseDeriv₂ (Real.cos φ) t
lemma abProjPlus₂_def (φ t x : ℝ) : abProjPlus₂ φ t x = -2 * Real.cos φ * Complex.cosh (2 *
  zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) / (Complex.I * Real.sin φ) ^ 3 + 2 *
  abProjMinus₁ φ t x * abPhaseDeriv₁ (Real.cos φ) t x + abProjMinus₀ φ *
  abPhaseDeriv₂ (Real.cos φ) t := by rfl
private lemma cos_mem_Ioo {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) : Real.cos φ ∈ Ioo (-1) 1 :=
  have := Real.sin_pos_of_pos_of_lt_pi hφ₀ hφ₁; have := Real.sin_sq_add_cos_sq φ
  ⟨by nlinarith, by nlinarith⟩
private lemma sin_c_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) : (Real.sin φ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hφ₀ hφ₁).ne'
private lemma ilam_ne_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) : Complex.I * Real.sin φ ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (sin_c_ne_zero hφ₀ hφ₁)
theorem abProjPlus_eval_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    abProjPlus φ (Real.cos φ) t x = 0 := by
  rw [abProjPlus_def, abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀ hφ₁]; ring
theorem abProjMinus_eval_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    abProjMinus φ (Real.cos φ) t x = abProjMinus₀ φ := by
  rw [abProjMinus_def, abProjMinus₀_def, abProjMinus_cos_eq hφ₀ hφ₁]
private lemma abProj_cos_trig_identities {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t x : ℝ) :
    let q₀ := akhmedievDarbouxSeed φ t x; let r₀ := abSeedR (Real.cos φ) t x
    let θ := zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x
    q₀ 1 * r₀ 0 + q₀ 0 * r₀ 1 = 4 * Complex.cosh (2 * θ) ∧
      2 * q₀ 0 * q₀ 1 = 4 * Complex.sinh (2 * θ) + 4 * (Complex.I * Real.sin φ) := by
  intro q₀ r₀ θ; obtain ⟨hq0, hq1, hr0, hr1, hs1, hs2⟩ := abCosSeed_decomp hφ₀ hφ₁ t x
  have h2θ (z : ℂ) : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  have hch := Complex.two_cosh (2 * θ); have hsh := Complex.two_sinh (2 * θ)
  rw [h2θ, Complex.exp_neg, h2θ] at hch hsh
  refine ⟨?_, ?_⟩ <;> rw [show q₀ 0 = _ from hq0, show q₀ 1 = _ from hq1]
  · rw [show r₀ 0 = _ from hr0, show r₀ 1 = _ from hr1, show 4 * Complex.cosh (2 * θ) =
      2 * (2 * Complex.cosh (2 * θ)) by ring, hch]; field_simp [Complex.exp_ne_zero]; ring
  · rw [show 4 * Complex.sinh (2 * θ) + 4 * (Complex.I * Real.sin φ) =
      2 * (2 * Complex.sinh (2 * θ)) + 2 * (Complex.exp (Complex.I * φ / 2) ^ 2 -
        (Complex.exp (Complex.I * φ / 2))⁻¹ ^ 2) by rw [hs1, hs2]; ring, hsh]
    field_simp [Complex.exp_ne_zero]; ring
private lemma hasDerivAt_abProjPlus_Ioo {φ μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abProjPlus φ ν t x)
      (-akhmedievDarbouxSeed φ t x 1 * ((1 / (2 * abCurveLam μ)) * (-abSeedR μ t x 0) +
        abPhaseDeriv₁ μ t x * abSeedR μ t x 0) + akhmedievDarbouxSeed φ t x 0 *
        ((1 / (2 * abCurveLam μ)) * abSeedR μ t x 1 + abPhaseDeriv₁ μ t x * abSeedR μ t x 1))
      μ := by
  have hQ := hasDerivAt_abSeedQ hμ t x
  refine (((hasDerivAt_apply_finTwo hQ 0).const_mul _).fun_add
    ((hasDerivAt_apply_finTwo hQ 1).const_mul _)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
/-- Corrected first $D_\mu$-jet `(405)` (factor `2` in `\sinh(2\theta)`) at `\mu = \cos\phi`. -/
theorem hasDerivAt_abProjMinus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ abProjMinus φ μ t x) (abProjMinus₁ φ t x) (Real.cos φ) := by
  have hR := hasDerivAt_abSeedR (cos_mem_Ioo hφ₀ hφ₁) t x
  refine (((hasDerivAt_apply_finTwo hR 0).const_mul _).fun_add
    ((hasDerivAt_apply_finTwo hR 1).const_mul _)).congr_deriv ?_
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  simp only [abCurveLam_cos hφ₀.le hφ₁.le, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀.le hφ₁.le,
    abProjMinus₁_def]; field_simp [hne, hsin, Complex.I_ne_zero]
  linear_combination (abProj_cos_trig_identities hφ₀.le hφ₁.le t x).2
/-- Corrected first $D_\mu$-jet `(407)` (factor `2` in `\cosh(2\theta)`) at `\mu = \cos\phi`. -/
theorem hasDerivAt_abProjPlus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ abProjPlus φ μ t x) (abProjPlus₁ φ t x) (Real.cos φ) := by
  refine (hasDerivAt_abProjPlus_Ioo (cos_mem_Ioo hφ₀ hφ₁) t x).congr_deriv ?_
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  rw [abCurveLam_cos hφ₀.le hφ₁.le, abProjPlus₁_def]; field_simp [hne, hsin, Complex.I_ne_zero]
  linear_combination (abProj_cos_trig_identities hφ₀.le hφ₁.le t x).1 +
    2 * (Complex.I * Real.sin φ) * abPhaseDeriv₁ (Real.cos φ) t x *
      abProjMinus_cos_eq hφ₀.le hφ₁.le t x
/-- Corrected second $D_\mu$-jet `(408)–(409)` at `\mu = \cos\phi`. -/
theorem hasDerivAt_abProjPlus_deriv_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ deriv (fun ν ↦ abProjPlus φ ν t x) μ)
      (abProjPlus₂ φ t x) (Real.cos φ) := by
  have hQ' := hasDerivAt_abSeedQ_deriv (cos_mem_Ioo hφ₀ hφ₁) t x
  let q₀ := akhmedievDarbouxSeed φ t x
  refine ((((hasDerivAt_apply_finTwo hQ' 0).const_mul (-q₀ 1)).fun_add ((hasDerivAt_apply_finTwo
    hQ' 1).const_mul (q₀ 0))).congr_deriv ?_).congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds (cos_mem_Ioo hφ₀ hφ₁)) fun μ hμ ↦ by
      dsimp only; rw [(hasDerivAt_abProjPlus_Ioo hμ t x).deriv]
      simp only [q₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one])
  obtain ⟨h1, h2⟩ := abProj_cos_trig_identities hφ₀.le hφ₁.le t x
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  rw [abCurveLam_cos hφ₀.le hφ₁.le, abProjPlus₂_def, abProjMinus₁_def, abProjMinus₀_def]
  simp only [q₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀.le hφ₁.le]
  field_simp [hne, hsin, Complex.I_ne_zero]
  linear_combination -4 * (Real.cos φ : ℂ) * h1 + 8 * (Complex.I * Real.sin φ) ^ 2 *
    abPhaseDeriv₁ (Real.cos φ) t x * h2 + 8 * (Complex.I * Real.sin φ) ^ 3 *
    abPhaseDeriv₂ (Real.cos φ) t * abProjMinus_cos_eq hφ₀.le hφ₁.le t x
theorem iteratedDeriv_two_abProjPlus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    iteratedDeriv 2 (fun μ ↦ abProjPlus φ μ t x) (Real.cos φ) = abProjPlus₂ φ t x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_abProjPlus_deriv_cos hφ₀ hφ₁ t x).deriv
private lemma abPhase_pi_div_four :
    zsPlaneWavePhase (Complex.I * Real.sin (Real.pi / 4)) (Real.cos (Real.pi / 4)) 1 0 =
      ((-1 : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; norm_num
  simp only [zsPlaneWavePhase_def, Real.sin_pi_div_four, Real.cos_pi_div_four]
  push_cast; linear_combination (1 / 2 : ℂ) * Complex.I ^ 2 * hsq + Complex.I_sq
/-- Erratum counterexample for `(405)`: literal `\sinh(\theta)` differs from the true
`D_\mu abProjMinus` at `\phi = \pi/4, t = 1, x = 0`. -/
theorem abProj_single_theta_erratum :
    let φ := Real.pi / 4; let t := (1 : ℝ); let x := (0 : ℝ)
    let θ := zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x
    deriv (fun μ ↦ abProjMinus φ μ t x) (Real.cos φ) ≠
      2 * (1 + Complex.sinh θ / (Complex.I * Real.sin φ)) := by
  intro φ t x θ h; have hφ₀ : 0 < φ := by positivity
  have hφ₁ : φ < Real.pi := div_lt_self Real.pi_pos (by norm_num)
  have hθ := abPhase_pi_div_four; have hsin := sin_c_ne_zero hφ₀ hφ₁
  have hne := ilam_ne_zero hφ₀ hφ₁
  rw [(hasDerivAt_abProjMinus_cos hφ₀ hφ₁ t x).deriv, abProjMinus₁_def] at h
  dsimp only [θ] at h; rw [hθ, show (2 : ℂ) * ((-1 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by norm_num] at h
  simp_rw [← Complex.ofReal_sinh] at h
  have h2 := congrArg (· * (Complex.I * Real.sin φ))
    (add_left_cancel (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h))
  field_simp [hne, hsin, Complex.I_ne_zero] at h2
  exact absurd (Real.sinh_strictMono.injective (Complex.ofReal_inj.mp h2)) (by norm_num)
/-- Corrected first $D_\mu$-jet $\vec\chi_-^{(1)}$ at $\mu = \cos\phi$ (`(416)`). -/
def abChiMinus₁ (φ t x : ℝ) : Fin 2 → ℂ := (Real.cos φ / (Complex.I * Real.sin φ)) •
  abSeedR (Real.cos φ) t x + (4 * (Complex.I * Real.sin φ + Complex.sinh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x)) / (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ))
  • zsSpinorConj (akhmedievDarbouxSeed φ t x)
lemma abChiMinus₁_def (φ t x : ℝ) : abChiMinus₁ φ t x = (Real.cos φ / (Complex.I * Real.sin φ)) •
    abSeedR (Real.cos φ) t x + (4 * (Complex.I * Real.sin φ + Complex.sinh (2 * zsPlaneWavePhase
    (Complex.I * Real.sin φ) (Real.cos φ) t x)) /
    (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) •
    zsSpinorConj (akhmedievDarbouxSeed φ t x) := by rfl
/-- Corrected first $D_\mu$-jet $\vec\chi_+^{(1)}$ at $\mu = \cos\phi$ (`(419)`). -/
def abChiPlus₁ (φ t x : ℝ) : Fin 2 → ℂ := (Real.cos φ / (Complex.I * Real.sin φ)) •
  akhmedievDarbouxSeed φ t x + (4 * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
  (Real.cos φ) t x) / (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) •
  zsSpinorConj (akhmedievDarbouxSeed φ t x) + abPhaseDeriv₁ (Real.cos φ) t x • abChiMinus₀ φ t x
lemma abChiPlus₁_def (φ t x : ℝ) : abChiPlus₁ φ t x = (Real.cos φ / (Complex.I * Real.sin φ)) •
  akhmedievDarbouxSeed φ t x + (4 * Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ)
  (Real.cos φ) t x) / (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) • zsSpinorConj
  (akhmedievDarbouxSeed φ t x) + abPhaseDeriv₁ (Real.cos φ) t x • abChiMinus₀ φ t x := by rfl
/-- Corrected second $D_\mu$-jet $\vec\chi_+^{(2)}$ at $\mu = \cos\phi$ (`(420)`). -/
def abChiPlus₂ (φ t x : ℝ) : Fin 2 → ℂ := (-(1 / (Complex.I * Real.sin φ) ^ 3)) •
  akhmedievDarbouxSeed φ t x + (Real.cos φ / (Complex.I * Real.sin φ) ^ 2) • ![-abSeedR (Real.cos φ)
  t x 0, abSeedR (Real.cos φ) t x 1] - (4 * Real.cos φ * Complex.cosh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x) / ((Complex.I * Real.sin φ) ^ 2 * (zsSpinorNormSq
  (akhmedievDarbouxSeed φ t x) : ℂ))) • zsSpinorConj (akhmedievDarbouxSeed φ t x) +
  (2 * abPhaseDeriv₁ (Real.cos φ) t x) • abChiMinus₁ φ t x +
  abPhaseDeriv₂ (Real.cos φ) t • abChiMinus₀ φ t x
lemma abChiPlus₂_def (φ t x : ℝ) : abChiPlus₂ φ t x = (-(1 / (Complex.I * Real.sin φ) ^ 3)) •
  akhmedievDarbouxSeed φ t x + (Real.cos φ / (Complex.I * Real.sin φ) ^ 2) • ![-abSeedR (Real.cos φ)
  t x 0, abSeedR (Real.cos φ) t x 1] - (4 * Real.cos φ * Complex.cosh (2 * zsPlaneWavePhase
  (Complex.I * Real.sin φ) (Real.cos φ) t x) / ((Complex.I * Real.sin φ) ^ 2 * (zsSpinorNormSq
  (akhmedievDarbouxSeed φ t x) : ℂ))) • zsSpinorConj (akhmedievDarbouxSeed φ t x) + (2 *
  abPhaseDeriv₁ (Real.cos φ) t x) • abChiMinus₁ φ t x + abPhaseDeriv₂ (Real.cos φ) t •
  abChiMinus₀ φ t x := by rfl
private lemma abChiPlus_eq_decomp (φ μ t x : ℝ) : abChiPlus φ μ t x =
    (abCurveLam μ - Complex.I * Real.sin φ) • abSeedQ μ t x + (2 * (Complex.I * Real.sin φ) *
      abProjPlus φ μ t x / (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) •
      zsSpinorConj (akhmedievDarbouxSeed φ t x) := by
  rw [abChiPlus_def, zsDarbouxMatrix_mulVec_eq]; rfl
private lemma hasDerivAt_abDarboux_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi)
    {v : ℝ → Fin 2 → ℂ} {v' : Fin 2 → ℂ} {p : ℝ → ℂ} {p' : ℂ} (q : Fin 2 → ℂ)
    (hv : HasDerivAt v v' (Real.cos φ)) (hp : HasDerivAt p p' (Real.cos φ)) :
    HasDerivAt (fun μ ↦ (abCurveLam μ - Complex.I * Real.sin φ) • v μ +
        (2 * (Complex.I * Real.sin φ) * p μ / (zsSpinorNormSq q : ℂ)) • zsSpinorConj q)
      (((Real.cos φ : ℂ) / (Complex.I * Real.sin φ)) • v (Real.cos φ) +
        (2 * (Complex.I * Real.sin φ) * p' / (zsSpinorNormSq q : ℂ)) • zsSpinorConj q)
      (Real.cos φ) :=
  ((((hasDerivAt_abCurveLam (cos_mem_Ioo hφ₀ hφ₁)).sub_const (Complex.I * Real.sin φ)).smul
    hv).fun_add (((hp.const_mul (2 * (Complex.I * Real.sin φ))).div_const
    (zsSpinorNormSq q : ℂ)).smul_const (zsSpinorConj q))).congr_deriv
    (by rw [abCurveLam_cos hφ₀.le hφ₁.le, sub_self, zero_smul, zero_add])
/-- Corrected first $D_\mu$-jet `(416)` of `\vec\chi_-` at `\mu = \cos\phi`. -/
theorem hasDerivAt_abChiMinus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ abChiMinus φ μ t x) (abChiMinus₁ φ t x) (Real.cos φ) := by
  rw [show (fun μ ↦ abChiMinus φ μ t x) = _ from
    funext fun μ ↦ by rw [abChiMinus_def, zsDarbouxMatrix_mulVec_eq]]
  refine (hasDerivAt_abDarboux_cos hφ₀ hφ₁ _ (hasDerivAt_abSeedR (cos_mem_Ioo hφ₀ hφ₁) t x)
    (hasDerivAt_abProjMinus_cos hφ₀ hφ₁ t x)).congr_deriv ?_
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  rw [abChiMinus₁_def, abProjMinus₁_def]; congr 2; field_simp [hne, hsin, Complex.I_ne_zero]; ring
/-- Corrected first $D_\mu$-jet `(419)` of `\vec\chi_+` at `\mu = \cos\phi`. -/
theorem hasDerivAt_abChiPlus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ abChiPlus φ μ t x) (abChiPlus₁ φ t x) (Real.cos φ) := by
  rw [show (fun μ ↦ abChiPlus φ μ t x) = _ from funext fun μ ↦ abChiPlus_eq_decomp φ μ t x]
  refine (hasDerivAt_abDarboux_cos hφ₀ hφ₁ _ (hasDerivAt_abSeedQ (cos_mem_Ioo hφ₀ hφ₁) t x)
    (hasDerivAt_abProjPlus_cos hφ₀ hφ₁ t x)).congr_deriv ?_
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  rw [abChiPlus₁_def, abProjPlus₁_def, abChiMinus₀_eq hφ₀.le hφ₁.le,
    abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀.le hφ₁.le]
  simp only [smul_smul, add_assoc, ← add_smul]; congr 2
  field_simp [hne, hsin, Complex.I_ne_zero]; ring
private lemma hasDerivAt_abChiPlus_Ioo {φ μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abChiPlus φ ν t x) ((abCurveLam μ - Complex.I * Real.sin φ) •
        ((1 / (2 * abCurveLam μ)) • ![-abSeedR μ t x 0, abSeedR μ t x 1] +
          abPhaseDeriv₁ μ t x • abSeedR μ t x) + ((μ : ℂ) / abCurveLam μ) • abSeedQ μ t x +
      (2 * (Complex.I * Real.sin φ) * deriv (fun ν ↦ abProjPlus φ ν t x) μ /
        (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)) •
        zsSpinorConj (akhmedievDarbouxSeed φ t x)) μ := by
  have hP := hasDerivAt_abProjPlus_Ioo (φ := φ) hμ t x; rw [← hP.deriv] at hP
  rw [show (fun ν ↦ abChiPlus φ ν t x) = _ from funext fun ν ↦ abChiPlus_eq_decomp φ ν t x]
  exact (((hasDerivAt_abCurveLam hμ).sub_const (Complex.I * Real.sin φ)).smul
    (hasDerivAt_abSeedQ hμ t x)).fun_add (((hP.const_mul (2 * (Complex.I * Real.sin φ))).div_const
    (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)).smul_const _)
/-- Corrected second $D_\mu$-jet `(420)` of `\vec\chi_+` at `\mu = \cos\phi`. -/
theorem hasDerivAt_abChiPlus_deriv_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ) :
    HasDerivAt (fun μ ↦ deriv (fun ν ↦ abChiPlus φ ν t x) μ)
      (abChiPlus₂ φ t x) (Real.cos φ) := by
  have hμc := cos_mem_Ioo hφ₀ hφ₁; have hneμ := abCurveLam_ne_zero hμc
  have hlam' : HasDerivAt (fun ν : ℝ ↦ (ν : ℂ) / abCurveLam ν)
      (-1 / abCurveLam (Real.cos φ) ^ 3) (Real.cos φ) :=
    ((hasDerivAt_ofReal_id (Real.cos φ)).fun_div (hasDerivAt_abCurveLam hμc) hneμ).congr_deriv
      (by field_simp [hneμ]; linear_combination abCurveLam_sq_add_one ⟨hμc.1.le, hμc.2.le⟩)
  refine ((((((hasDerivAt_abCurveLam hμc).sub_const (Complex.I * Real.sin φ)).smul
    (hasDerivAt_abSeedQ_deriv hμc t x)).fun_add (hlam'.smul (hasDerivAt_abSeedQ hμc t x))).fun_add
    ((((hasDerivAt_abProjPlus_deriv_cos hφ₀ hφ₁ t x).const_mul (2 * (Complex.I * Real.sin
    φ))).div_const (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)).smul_const
    _)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hμc) fun μ hμ ↦ by
      dsimp only; rw [(hasDerivAt_abChiPlus_Ioo hμ t x).deriv]; rfl)).congr_deriv ?_
  rw [abCurveLam_cos hφ₀.le hφ₁.le, sub_self, zero_smul, zero_add,
    abSeedQ_cos_eq_akhmedievDarbouxSeed hφ₀.le hφ₁.le, abChiPlus₂_def, abChiMinus₁_def,
    abChiMinus₀_eq hφ₀.le hφ₁.le, abProjPlus₂_def, abProjMinus₁_def, abProjMinus₀_def]
  have hsin := sin_c_ne_zero hφ₀ hφ₁; have hne := ilam_ne_zero hφ₀ hφ₁
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hne, hsin, Complex.I_ne_zero] <;> ring
theorem iteratedDeriv_two_abChiPlus_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi) (t x : ℝ)
    (i : Fin 2) :
    iteratedDeriv 2 (fun μ ↦ abChiPlus φ μ t x i) (Real.cos φ) = abChiPlus₂ φ t x i := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hasDerivAt_apply_finTwo (hasDerivAt_abChiPlus_deriv_cos hφ₀ hφ₁ t x)
    i).congr_of_eventuallyEq ((Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
    (cos_mem_Ioo hφ₀ hφ₁)) fun _ hμ ↦ (hasDerivAt_abChiPlus_Ioo hμ t x).differentiableAt).mono
    fun _ hμ ↦ (hasDerivAt_apply_finTwo hμ.hasDerivAt i).deriv)).deriv
/-- Erratum counterexample for `(420)`: literal `\cos(kx)` instead of `\cosh(2\theta)` differs
from `iteratedDeriv 2 (abChiPlus φ · t x i) (Real.cos φ)` at `\phi = \pi/4, t = 1, x = 0`. -/
theorem abChiPlus₂_cos_erratum :
    let φ := Real.pi / 4; let t := (1 : ℝ); let x := (0 : ℝ)
    let q₀ := akhmedievDarbouxSeed φ t x
    let literal420 := (-(1 / (Complex.I * Real.sin φ) ^ 3)) • q₀ +
      (Real.cos φ / (Complex.I * Real.sin φ) ^ 2) •
        ![-abSeedR (Real.cos φ) t x 0, abSeedR (Real.cos φ) t x 1] -
      (4 * Real.cos φ * Real.cos (akhmedievWavenumber φ * x) / ((Complex.I * Real.sin φ) ^ 2 *
        (zsSpinorNormSq q₀ : ℂ))) • zsSpinorConj q₀ + (2 * abPhaseDeriv₁ (Real.cos φ) t x) •
        abChiMinus₁ φ t x + abPhaseDeriv₂ (Real.cos φ) t • abChiMinus₀ φ t x
    ∀ i : Fin 2, iteratedDeriv 2 (fun μ ↦ abChiPlus φ μ t x i) (Real.cos φ) ≠ literal420 i := by
  intro φ t x q₀ literal420 i heq; have hφ₀ : 0 < φ := by positivity
  have hφ₁ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hφπ : φ < Real.pi := by linarith
  rw [iteratedDeriv_two_abChiPlus_cos hφ₀ hφπ t x i, abChiPlus₂_def] at heq
  have hch_ne : Complex.cosh (2 * zsPlaneWavePhase (Complex.I * Real.sin φ) (Real.cos φ) t x) -
      (Real.cos (akhmedievWavenumber φ * x) : ℂ) ≠ 0 := by
    rw [abPhase_pi_div_four, show (2 : ℂ) * ((-1 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cosh, Real.cosh_neg, show x = 0 from rfl, mul_zero, Real.cos_zero]
    exact_mod_cast (show Real.cosh 2 - 1 ≠ 0 by
      rw [Real.cosh_eq]; linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0),
        Real.exp_pos (-2 : ℝ)])
  have hq_ne : zsSpinorConj q₀ i ≠ 0 := by
    have hσ : akhmedievGrowth φ * t = 2 := by
      simp only [φ, t, akhmedievGrowth_eq_four_sin_cos, Real.sin_pi_div_four,
        Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpn : q₀ 0 * starRingEnd ℂ (q₀ 1) ≠ 0 := fun h0 ↦ by
      have hp := congrArg Complex.re (abCosPhase_identities hφ₀.le hφπ.le t x).2.2.2
      rw [h0, show x = 0 from rfl, mul_zero, Real.sin_zero, hσ] at hp
      simp only [Complex.zero_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_im] at hp
      norm_num at hp; nlinarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩,
        Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 2)]
    fin_cases i
    · simpa [zsSpinorConj_apply_zero] using right_ne_zero_of_mul hpn
    · simpa [zsSpinorConj_apply_one] using left_ne_zero_of_mul hpn
  dsimp only [literal420, q₀] at heq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heq
  refine (mul_eq_zero.mp (show (4 * Real.cos φ * (Complex.cosh (2 * zsPlaneWavePhase
      (Complex.I * Real.sin φ) (Real.cos φ) t x) - Real.cos (akhmedievWavenumber φ * x)) /
      ((Complex.I * Real.sin φ) ^ 2 * (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ))) *
      zsSpinorConj (akhmedievDarbouxSeed φ t x) i = 0 by linear_combination -heq)).elim ?_ hq_ne
  intro h; exact absurd (div_eq_zero_iff.mp h |>.resolve_right (mul_ne_zero (pow_ne_zero 2
    (ilam_ne_zero hφ₀ hφπ)) (Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_akhmedievDarbouxSeed_pos
    hφ₀ hφ₁ t x).ne'))) (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩).ne')) hch_ne)
/-- Background branch-point eigenfunction $\vec\phi(\mu; t, x)$ near $\mu = 0$ (`(427)`). -/
def abBranchSeed (μ t x : ℝ) : Fin 2 → ℂ := ![Complex.exp (zsPlaneWavePhase (abCurveLam μ) μ t x),
  ((μ : ℂ) + abCurveLam μ) * Complex.exp (zsPlaneWavePhase (abCurveLam μ) μ t x)]
lemma abBranchSeed_def (μ t x : ℝ) : abBranchSeed μ t x = ![Complex.exp (zsPlaneWavePhase
  (abCurveLam μ) μ t x), ((μ : ℂ) + abCurveLam μ) * Complex.exp (zsPlaneWavePhase (abCurveLam μ) μ
  t x)] := by rfl
theorem isShiftedZSLaxEigenfunction_abBranchSeed {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) (abCurveLam μ) (abBranchSeed μ) := by
  have hsm_ne : abCurveSMinus μ ≠ 0 := abCurveSMinus_def μ ▸ Complex.exp_ne_zero _
  suffices abBranchSeed μ = (abCurveSMinus μ)⁻¹ • abSeedPlus μ from
    this ▸ (isShiftedZSLaxEigenfunction_abSeedPlus hμ).smul _
  ext t x i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, abBranchSeed_def,
    Pi.smul_apply, smul_eq_mul, abSeedPlus_def, zsPlaneWaveSeedPlus_apply_zero,
    zsPlaneWaveSeedPlus_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [← mul_assoc, inv_mul_cancel₀ hsm_ne, one_mul]
  · rw [← abCurveSPlus_sq hμ]; field_simp [hsm_ne]
    linear_combination abCurveSPlus μ * abCurveSMinus_mul_sPlus μ
@[simp, grind =] theorem abBranchSeed_zero (t x : ℝ) : abBranchSeed 0 t x = ![1, Complex.I] := by
  simp [abBranchSeed_def, zsPlaneWavePhase_def]
/-- First $D_\mu$-jet `(433)` of `\vec\phi(\mu; t, x)` on `(-1, 1)`. -/
theorem hasDerivAt_abBranchSeed {μ : ℝ} (hμ : μ ∈ Ioo (-1) 1) (t x : ℝ) :
    HasDerivAt (fun ν ↦ abBranchSeed ν t x) (![0, ((μ : ℂ) + abCurveLam μ) / abCurveLam μ *
        Complex.exp (zsPlaneWavePhase (abCurveLam μ) μ t x)] +
      abPhaseDeriv₁ μ t x • abBranchSeed μ t x) μ := by
  have hexp := ((Complex.hasDerivAt_exp _).comp μ (hasDerivAt_abPlaneWavePhase hμ t x)).congr_deriv
    (mul_comm _ _)
  exact hasDerivAt_finTwo (hexp.congr_deriv (by simp [abBranchSeed_def]))
    ((((hasDerivAt_ofReal_id μ).fun_add (hasDerivAt_abCurveLam hμ)).fun_mul hexp).congr_deriv
      (by simp [abBranchSeed_def]; field_simp [abCurveLam_ne_zero hμ]; ring))
/-- Branch-point derivative `(440)–(441)` at `\mu = 0` (`\lambda = i`). -/
theorem hasDerivAt_abBranchSeed_zero (t x : ℝ) :
    HasDerivAt (fun ν ↦ abBranchSeed ν t x)
      (![0, 1] + (Complex.I * x - 2 * t) • ![1, Complex.I]) 0 := by
  refine (hasDerivAt_abBranchSeed (by norm_num) t x).congr_deriv ?_
  have hp : abPhaseDeriv₁ 0 t x = Complex.I * x - 2 * t := by
    rw [abPhaseDeriv₁_def, abCurveLam_zero]; push_cast
    linear_combination 2 * (t : ℂ) * Complex.I_sq
  simp only [Complex.ofReal_zero]; rw [show zsPlaneWavePhase (abCurveLam 0) (0 : ℂ) t x = 0 by
    simp [zsPlaneWavePhase_def], Complex.exp_zero, abBranchSeed_zero, abCurveLam_zero, hp]
  ext i; fin_cases i <;> simp [Complex.I_ne_zero]
/-- Darboux-dressed branch-point eigenfunction
$\tilde\phi(\mu) = \hat D(\lambda(\mu)) \vec\phi(\mu)$. -/
def abBranchDressed (φ μ t x : ℝ) : Fin 2 → ℂ := (zsDarbouxMatrix (abCurveLam μ)
  (Complex.I * Real.sin φ) (akhmedievDarbouxSeed φ t x)).mulVec (abBranchSeed μ t x)
lemma abBranchDressed_def (φ μ t x : ℝ) : abBranchDressed φ μ t x = (zsDarbouxMatrix (abCurveLam μ)
  (Complex.I * Real.sin φ) (akhmedievDarbouxSeed φ t x)).mulVec (abBranchSeed μ t x) := by rfl
/-- Zeroth-order dressed branch-point eigenfunction $\tilde\phi^{(0)} = \tilde\phi(0)$. -/
def abBranchDressed₀ (φ t x : ℝ) : Fin 2 → ℂ := abBranchDressed φ 0 t x
lemma abBranchDressed₀_def (φ t x : ℝ) : abBranchDressed₀ φ t x = abBranchDressed φ 0 t x := by rfl
/-- First $D_\mu$-jet $\tilde\phi^{(1)}$ of `abBranchDressed` at $\mu = 0$ ($\lambda = i$). -/
def abBranchDressed₁ (φ t x : ℝ) : Fin 2 → ℂ := (zsDarbouxMatrix Complex.I
  (Complex.I * Real.sin φ) (akhmedievDarbouxSeed φ t x)).mulVec
  (![0, 1] + (Complex.I * x - 2 * t) • ![1, Complex.I])
lemma abBranchDressed₁_def (φ t x : ℝ) : abBranchDressed₁ φ t x = (zsDarbouxMatrix Complex.I
  (Complex.I * Real.sin φ) (akhmedievDarbouxSeed φ t x)).mulVec
  (![0, 1] + (Complex.I * x - 2 * t) • ![1, Complex.I]) := by rfl
theorem isShiftedZSLaxEigenfunction_abBranchDressed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ : ℝ} (hμ : μ ∈ Icc (-1) 1) :
    IsShiftedZSLaxEigenfunction (abDarbouxProfile φ) (abCurveLam μ) (abBranchDressed φ μ) :=
  isShiftedZSLaxEigenfunction_darboux (conj_I_mul_sin φ) (fun _ ↦ differentiable_const _)
    (fun t x h ↦ (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne' (by simp [h]))
    (isShiftedZSLaxEigenfunction_akhmedievDarbouxSeed φ)
    (isShiftedZSLaxEigenfunction_abBranchSeed hμ)
/-- Spinor formula `(447)` for `\tilde\phi^{(0)}` at `\mu = 0` (`\lambda = i`). -/
theorem abBranchDressed_zero_eq_spinor {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abBranchDressed₀ φ t x =
      let q₀ := akhmedievDarbouxSeed φ t x; let lam1 := Complex.I * Real.sin φ
      let n := (zsSpinorNormSq q₀ : ℂ)
      ![(Complex.I * n - lam1 * (((‖q₀ 0‖ ^ 2 : ℝ) : ℂ) - ((‖q₀ 1‖ ^ 2 : ℝ) : ℂ)) -
            2 * Complex.I * lam1 * starRingEnd ℂ (q₀ 1) * q₀ 0) / n,
        (-n + Complex.I * lam1 * (((‖q₀ 0‖ ^ 2 : ℝ) : ℂ) - ((‖q₀ 1‖ ^ 2 : ℝ) : ℂ)) -
            2 * lam1 * starRingEnd ℂ (q₀ 0) * q₀ 1) / n] := by
  have hne : (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne'
  rw [abBranchDressed₀_def, abBranchDressed_def, abCurveLam_zero, abBranchSeed_zero,
    zsDarbouxMatrix_mulVec_eq]
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, zsSpinorConj_apply_zero,
    zsSpinorConj_apply_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  · field_simp [hne]; rw [ofReal_zsSpinorNormSq]; ring
  · field_simp [hne]; rw [ofReal_zsSpinorNormSq]; ring_nf; simp only [Complex.I_sq]; ring
/-- Trigonometric formula `(449)–(450)` for `\tilde\phi^{(0)}` at `\mu = 0`. -/
theorem abBranchDressed_zero_eq_trig {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (t x : ℝ) :
    abBranchDressed₀ φ t x =
      let lam1 := Complex.I * Real.sin φ; let mu1 := (Real.cos φ : ℂ)
      let k := akhmedievWavenumber φ; let σ := akhmedievGrowth φ
      (mu1 / (Real.cosh (σ * t) - Complex.I * lam1 * Real.sin (k * x))) •
        ![Complex.I * mu1 * Real.cosh (σ * t) - lam1 * Real.cos (k * x) +
            Complex.I * lam1 * Real.sinh (σ * t),
          -mu1 * Real.cosh (σ * t) + Complex.I * lam1 * Real.cos (k * x) +
            lam1 * Real.sinh (σ * t)] := by
  rw [abBranchDressed_zero_eq_spinor hφ₀ hφ₁]; dsimp only; rw [abDarbouxDenom_eq_four_cosh_sub]
  obtain ⟨_, _, hdiff, hprod⟩ := abCosPhase_identities hφ₀.le (by linarith [Real.pi_pos]) t x
  set σ := akhmedievGrowth φ; set k := akhmedievWavenumber φ
  have hprod' := congrArg (starRingEnd ℂ) hprod
  simp only [map_mul, map_neg, map_add, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply] at hprod'
  have hid : (Complex.I * Real.sin φ) ^ 2 + 1 = (Real.cos φ : ℂ) ^ 2 := by
    simpa only [abCurveLam_cos hφ₀.le (by linarith [Real.pi_pos])] using
      abCurveLam_sq_add_one ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hden : 4 * ((Real.cosh (σ * t) : ℂ) -
      Complex.I * (Complex.I * Real.sin φ) * Real.sin (k * x)) ≠ 0 :=
    abDarbouxDenom_eq_four_cosh_sub φ t x ▸ Complex.ofReal_ne_zero.mpr
      (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t x).ne'
  have hden' : (Real.cosh (σ * t) : ℂ) - Complex.I ^ 2 * Real.sin φ * Real.sin (k * x) ≠ 0 := by
    convert right_ne_zero_of_mul hden using 1; ring
  ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hdiff] <;> field_simp [hden, hden']
  · linear_combination -2 * (Complex.I * Real.sin φ) * hprod + 4 * Real.cosh (σ * t) * hid
  · linear_combination -2 * (Complex.I * Real.sin φ) * hprod' - 4 * Real.cosh (σ * t) * hid
/-- Derivative at `\mu = 0` (`\lambda = i`) of `abBranchDressed`;
`(491)` misprints `\lambda = \lambda_1`. -/
theorem hasDerivAt_abBranchDressed_zero (φ t x : ℝ) :
    HasDerivAt (fun μ ↦ abBranchDressed φ μ t x) (abBranchDressed₁ φ t x) 0 := by
  let v₀ : Fin 2 → ℂ := ![0, 1] + (Complex.I * x - 2 * t) • ![1, Complex.I]
  have hB : HasDerivAt (fun ν ↦ abBranchSeed ν t x) v₀ 0 := hasDerivAt_abBranchSeed_zero t x
  have hM := (((by simpa using hasDerivAt_abCurveLam (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) :
    HasDerivAt abCurveLam 0 0).sub_const (Complex.I * Real.sin φ)).smul hB).congr_deriv
    (show _ = (Complex.I - Complex.I * Real.sin φ) • v₀ by
      simp only [zero_smul, add_zero, abCurveLam_zero])
  have hP := (((((hasDerivAt_apply_finTwo hB 0).const_mul (-akhmedievDarbouxSeed φ t x 1)).fun_add
    ((hasDerivAt_apply_finTwo hB 1).const_mul (akhmedievDarbouxSeed φ t x 0))).const_mul
    (2 * (Complex.I * Real.sin φ))).div_const
    (zsSpinorNormSq (akhmedievDarbouxSeed φ t x) : ℂ)).smul_const
    (zsSpinorConj (akhmedievDarbouxSeed φ t x))
  rw [show (fun μ ↦ abBranchDressed φ μ t x) = _ from
    funext fun μ ↦ by rw [abBranchDressed_def, zsDarbouxMatrix_mulVec_eq]]
  refine (hM.fun_add hP).congr_deriv ?_; rw [abBranchDressed₁_def, zsDarbouxMatrix_mulVec_eq]

/-! ### 5. Parametric smoothness and mixed-partial linearization bridge -/
private lemma contDiffAt_planeWavePhase {p₀ : ℝ × ℝ × ℝ} {n : ℕ∞ω} {lam mu : ℝ × ℝ × ℝ → ℂ}
    (hlam : ContDiffAt ℝ n lam p₀) (hmu : ContDiffAt ℝ n mu p₀) :
    ContDiffAt ℝ n (fun p ↦ zsPlaneWavePhase (lam p) (mu p) p.2.1 p.2.2) p₀ := by
  simp only [zsPlaneWavePhase_def]
  exact ((contDiffAt_const.mul hmu).mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_snd.comp contDiff_snd)).contDiffAt).add (((contDiffAt_const.mul hmu).mul hlam).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt)
private lemma contDiffAt_akhmedievDarbouxSeed (φ : ℝ) (p₀ : ℝ × ℝ × ℝ) (n : ℕ∞ω) (j : Fin 2) :
    ContDiffAt ℝ n (fun p ↦ akhmedievDarbouxSeed φ p.2.1 p.2.2 j) p₀ := by
  have hph := contDiffAt_planeWavePhase (p₀ := p₀) (n := n) (lam := fun _ ↦ Complex.I * Real.sin φ)
    (mu := fun _ ↦ (Real.cos φ : ℂ)) contDiffAt_const contDiffAt_const
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, akhmedievDarbouxSeed_def,
    Pi.add_apply, zsPlaneWaveSeedPlus_apply_zero, zsPlaneWaveSeedPlus_apply_one,
    zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one] <;>
    exact (contDiffAt_const.mul hph.cexp).add (contDiffAt_const.mul hph.neg.cexp)
private lemma contDiffAt_abSeedComp {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Ioo (-1) 1) (t₀ x₀ : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abCurveLam p.1) (μ₀, t₀, x₀) ∧
      ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abCurveSMinus p.1) (μ₀, t₀, x₀) ∧
      ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abCurveSPlus p.1) (μ₀, t₀, x₀) ∧
      ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ zsPlaneWavePhase (abCurveLam p.1) p.1 p.2.1 p.2.2)
        (μ₀, t₀, x₀) :=
  have hlam : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abCurveLam p.1) (μ₀, t₀, x₀) :=
    ContDiffAt.comp (g := abCurveLam) _ (contDiffAt_abCurveLam hμ₀ n) contDiffAt_fst
  ⟨hlam, ContDiffAt.comp (g := abCurveSMinus) _ (contDiffAt_abCurveSMinus hμ₀ n) contDiffAt_fst,
    ContDiffAt.comp (g := abCurveSPlus) _ (contDiffAt_abCurveSPlus hμ₀ n) contDiffAt_fst,
    contDiffAt_planeWavePhase hlam (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt⟩
private lemma contDiffAt_darbouxMulVec {lam1 : ℂ} {p₀ : ℝ × ℝ × ℝ} {n : ℕ∞ω}
    {lam : ℝ × ℝ × ℝ → ℂ} {q v : ℝ × ℝ × ℝ → Fin 2 → ℂ} (hlam : ContDiffAt ℝ n lam p₀)
    (hq : ∀ j : Fin 2, ContDiffAt ℝ n (fun p ↦ q p j) p₀)
    (hv : ∀ j : Fin 2, ContDiffAt ℝ n (fun p ↦ v p j) p₀)
    (hne : (zsSpinorNormSq (q p₀) : ℂ) ≠ 0) (i : Fin 2) :
    ContDiffAt ℝ n (fun p ↦ (zsDarbouxMatrix (lam p) lam1 (q p)).mulVec (v p) i) p₀ := by
  simp_rw [zsDarbouxMatrix_mulVec_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofReal_zsSpinorNormSq, div_eq_mul_inv]
  have hc (j : Fin 2) : ContDiffAt ℝ n (fun p ↦ starRingEnd ℂ (q p j)) p₀ :=
    Complex.conjCLE.contDiff.contDiffAt.comp p₀ (hq j)
  have hq' := ((contDiffAt_const (c := 2 * lam1)).mul (((hq 1).neg.mul (hv 0)).add ((hq 0).mul
    (hv 1)))).mul ((((hq 0).mul (hc 0)).add ((hq 1).mul (hc 1))).fun_inv
      (by rw [← ofReal_zsSpinorNormSq]; exact hne))
  refine ((hlam.sub contDiffAt_const).mul (hv i)).add (hq'.mul ?_); fin_cases i
  · simpa only [Fin.isValue, Fin.zero_eta, zsSpinorConj_apply_zero] using (hc 1).neg
  · simpa only [Fin.isValue, Fin.mk_one, zsSpinorConj_apply_one] using hc 0
private lemma contDiffAt_abChi_pm {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) {μ₀ : ℝ}
    (hμ₀ : μ₀ ∈ Ioo (-1) 1) (t₀ x₀ : ℝ) (n : ℕ∞ω) (s : ℂ) (i : Fin 2) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ (zsDarbouxMatrix (abCurveLam p.1)
      (Complex.I * Real.sin φ) (akhmedievDarbouxSeed φ p.2.1 p.2.2)).mulVec
      (abSeedPlus p.1 p.2.1 p.2.2 + s • abSeedMinus p.1 p.2.1 p.2.2) i) (μ₀, t₀, x₀) := by
  obtain ⟨hlam, hsm, hsp, hph⟩ := contDiffAt_abSeedComp hμ₀ t₀ x₀ n
  refine contDiffAt_darbouxMulVec hlam (contDiffAt_akhmedievDarbouxSeed φ (μ₀, t₀, x₀) n)
    (fun j ↦ ?_) (Complex.ofReal_ne_zero.mpr
      (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t₀ x₀).ne') i
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, abSeedPlus_def, abSeedMinus_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsPlaneWaveSeedPlus_apply_zero,
    zsPlaneWaveSeedPlus_apply_one, zsPlaneWaveSeedMinus_apply_zero, zsPlaneWaveSeedMinus_apply_one]
  exacts [(hsm.mul hph.cexp).add (contDiffAt_const.mul (hsp.mul hph.neg.cexp)),
    (hsp.mul hph.cexp).add (contDiffAt_const.mul (hsm.neg.mul hph.neg.cexp))]
theorem contDiffAt_abChiPlus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Ioo (-1) 1) (t₀ x₀ : ℝ) (n : ℕ∞ω) (i : Fin 2) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abChiPlus φ p.1 p.2.1 p.2.2 i) (μ₀, t₀, x₀) := by
  simpa only [abChiPlus_def, abSeedQ_def, one_smul] using
    contDiffAt_abChi_pm hφ₀ hφ₁ hμ₀ t₀ x₀ n 1 i
theorem contDiffAt_abChiMinus {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Ioo (-1) 1) (t₀ x₀ : ℝ) (n : ℕ∞ω) (i : Fin 2) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abChiMinus φ p.1 p.2.1 p.2.2 i) (μ₀, t₀, x₀) := by
  simpa only [abChiMinus_def, abSeedR_def, neg_one_smul, sub_eq_add_neg] using
    contDiffAt_abChi_pm hφ₀ hφ₁ hμ₀ t₀ x₀ n (-1) i
theorem contDiffAt_abBranchDressed {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Ioo (-1) 1) (t₀ x₀ : ℝ) (n : ℕ∞ω) (i : Fin 2) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ abBranchDressed φ p.1 p.2.1 p.2.2 i) (μ₀, t₀, x₀) := by
  obtain ⟨hlam, _, _, hph⟩ := contDiffAt_abSeedComp hμ₀ t₀ x₀ n
  refine contDiffAt_darbouxMulVec hlam (contDiffAt_akhmedievDarbouxSeed φ (μ₀, t₀, x₀) n)
    (fun j ↦ ?_) (Complex.ofReal_ne_zero.mpr
      (zsSpinorNormSq_akhmedievDarbouxSeed_pos hφ₀ hφ₁ t₀ x₀).ne') i
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, abBranchSeed_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exacts [hph.cexp, ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt.add hlam).mul
    hph.cexp]
private lemma ax1 {F : ℝ × ℝ × ℝ → ℂ} {μ t x : ℝ} (h : DifferentiableAt ℝ F (μ, t, x)) :
    HasDerivAt (fun ν ↦ F (ν, t, x)) (fderiv ℝ F (μ, t, x) (1, 0, 0)) μ :=
  h.hasFDerivAt.comp_hasDerivAt μ ((hasDerivAt_id μ).prodMk (hasDerivAt_const μ (t, x)))
private lemma ax2 {F : ℝ × ℝ × ℝ → ℂ} {μ t x : ℝ} (h : DifferentiableAt ℝ F (μ, t, x)) :
    HasDerivAt (fun s ↦ F (μ, s, x)) (fderiv ℝ F (μ, t, x) (0, 1, 0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t μ).prodMk ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t x)))
private lemma ax3 {F : ℝ × ℝ × ℝ → ℂ} {μ t x : ℝ} (h : DifferentiableAt ℝ F (μ, t, x)) :
    HasDerivAt (fun y ↦ F (μ, t, y)) (fderiv ℝ F (μ, t, x) (0, 0, 1)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x μ).prodMk ((hasDerivAt_const x t).prodMk
    (hasDerivAt_id x)))
private lemma fderiv_comm_of_contDiffAt {F : ℝ × ℝ × ℝ → ℂ} {p₀ : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p₀) (v w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q v) p₀ w = fderiv ℝ (fun q ↦ fderiv ℝ F q w) p₀ v := by
  have hd := (hF.fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have happ (u z : ℝ × ℝ × ℝ) : fderiv ℝ (fun q ↦ fderiv ℝ F q u) p₀ z =
      fderiv ℝ (fderiv ℝ F) p₀ z u :=
    congrArg (· z) ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp p₀ hd.hasFDerivAt).fderiv
  rw [happ, happ, (hF.isSymmSndFDerivAt (by simp)).eq w v]
private lemma cd_fderiv {F : ℝ × ℝ × ℝ → ℂ} {p : ℝ × ℝ × ℝ} {m n : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hF : ContDiffAt ℝ n F p) (v : ℝ × ℝ × ℝ) : ContDiffAt ℝ m (fun q ↦ fderiv ℝ F q v) p :=
  (hF.fderiv_right hmn).clm_apply contDiffAt_const
private lemma isLinearizedShiftedNLS_deriv_of_contDiffAt_three {μ₀ : ℝ} {u : ℝ → ℝ → ℂ}
    {W : ℝ → ℝ → ℝ → ℂ}
    (hSmooth : ∀ t x : ℝ, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2) (μ₀, t, x))
    (hW : ∀ᶠ μ in 𝓝 μ₀, IsLinearizedShiftedNLS u (W μ)) :
    IsLinearizedShiftedNLS u (fun t x ↦ deriv (fun μ ↦ W μ t x) μ₀) := by
  let F : ℝ × ℝ × ℝ → ℂ := fun p ↦ W p.1 p.2.1 p.2.2; let g (v p : ℝ × ℝ × ℝ) := fderiv ℝ F p v
  let e₁ : ℝ × ℝ × ℝ := (1, 0, 0); let e₂ : ℝ × ℝ × ℝ := (0, 1, 0); let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
  let W' : ℝ → ℝ → ℂ := fun t x ↦ deriv (fun μ ↦ W μ t x) μ₀
  have hDiff (t x : ℝ) := (hSmooth t x).differentiableAt (by decide)
  have hW'_eq (t x : ℝ) : W' t x = g e₁ (μ₀, t, x) := (ax1 (hDiff t x)).deriv
  have hg2 (v) (t x : ℝ) := cd_fderiv (by decide : (2 : ℕ∞ω) + 1 ≤ 3) (hSmooth t x) v
  refine isLinearizedShiftedNLS_of_param_deriv hW ?_ ?_
    (fun t x ↦ (ax1 (hDiff t x)).differentiableAt.hasDerivAt) ?_ ?_
  · intro t x; rw [show (fun s ↦ W' s x) = fun s ↦ g e₁ (μ₀, s, x) from funext (hW'_eq · x)]
    exact ((hg2 e₁ t x).comp t (contDiffAt_const.prodMk
      (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by decide)
  · intro t; rw [show (fun x ↦ deriv (fun μ ↦ W μ t x) μ₀) = fun y ↦ g e₁ (μ₀, t, y) from
      funext (hW'_eq t)]
    exact contDiff_iff_contDiffAt.mpr fun x ↦
      (hg2 e₁ t x).comp x (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  · intro t x; rw [show deriv (fun s ↦ W' s x) t = fderiv ℝ (g e₁) (μ₀, t, x) e₂ by
      rw [show (fun s ↦ W' s x) = fun s ↦ g e₁ (μ₀, s, x) from funext (hW'_eq · x)]
      exact (ax2 ((hg2 e₁ t x).differentiableAt (by decide))).deriv]
    dsimp only [g]; rw [fderiv_comm_of_contDiffAt ((hSmooth t x).of_le (by decide)) e₁ e₂]
    exact (ax1 ((hg2 e₂ t x).differentiableAt (by decide))).congr_of_eventuallyEq
      (((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        ((hSmooth t x).eventually (by decide : (3 : ℕ∞ω) ≠ ∞))).mono fun _ h ↦
        (ax2 (h.differentiableAt (by decide))).deriv)
  · intro t x; have hEvP := (hSmooth t x).eventually (by decide : (3 : ℕ∞ω) ≠ ∞)
    have hEv2 := (((continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
      Continuous fun q : ℝ × ℝ ↦ (q.1, t, q.2))).continuousAt (x := (μ₀, x)).tendsto).eventually
      hEvP
    rw [nhds_prod_eq, eventually_prod_iff] at hEv2; obtain ⟨P, hP, Q, hQ, hPQ⟩ := hEv2
    have heq_lhs : ∀ᶠ μ in 𝓝 μ₀, iteratedDeriv 2 (W μ t) x = fderiv ℝ (g e₃) (μ, t, x) e₃ :=
      hP.mono fun μ hμ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq
          (hQ.mono fun y hy ↦ (ax3 ((hPQ hμ hy).differentiableAt (by decide))).deriv)]
        exact (ax3 ((cd_fderiv (by decide : (2 : ℕ∞ω) + 1 ≤ 3)
          (hPQ hμ hQ.self_of_nhds) e₃).differentiableAt (by decide))).deriv
    have hd_W' (y : ℝ) : deriv (W' t) y = fderiv ℝ (g e₁) (μ₀, t, y) e₃ :=
      (funext (hW'_eq t)).symm ▸ (ax3 ((hg2 e₁ t y).differentiableAt (by decide))).deriv
    have hk : (fun p ↦ fderiv ℝ (g e₁) p e₃) =ᶠ[𝓝 (μ₀, t, x)] fun p ↦ fderiv ℝ (g e₃) p e₁ :=
      hEvP.mono fun p hp ↦ fderiv_comm_of_contDiffAt (hp.of_le (by decide)) e₁ e₃
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd_W', (ax3 ((cd_fderiv
      (by decide : (1 : ℕ∞ω) + 1 ≤ 2) (hg2 e₁ t x) e₃).differentiableAt (by decide))).deriv,
      hk.fderiv_eq, fderiv_comm_of_contDiffAt (hg2 e₃ t x) e₁ e₃]
    exact (ax1 ((cd_fderiv (by decide : (1 : ℕ∞ω) + 1 ≤ 2) (hg2 e₃ t x) e₃).differentiableAt
      one_ne_zero)).congr_of_eventuallyEq heq_lhs
theorem isLinearizedShiftedNLS_deriv_of_contDiffAt {μ₀ : ℝ} {u : ℝ → ℝ → ℂ} {W : ℝ → ℝ → ℝ → ℂ}
    (hSmooth : ∀ t x : ℝ, ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2) (μ₀, t, x))
    (hW : ∀ᶠ μ in 𝓝 μ₀, IsLinearizedShiftedNLS u (W μ)) :
    IsLinearizedShiftedNLS u (fun t x ↦ deriv (fun μ ↦ W μ t x) μ₀) :=
  isLinearizedShiftedNLS_deriv_of_contDiffAt_three (fun t x ↦ (hSmooth t x).of_le (by decide)) hW
theorem isLinearizedShiftedNLS_iteratedDeriv_two_of_contDiffAt {μ₀ : ℝ} {u : ℝ → ℝ → ℂ}
    {W : ℝ → ℝ → ℝ → ℂ} (hSmooth : ∀ᶠ μ in 𝓝 μ₀, ∀ t x : ℝ,
      ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2) (μ, t, x))
    (hW : ∀ᶠ μ in 𝓝 μ₀, IsLinearizedShiftedNLS u (W μ)) :
    IsLinearizedShiftedNLS u (fun t x ↦ iteratedDeriv 2 (fun μ ↦ W μ t x) μ₀) := by
  let W₁ : ℝ → ℝ → ℝ → ℂ := fun μ t x ↦ deriv (fun ν ↦ W ν t x) μ
  have hS₁ (t x : ℝ) : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ W₁ p.1 p.2.1 p.2.2) (μ₀, t, x) :=
    have hS0 := hSmooth.self_of_nhds t x
    (cd_fderiv (by decide) hS0 (1, 0, 0)).congr_of_eventuallyEq ((hS0.eventually
      (by decide : (4 : ℕ∞ω) ≠ ∞)).mono fun p hp ↦ (ax1 (hp.differentiableAt (by decide))).deriv)
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    isLinearizedShiftedNLS_deriv_of_contDiffAt_three hS₁ ((hSmooth.and hW.eventually_nhds).mono
      fun μ ⟨hS, hWμ⟩ ↦ isLinearizedShiftedNLS_deriv_of_contDiffAt hS hWμ)

end Papers.arxiv_2011_11402

end
