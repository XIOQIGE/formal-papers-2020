module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Ferrari, Isabella Furci, Stefano
   Serra-Capizzano, "Multilevel symmetrized Toeplitz structures and spectral distribution
   results for the related matrix-sequences", arXiv:2011.10835,
   https://arxiv.org/abs/2011.10835v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.Positivity
public import PaperLib.Analysis.Toeplitz.Szego
public import PaperLib.Analysis.Toeplitz.TorusFourier

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Preliminaries on Multilevel Toeplitz Matrices and Asymptotic Spectral Distributions

This module formalizes Section 2 of Paola Ferrari, Isabella Furci,
and Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution
results for the related matrix-sequences* (`arXiv:2011.10835v1`), building directly on the reusable
multilevel Toeplitz, approximating-class-of-sequences (a.c.s.), positivity, and Szegő distribution
theory in `PaperLib.Analysis.Toeplitz`.

## Main declarations

* **Univariate periodic extension and unilevel symmetrized symbol (`Papers.arxiv_2011_10835`)**:
  - `periodicExtend1D` (`_def`, `_apply`), `periodic_periodicExtend1D`,
    `periodicExtend1D_eq_of_periodic`, `periodicExtend1D_eq_on_Ioc`,
    `periodicExtend1D_ae_eq_on_Icc`, `periodicExtendBox_fin_one`,
    `fourierCoeff1D_periodicExtend1D`,
    `integrableOn_periodicExtend1D_Icc`.
  - `psiUnilevel` (`_def`, `_apply`, `_of_nonneg`, `_of_neg`,
    `measurable_psiUnilevel`), `psiUnilevelSymbol` (`_def`, `_apply`,
    `_eq_of_periodic`, `integrableOn_psiUnilevelSymbol_Icc`).
  - `torusFourierCoeff_periodicExtendBox`,
    `areEquidistributed_symmPiBox_periodicExtendBox`,
    `areEquidistributed_posPiBox_symmPiBox`.
* **Multilevel Toeplitz shift expansion, Kronecker factorization, and structural properties
  (`Papers.arxiv_2011_10835`, `Matrix`)**:
  - `multilevelToeplitz_periodicExtendBox`, `multilevelToeplitz_eq_sum_lt`.
  - `kronProd_toeplitz1D_and_fourierCoeff`.
  - Structural properties of `Matrix.multilevelToeplitz` from `PaperLib.Analysis.Toeplitz`:
    `Matrix.eventually_not_isHermitian_multilevelToeplitz_of_not_ae_real`,
    `Matrix.isHermitian_multilevelToeplitz_iff_ae_real`,
    `Matrix.posDef_multilevelToeplitz_of_nonneg_of_not_ae_zero`,
    `Matrix.isSymm_multilevelToeplitz_of_even`, and
    `Matrix.multilevelToeplitz_im_eq_zero_of_real_even`.
* **Szegő theorem, multi-index a.c.s. calculus, and singular-value distribution of `Y_n T_n[f]`
  (`Papers.arxiv_2011_10835`)**:
  - `szego_multilevelToeplitz_periodicExtendBox`.
  - `isApproxClassOfSeq_multiIndexAtTop_iff`,
    `isApproxClassOfSeq_multiIndex_of_schattenNorm_one`,
    `hasSymbolSingularValueDist_multiIndex_of_isApproxClassOfSeq`,
    `hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian`.
  - `kronProd_antiIdentity_complex`,
    `multilevelToeplitz_im_eq_zero_of_hasRealFourierCoeffs`,
    `isSymm_antiIdentity_mul_multilevelToeplitz`,
    `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz`.

## Source correspondence

Corresponds to Section 2 (, lines 119–265) of
`multi_symm.tex` (`arXiv:2011.10835v1`):

* Multi-index limit `min_j n_j → ∞`: `Filter.multiIndexAtTop` and
  `Filter.tendsto_multiIndexAtTop_iff_min_le`.
* Multilevel Toeplitz definition & shift expansion over `|j_i| < n_i`:
  `Matrix.multilevelToeplitz`, `Matrix.shiftMatrix`, `multilevelToeplitz_eq_sum_lt`.
* Lemma 2.1: `kronProd_toeplitz1D_and_fourierCoeff`.
* Structural Hermiticity, positivity, and symmetry properties (line 151):
  `Matrix.eventually_not_isHermitian_multilevelToeplitz_of_not_ae_real`,
  `Matrix.isHermitian_multilevelToeplitz_iff_ae_real`,
  `Matrix.posDef_multilevelToeplitz_of_nonneg_of_not_ae_zero`,
  `Matrix.isSymm_multilevelToeplitz_of_even`, and
  `Matrix.multilevelToeplitz_im_eq_zero_of_real_even`.
* Definition 2.2: `MeasureTheory.symbolIntegralFunctional`,
  `Matrix.HasFunctionalSingularValueDist`, `Matrix.HasSymbolSingularValueDist`,
  `Matrix.HasFunctionalEigenvalueDist`, and `Matrix.HasSymbolEigenvalueDist`.
* Theorem 2.3: `szego_multilevelToeplitz_periodicExtendBox`.
* Definition 2.4: `Matrix.IsApproxClassOfSeq` and
  `isApproxClassOfSeq_multiIndexAtTop_iff`.
* Theorem 2.5:
  `isApproxClassOfSeq_multiIndex_of_schattenNorm_one`.
* Lemma 2.6:
  `hasSymbolSingularValueDist_multiIndex_of_isApproxClassOfSeq` and
  `hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian`.
* Equation (2.1): `psiUnilevel` and
  `psiUnilevelSymbol` (Theorem 2.7  itself is derived as the
  `k = 1` specialization in `Papers.arxiv_2011_10835.Main`).
* Theorem 2.8:
  `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz`.

## Formalization Notes

* Line 132 writes `e^{\iota \langle j, \theta \rangle}` in the integral formula for `\hat{f}_j`,
  whereas the trigonometric polynomial expansion in Section 3 (line 315) and the stencils in
  Section 5 use the standard Fourier sign `e^{-\iota \langle j, \theta \rangle}`, matching
  `MeasureTheory.torusFourierCoeff`.
* Line 151 ("complex-valued" vs. "real-valued") refers to symbols that fail to be real-valued
  almost everywhere on `[-\pi, \pi]^k`.
* Line 170 writes `\eta : C_c(\mathbb{R}) \to \mathbb{C}` for the eigenvalue functional tested
  against `F \in C_c(\mathbb{C})` on line 172; `Matrix.HasFunctionalEigenvalueDist` uses
  `(\mathbb{C} \to \mathbb{C}) \to \mathbb{C}`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix

/-! ### 1. Univariate Periodic Extension and Symmetrized Toeplitz Symbol -/

namespace Papers.arxiv_2011_10835

section PeriodicExtend1D

/-- The `2\pi`-periodic extension of `f : ℝ → ℂ` from `(-\pi, \pi]` to `ℝ`. -/
def periodicExtend1D (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f (toIocMod Real.two_pi_pos (-Real.pi) t)

/-- Definitional formula for `periodicExtend1D`. -/
theorem periodicExtend1D_def (f : ℝ → ℂ) :
    periodicExtend1D f = fun t ↦ f (toIocMod Real.two_pi_pos (-Real.pi) t) := rfl

@[simp, grind =]
theorem periodicExtend1D_apply (f : ℝ → ℂ) (t : ℝ) :
    periodicExtend1D f t = f (toIocMod Real.two_pi_pos (-Real.pi) t) := rfl

/-- `periodicExtend1D f` is `(2 * Real.pi)`-periodic on `ℝ`. -/
theorem periodic_periodicExtend1D (f : ℝ → ℂ) :
    Function.Periodic (periodicExtend1D f) (2 * Real.pi) := fun t ↦ by
  rw [periodicExtend1D_apply, periodicExtend1D_apply]
  simpa only [one_zsmul] using congrArg f (toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) t 1)

/-- If `f` is already `(2 * Real.pi)`-periodic, then `periodicExtend1D f = f`. -/
theorem periodicExtend1D_eq_of_periodic {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi)) :
    periodicExtend1D f = f := by
  ext t
  rw [periodicExtend1D_apply, ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t]
  exact hf.sub_zsmul_eq (toIocDiv Real.two_pi_pos (-Real.pi) t)

/-- `periodicExtend1D f` agrees pointwise with `f` on `Set.Ioc (-Real.pi) Real.pi`. -/
theorem periodicExtend1D_eq_on_Ioc (f : ℝ → ℂ) :
    Set.EqOn (periodicExtend1D f) f (Set.Ioc (-Real.pi) Real.pi) := fun t ht ↦ by
  rw [periodicExtend1D_apply]
  congr 1
  refine (toIocMod_eq_self Real.two_pi_pos).mpr ?_
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using ht

/-- `periodicExtend1D f` agrees a.e. with `f` on `Set.Icc (-Real.pi) Real.pi`. -/
theorem periodicExtend1D_ae_eq_on_Icc (f : ℝ → ℂ) :
    periodicExtend1D f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ periodicExtend1D_eq_on_Ioc f ht

/-- In dimension `1`, `MeasureTheory.periodicExtendBox` agrees with
`periodicExtend1D`. -/
theorem periodicExtendBox_fin_one (f : ℝ → ℂ) (θ : Fin 1 → ℝ) :
    periodicExtendBox (fun x : Fin 1 → ℝ ↦ f (x 0)) θ = periodicExtend1D f (θ 0) := by
  rw [periodicExtendBox_def, periodicExtend1D_apply]

/-- `periodicExtend1D f` has the same 1D Fourier coefficients as `f`. -/
theorem fourierCoeff1D_periodicExtend1D (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeff1D (periodicExtend1D f) m = fourierCoeff1D f m := by
  rw [fourierCoeff1D_def, fourierCoeff1D_def]
  congr 1
  exact integral_congr_ae ((periodicExtend1D_ae_eq_on_Icc f).mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Any `f ∈ L¹([-π, π])` has `(2\pi)`-periodic extension `periodicExtend1D f`
integrable on every compact interval `[a, b]`. -/
theorem integrableOn_periodicExtend1D_Icc {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) (a b : ℝ) :
    IntegrableOn (periodicExtend1D f) (Set.Icc a b) volume := by
  have hf_ext : IntegrableOn (periodicExtend1D f) (Set.Icc (-Real.pi) Real.pi) volume :=
    hf.congr_fun_ae (periodicExtend1D_ae_eq_on_Icc f).symm
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_period :
      IntervalIntegrable (periodicExtend1D f) volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mpr hf_ext
  have hint_ab : IntervalIntegrable (periodicExtend1D f) volume a b :=
    (periodic_periodicExtend1D f).intervalIntegrable Real.two_pi_pos.ne' hint_period a b
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint_ab
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    rw [hemp]
    exact integrableOn_empty

end PeriodicExtend1D

section PsiUnilevel

/-- Signed even/odd extension operator `ψ_g` on `ℝ` matching `g θ` for `0 ≤ θ` and
`-g (θ + 2\pi)` for `θ < 0`. -/
def psiUnilevel (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if 0 ≤ θ then g θ else -g (θ + 2 * Real.pi)

/-- Definitional formula for `psiUnilevel`. -/
theorem psiUnilevel_def (g : ℝ → ℝ) :
    psiUnilevel g = fun θ ↦ if 0 ≤ θ then g θ else -g (θ + 2 * Real.pi) := rfl

@[simp, grind =]
theorem psiUnilevel_apply (g : ℝ → ℝ) (θ : ℝ) :
    psiUnilevel g θ = if 0 ≤ θ then g θ else -g (θ + 2 * Real.pi) := rfl

/-- Evaluation of `psiUnilevel` on `[0, ∞)`. -/
theorem psiUnilevel_of_nonneg (g : ℝ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    psiUnilevel g θ = g θ := by
  rw [psiUnilevel_apply, ite_eq_left_iff.mpr fun nh ↦ absurd hθ nh]

/-- Evaluation of `psiUnilevel` on `(-∞, 0)`. -/
theorem psiUnilevel_of_neg (g : ℝ → ℝ) {θ : ℝ} (hθ : θ < 0) :
    psiUnilevel g θ = -g (θ + 2 * Real.pi) := by
  rw [psiUnilevel_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hθ)]

/-- `psiUnilevel` preserves measurability. -/
theorem measurable_psiUnilevel {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (psiUnilevel g) := by
  rw [psiUnilevel_def]
  exact Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ))) hg
    (hg.comp (measurable_id.add_const (2 * Real.pi))).neg

/-- Complex-valued unilevel symmetrized Toeplitz spectral symbol `ψ_{|f|}` constructed from the
`2\pi`-periodic extension of `f` from `[-π, π]`. -/
def psiUnilevelSymbol (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (psiUnilevel (fun t ↦ ‖periodicExtend1D f t‖) θ : ℂ)

/-- Definitional formula for `psiUnilevelSymbol`. -/
theorem psiUnilevelSymbol_def (f : ℝ → ℂ) :
    psiUnilevelSymbol f = fun θ ↦ (psiUnilevel (fun t ↦ ‖periodicExtend1D f t‖) θ : ℂ) := rfl

@[simp, grind =]
theorem psiUnilevelSymbol_apply (f : ℝ → ℂ) (θ : ℝ) :
    psiUnilevelSymbol f θ = (psiUnilevel (fun t ↦ ‖periodicExtend1D f t‖) θ : ℂ) := rfl

/-- When `f` is already `(2 * Real.pi)`-periodic, `psiUnilevelSymbol f` simplifies to
`ψ_{|f|}` without periodic extension. -/
theorem psiUnilevelSymbol_eq_of_periodic {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    psiUnilevelSymbol f θ = (psiUnilevel (fun t ↦ ‖f t‖) θ : ℂ) := by
  rw [psiUnilevelSymbol_apply, periodicExtend1D_eq_of_periodic hf]

/-- `psiUnilevelSymbol f` is real-valued everywhere on `ℝ`. -/
theorem psiUnilevelSymbol_im_eq_zero (f : ℝ → ℂ) (θ : ℝ) :
    (psiUnilevelSymbol f θ).im = 0 := by
  rw [psiUnilevelSymbol_apply, Complex.ofReal_im]

/-- For `f ∈ L¹([-π, π])`, `psiUnilevelSymbol f` is integrable on `[-2\pi, 2\pi]`. -/
theorem integrableOn_psiUnilevelSymbol_Icc {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) :
    IntegrableOn (psiUnilevelSymbol f) (Set.Icc (-2 * Real.pi) (2 * Real.pi)) volume := by
  let D : Set ℝ := Set.Icc (-2 * Real.pi) (2 * Real.pi)
  have hnorm_int : IntegrableOn (fun θ : ℝ ↦ ‖periodicExtend1D f θ‖) D volume :=
    (integrableOn_periodicExtend1D_Icc hf (-2 * Real.pi) (2 * Real.pi)).norm
  have hpos : Integrable (fun θ : ℝ ↦ (‖periodicExtend1D f θ‖ : ℂ)) (volume.restrict D) :=
    Complex.ofRealCLM.integrable_comp hnorm_int.integrable
  have hneg : Integrable (fun θ : ℝ ↦ (-‖periodicExtend1D f θ‖ : ℂ)) (volume.restrict D) := by
    have hfun : (fun θ : ℝ ↦ (-‖periodicExtend1D f θ‖ : ℂ)) =
        -(fun θ : ℝ ↦ (‖periodicExtend1D f θ‖ : ℂ)) := by
      ext θ; simp
    rw [hfun]
    exact hpos.neg
  have hsum :
      Integrable
        ((Set.Ici (0 : ℝ)).indicator (fun θ : ℝ ↦ (‖periodicExtend1D f θ‖ : ℂ)) +
          (Set.Ici (0 : ℝ))ᶜ.indicator (fun θ : ℝ ↦ (-‖periodicExtend1D f θ‖ : ℂ)))
        (volume.restrict D) :=
    (hpos.indicator measurableSet_Ici).add (hneg.indicator measurableSet_Ici.compl)
  refine hsum.congr (Eventually.of_forall fun θ ↦ ?_)
  rw [Pi.add_apply, psiUnilevelSymbol_apply, psiUnilevel_apply]
  by_cases hθ : 0 ≤ θ
  · have hmem : θ ∈ Set.Ici (0 : ℝ) := hθ
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem),
      add_zero, ite_eq_left_iff.mpr fun nh ↦ absurd hθ nh]
  · have hmem : θ ∉ Set.Ici (0 : ℝ) := hθ
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem, zero_add,
      ite_eq_right_iff.mpr fun hle ↦ absurd hle hθ, periodic_periodicExtend1D f θ]
    simp

end PsiUnilevel

section MultivariateEquidist

/-- `MeasureTheory.periodicExtendBox f` has the same multivariate Fourier coefficients as `f`. -/
theorem torusFourierCoeff_periodicExtendBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff (periodicExtendBox f) j = torusFourierCoeff f j :=
  torusFourierCoeff_congr_ae (periodicExtendBox_ae_eq_on_symmPiBox f) j

/-- `f` and `MeasureTheory.periodicExtendBox f` are equidistributed on
`MeasureTheory.symmPiBox k`. -/
theorem areEquidistributed_symmPiBox_periodicExtendBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    AreEquidistributed (symmPiBox k) f (symmPiBox k) (periodicExtendBox f) := by
  intro F _ _
  rw [symbolIntegralFunctional_apply, symbolIntegralFunctional_apply]
  congr 1
  exact integral_congr_ae ((periodicExtendBox_ae_eq_on_symmPiBox f).symm.mono fun _ hθ ↦ by
    dsimp only; rw [hθ])

/-- Any `(2\pi)`-periodic symbol `g` is equidistributed on `MeasureTheory.symmPiBox k` and
`MeasureTheory.posPiBox k`. -/
theorem areEquidistributed_posPiBox_symmPiBox {k : ℕ} {g : (Fin k → ℝ) → ℂ}
    (hg : IsPeriodPi2 g) :
    AreEquidistributed (symmPiBox k) g (posPiBox k) g := by
  intro F _ _
  have hper : IsPeriodPi2 (fun θ ↦ F (g θ)) := fun x m ↦ by
    dsimp only
    rw [(isPeriodPi2_def g).mp hg x m]
  rw [symbolIntegralFunctional_apply, symbolIntegralFunctional_apply,
    Measure.real, Measure.real, volume_symmPiBox, volume_posPiBox,
    integral_posPiBox_eq_symmPiBox hper]

end MultivariateEquidist

/-! ### 2. Multilevel Toeplitz Identities, Szegő, a.c.s., and Symmetrization -/

section ShiftAndTensor

/-- `Matrix.multilevelToeplitz` is invariant under replacing `f` by its `(2\pi)`-periodic extension
`MeasureTheory.periodicExtendBox f`. -/
@[simp]
theorem multilevelToeplitz_periodicExtendBox {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    multilevelToeplitz n (MeasureTheory.periodicExtendBox f) = multilevelToeplitz n f := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [torusFourierCoeff_periodicExtendBox]

/-- Shift-matrix expansion of `Matrix.multilevelToeplitz n f` strictly over `|j_i| < n_i`. -/
theorem multilevelToeplitz_eq_sum_lt {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    multilevelToeplitz n f =
      ∑ j ∈ (Fintype.piFinset fun i ↦ Finset.Ioo (-(n i : ℤ)) (n i : ℤ)),
        MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ shiftMatrix (n i) (j i)) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp only [multilevelToeplitz_apply_multiIdxEquivFin, Matrix.sum_apply, Matrix.smul_apply,
    kronProd_apply_multiIdxEquivFin, shiftMatrix_apply, smul_eq_mul]
  let j₀ : Fin k → ℤ := fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)
  have hj₀ : j₀ ∈ Fintype.piFinset fun i ↦ Finset.Ioo (-(n i : ℤ)) (n i : ℤ) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ioo]
    have ha := (a i).isLt
    have hb := (b i).isLt
    dsimp only [j₀]
    omega
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj)
    have hprod : ∏ r : Fin k,
        (if ((a r).val : ℤ) - ((b r).val : ℤ) = j r then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
    rw [hprod, mul_zero]
  · intro hmem; exact absurd hj₀ hmem

private lemma integrableOn_symmPiBox_exp_mul (k : ℕ) (fs : Fin k → ℝ → ℂ)
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    (j : Fin k → ℤ) :
    IntegrableOn
      (fun θ : Fin k → ℝ ↦ ∏ i : Fin k, fs i (θ i) * Complex.exp (-Complex.I * (j i : ℂ) * θ i))
      (MeasureTheory.symmPiBox k) volume := by
  rw [IntegrableOn, MeasureTheory.symmPiBox_def, volume_pi, Measure.restrict_pi_pi]
  refine Integrable.fin_nat_prod
    (f := fun i t ↦ fs i t * Complex.exp (-Complex.I * (j i : ℂ) * t)) fun i ↦ ?_
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (j i : ℂ) * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine (hfs i).norm.mono'
    ((hfs i).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  have harg : -Complex.I * (j i : ℂ) * t = ((-(j i * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma torusFourierCoeff_tensorProdFun_of_integrableOn :
    ∀ {k : ℕ} {fs : Fin k → ℝ → ℂ},
      (∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) →
      ∀ j : Fin k → ℤ,
        MeasureTheory.torusFourierCoeff (MeasureTheory.tensorProdFun fs) j =
          ∏ i : Fin k, MeasureTheory.fourierCoeff1D (fs i) (j i)
  | 0, fs, _, j => by
    rw [MeasureTheory.torusFourierCoeff_def, pow_zero, inv_one, one_mul, Fin.prod_univ_zero]
    have hconst : (fun θ : Fin 0 → ℝ ↦
        MeasureTheory.tensorProdFun fs θ *
          Complex.exp (-Complex.I * ∑ i : Fin 0, (j i : ℂ) * θ i)) = fun _ ↦ (1 : ℂ) := by
      ext θ; simp
    rw [hconst, setIntegral_const, MeasureTheory.measureReal_def,
      MeasureTheory.volume_symmPiBox]
    simp
  | k + 1, fs, hfs, j => by
    let fs' : Fin k → ℝ → ℂ := fun i ↦ fs i.succ
    let j' : Fin k → ℤ := fun i ↦ j i.succ
    have hfs' : ∀ i : Fin k, IntegrableOn (fs' i) (Set.Icc (-Real.pi) Real.pi) volume :=
      fun i ↦ hfs i.succ
    have ih := torusFourierCoeff_tensorProdFun_of_integrableOn hfs' j'
    let g0 : ℝ → ℂ := fun t ↦ fs 0 t * Complex.exp (-Complex.I * (j 0 : ℂ) * t)
    let g' : (Fin k → ℝ) → ℂ := fun θ' ↦
      MeasureTheory.tensorProdFun fs' θ' *
        Complex.exp (-Complex.I * ∑ i : Fin k, (j' i : ℂ) * θ' i)
    have hg0_int : IntegrableOn g0 (Set.Icc (-Real.pi) Real.pi) volume := by
      have hcont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (j 0 : ℂ) * t) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      refine (hfs 0).norm.mono'
        ((hfs 0).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      have harg : -Complex.I * (j 0 : ℂ) * t = ((-(j 0 * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg'_int : IntegrableOn g' (MeasureTheory.symmPiBox k) volume := by
      have heq : g' = fun θ' ↦
          ∏ i : Fin k, fs' i (θ' i) * Complex.exp (-Complex.I * (j' i : ℂ) * θ' i) := by
        ext θ'
        dsimp only [g']
        rw [MeasureTheory.tensorProdFun_apply, Finset.mul_sum, Complex.exp_sum,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_assoc]
      rw [heq]
      exact integrableOn_symmPiBox_exp_mul k fs' hfs' j'
    let e0 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have hmp : MeasurePreserving e0 volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have he0_symm (p : ℝ × (Fin k → ℝ)) : e0.symm p = Fin.cons p.1 p.2 := by
      ext i; cases i using Fin.cases <;> rfl
    have hpre : e0.symm ⁻¹' MeasureTheory.symmPiBox (k + 1) =
        Set.Icc (-Real.pi) Real.pi ×ˢ MeasureTheory.symmPiBox k := by
      ext ⟨t, θ'⟩
      simp only [Set.mem_preimage, Set.mem_prod, MeasureTheory.mem_symmPiBox_iff, he0_symm]
      constructor
      · intro h
        exact ⟨h 0, fun i ↦ by simpa using h i.succ⟩
      · rintro ⟨ht, hθ'⟩ i
        cases i using Fin.cases with
        | zero => exact ht
        | succ m => exact hθ' m
    have hint_prod :
        Integrable (fun p : ℝ × (Fin k → ℝ) ↦ g0 p.1 * g' p.2)
          ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
            (volume.restrict (MeasureTheory.symmPiBox k))) :=
      hg0_int.integrable.mul_prod hg'_int.integrable
    have hsplit_int :
        ∫ θ in MeasureTheory.symmPiBox (k + 1),
          MeasureTheory.tensorProdFun fs θ *
            Complex.exp (-Complex.I * ∑ i : Fin (k + 1), (j i : ℂ) * θ i) =
          (∫ t in Set.Icc (-Real.pi) Real.pi, g0 t) *
            ∫ θ' in MeasureTheory.symmPiBox k, g' θ' := by
      calc ∫ θ in MeasureTheory.symmPiBox (k + 1),
              MeasureTheory.tensorProdFun fs θ *
                Complex.exp (-Complex.I * ∑ i : Fin (k + 1), (j i : ℂ) * θ i)
          = ∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ MeasureTheory.symmPiBox k,
              g0 p.1 * g' p.2 := by
            rw [← hmp.symm.setIntegral_preimage_emb e0.symm.measurableEmbedding
              (fun θ ↦ MeasureTheory.tensorProdFun fs θ *
                Complex.exp (-Complex.I * ∑ i : Fin (k + 1), (j i : ℂ) * θ i))
              (MeasureTheory.symmPiBox (k + 1)), hpre]
            refine setIntegral_congr_fun
              (measurableSet_Icc.prod (MeasureTheory.measurableSet_symmPiBox k))
              fun ⟨t, θ'⟩ _ ↦ ?_
            dsimp only [g0, g', fs', j']
            rw [he0_symm, MeasureTheory.tensorProdFun_apply, MeasureTheory.tensorProdFun_apply,
              Fin.prod_univ_succ, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, mul_add, Complex.exp_add, ← mul_assoc]
            ring
        _ = ∫ p : ℝ × (Fin k → ℝ), g0 p.1 * g' p.2
              ∂((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
                (volume.restrict (MeasureTheory.symmPiBox k))) := by
            rw [Measure.prod_restrict]
            rfl
        _ = ∫ t in Set.Icc (-Real.pi) Real.pi, ∫ θ' in MeasureTheory.symmPiBox k,
              g0 t * g' θ' :=
            MeasureTheory.integral_prod _ hint_prod
        _ = (∫ t in Set.Icc (-Real.pi) Real.pi, g0 t) *
              ∫ θ' in MeasureTheory.symmPiBox k, g' θ' := by
            simp_rw [integral_const_mul, integral_mul_const]
    rw [MeasureTheory.torusFourierCoeff_def, hsplit_int, Fin.prod_univ_succ,
      ← ih, MeasureTheory.fourierCoeff1D_def, MeasureTheory.torusFourierCoeff_def]
    simp only [g0, g', fs', j', pow_succ', mul_inv]
    ring

/-- **Multilevel Toeplitz Kronecker factorization**: for `f₁, …, fₖ ∈ L¹([-π, π])` and
`n : Fin k → ℕ`, `kronProd (fun i ↦ toeplitz1D (n i) (fs i))` equals
`multilevelToeplitz n (tensorProdFun fs)` and the multivariate Fourier coefficients of
`tensorProdFun fs` factor coordinatewise. -/
theorem kronProd_toeplitz1D_and_fourierCoeff {k : ℕ} {fs : Fin k → ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    (n : Fin k → ℕ) :
    kronProd (fun i ↦ toeplitz1D (n i) (fs i)) =
        multilevelToeplitz n (MeasureTheory.tensorProdFun fs) ∧
      ∀ j : Fin k → ℤ,
        MeasureTheory.torusFourierCoeff (MeasureTheory.tensorProdFun fs) j =
          ∏ i : Fin k, MeasureTheory.fourierCoeff1D (fs i) (j i) := by
  have hcoeff : ∀ j : Fin k → ℤ,
      MeasureTheory.torusFourierCoeff (MeasureTheory.tensorProdFun fs) j =
        ∏ i : Fin k, MeasureTheory.fourierCoeff1D (fs i) (j i) :=
    torusFourierCoeff_tensorProdFun_of_integrableOn hfs
  refine ⟨?_, hcoeff⟩
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [kronProd_apply_multiIdxEquivFin, multilevelToeplitz_apply_multiIdxEquivFin, hcoeff]
  exact Finset.prod_congr rfl fun i _ ↦ toeplitz1D_apply (n i) (fs i) (a i) (b i)

end ShiftAndTensor

section SzegoAndACS

/-- **Generalized multilevel Szegő theorem for periodic extensions**: for `k ≥ 1` and
`f ∈ L¹([-π, π]^k)`, replacing `f` by its `(2\pi)`-periodic extension leaves `multilevelToeplitz`
unchanged, `{T_n[f]}_n ~_σ periodicExtendBox f` over both `[-π, π]^k` and `[0, 2π]^k`, and when
`f` is real-valued almost everywhere on `[-π, π]^k`, `{T_n[f]}_n ~_λ periodicExtendBox f` over
both `[-π, π]^k` and `[0, 2π]^k`. -/
theorem szego_multilevelToeplitz_periodicExtendBox {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume) :
    (∀ n : Fin k → ℕ, multilevelToeplitz n (MeasureTheory.periodicExtendBox f) =
        multilevelToeplitz n f) ∧
      HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ multilevelToeplitz n f) (MeasureTheory.symmPiBox k)
        (MeasureTheory.periodicExtendBox f) ∧
      HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ multilevelToeplitz n f) (MeasureTheory.posPiBox k)
        (MeasureTheory.periodicExtendBox f) ∧
      ((∀ᵐ θ ∂(volume.restrict (MeasureTheory.symmPiBox k)), (f θ).im = 0) →
        HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.symmPiBox k)
          (MeasureTheory.periodicExtendBox f) ∧
        HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.posPiBox k)
          (MeasureTheory.periodicExtendBox f)) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' =>
    have hsing_symm :
        HasSymbolSingularValueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.symmPiBox (k' + 1))
          (MeasureTheory.periodicExtendBox f) :=
      (hasSymbolSingularValueDist_multilevelToeplitz hf).of_areEquidistributed
        (areEquidistributed_symmPiBox_periodicExtendBox f)
    have hsing_pos :
        HasSymbolSingularValueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.posPiBox (k' + 1))
          (MeasureTheory.periodicExtendBox f) :=
      hsing_symm.of_areEquidistributed
        (areEquidistributed_posPiBox_symmPiBox
          (MeasureTheory.isPeriodPi2_periodicExtendBox f))
    refine ⟨fun n ↦ multilevelToeplitz_periodicExtendBox n f, hsing_symm, hsing_pos, ?_⟩
    intro hf_real
    let g : (Fin (k' + 1) → ℝ) → ℂ := fun θ ↦ ((f θ).re : ℂ)
    have hae_fg : f =ᵐ[volume.restrict (MeasureTheory.symmPiBox (k' + 1))] g :=
      hf_real.mono fun θ hθ ↦ Complex.ext rfl hθ
    have hg_int : IntegrableOn g (MeasureTheory.symmPiBox (k' + 1)) volume :=
      hf.congr_fun_ae hae_fg
    have hg_real : ∀ θ ∈ MeasureTheory.symmPiBox (k' + 1), (g θ).im = 0 :=
      fun _ _ ↦ Complex.ofReal_im _
    have hT_eq : (fun n : Fin (k' + 1) → ℕ ↦ multilevelToeplitz n g) =
        fun n ↦ multilevelToeplitz n f := by
      ext n x y
      obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
      obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
      simp [MeasureTheory.torusFourierCoeff_congr_ae hae_fg.symm]
    have heq_gf : MeasureTheory.AreEquidistributed (MeasureTheory.symmPiBox (k' + 1)) g
        (MeasureTheory.symmPiBox (k' + 1)) f := by
      intro F _ _
      rw [MeasureTheory.symbolIntegralFunctional_apply,
        MeasureTheory.symbolIntegralFunctional_apply]
      congr 1
      exact integral_congr_ae (hae_fg.symm.mono fun _ hθ ↦ by dsimp only; rw [hθ])
    have heig_g :
        HasSymbolEigenvalueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.symmPiBox (k' + 1)) g := by
      rw [← hT_eq]
      exact hasSymbolEigenvalueDist_multilevelToeplitz hg_int hg_real
    have heig_symm :
        HasSymbolEigenvalueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.symmPiBox (k' + 1))
          (MeasureTheory.periodicExtendBox f) :=
      (heig_g.of_areEquidistributed heq_gf).of_areEquidistributed
        (areEquidistributed_symmPiBox_periodicExtendBox f)
    have heig_pos :
        HasSymbolEigenvalueDist (Filter.multiIndexAtTop (k' + 1)) (fun n ↦ ∏ i, n i)
          (fun n ↦ multilevelToeplitz n f) (MeasureTheory.posPiBox (k' + 1))
          (MeasureTheory.periodicExtendBox f) :=
      heig_symm.of_areEquidistributed
        (areEquidistributed_posPiBox_symmPiBox
          (MeasureTheory.isPeriodPi2_periodicExtendBox f))
    exact ⟨heig_symm, heig_pos⟩

/-- Multi-index componentwise threshold formulation of `Matrix.IsApproxClassOfSeq` along
`Filter.multiIndexAtTop k`. -/
theorem isApproxClassOfSeq_multiIndexAtTop_iff {k : ℕ}
    (B : ℕ → ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ)
    (A : ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ) :
    IsApproxClassOfSeq (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) B A ↔
      ∃ c ω : ℕ → ℝ,
        Tendsto c atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) ∧
        ∀ m : ℕ, ∃ N : Fin k → ℕ, ∀ n : Fin k → ℕ, (∀ i, N i ≤ n i) →
          ∃ R Nmat : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ,
            A n = B m n + R + Nmat ∧
              (R.rank : ℝ) ≤ c m * ((∏ i, n i : ℕ) : ℝ) ∧
              ‖Matrix.toEuclideanCLM (n := Fin (∏ i, n i)) (𝕜 := ℂ) Nmat‖ ≤ ω m := by
  rw [isApproxClassOfSeq_def]
  refine exists₂_congr fun c ω ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun m ↦ ?_
  rw [Filter.eventually_multiIndexAtTop_iff]
  constructor
  · rintro ⟨N₀, hN₀⟩
    exact ⟨fun _ ↦ N₀, fun n hn ↦ hN₀ n hn⟩
  · rintro ⟨N, hN⟩
    refine ⟨Finset.univ.sup N, fun n hn ↦ hN n fun i ↦ ?_⟩
    exact (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (hn i)

/-- **Multi-index Schatten-1 criterion for a.c.s.**: if for every `m` there exists `N : Fin k → ℕ`
such that `‖A n - B m n‖_{S¹} ≤ ε m * ∏ i, n i` whenever `∀ i, N i ≤ n i`, with `ε m → 0`,
then `{B m}` is an a.c.s. for `A` along `Filter.multiIndexAtTop k`. -/
theorem isApproxClassOfSeq_multiIndex_of_schattenNorm_one {k : ℕ}
    {B : ℕ → ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {A : ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ m : ℕ, ∃ N : Fin k → ℕ, ∀ n : Fin k → ℕ, (∀ i, N i ≤ n i) →
      schattenNorm 1 (A n - B m n) ≤ ε m * ((∏ i, n i : ℕ) : ℝ)) :
    IsApproxClassOfSeq (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) B A := by
  refine isApproxClassOfSeq_of_schattenNorm_one hε fun m ↦ ?_
  obtain ⟨N, hN⟩ := hbound m
  refine Filter.eventually_multiIndexAtTop_iff.mpr ⟨Finset.univ.sup N, fun n hn ↦ hN n fun i ↦ ?_⟩
  exact (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (hn i)

private lemma eventually_prod_pos_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in Filter.multiIndexAtTop k, 0 < ∏ i : Fin k, n i := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ _ =>
    exact Filter.eventually_multiIndexAtTop_iff.mpr
      ⟨1, fun _ hn ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩

/-- **Multi-index a.c.s. singular-value convergence**: if `k ≥ 1`, `0 < volume D < ∞`,
`{B m}_n ~_σ f_m` on `D`, `{B m}` is an a.c.s. for `A` along `Filter.multiIndexAtTop k`, and
`f_m → f` in measure on `D`, then `{A n} ~_σ f` on `D`. -/
theorem hasSymbolSingularValueDist_multiIndex_of_isApproxClassOfSeq {k : ℕ} (hk : 1 ≤ k)
    {D : Set (Fin k → ℝ)} (hD_pos : 0 < volume D) (hD_top : volume D ≠ ⊤)
    {B : ℕ → ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {A : ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {f : (Fin k → ℝ) → ℂ} {f_m : ℕ → (Fin k → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hf_m : ∀ m, AEStronglyMeasurable (f_m m) (volume.restrict D))
    (hf_tendsto : TendstoInMeasure (volume.restrict D) f_m atTop f)
    (h_acs : IsApproxClassOfSeq (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) B A)
    (hB_dist : ∀ m, HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (B m) D (f_m m)) :
    HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) A D f :=
  hasSymbolSingularValueDist_of_isApproxClassOfSeq (eventually_prod_pos_of_one_le hk)
    hD_pos hD_top hf hf_m hf_tendsto h_acs hB_dist

/-- **Multi-index a.c.s. Hermitian eigenvalue convergence**: if `k ≥ 1`, `0 < volume D < ∞`,
all `A n` and `B m n` are Hermitian, `{B m}_n ~_λ f_m` on `D`, `{B m}` is an a.c.s. for `A`
along `Filter.multiIndexAtTop k`, and `f_m → f` in measure on `D`, then `{A n} ~_λ f` on `D`. -/
theorem hasSymbolEigenvalueDist_multiIndex_of_isApproxClassOfSeq_hermitian {k : ℕ} (hk : 1 ≤ k)
    {D : Set (Fin k → ℝ)} (hD_pos : 0 < volume D) (hD_top : volume D ≠ ⊤)
    {B : ℕ → ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {A : ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ}
    {f : (Fin k → ℝ) → ℂ} {f_m : ℕ → (Fin k → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hf_m : ∀ m, AEStronglyMeasurable (f_m m) (volume.restrict D))
    (hf_tendsto : TendstoInMeasure (volume.restrict D) f_m atTop f)
    (h_acs : IsApproxClassOfSeq (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) B A)
    (hA_herm : ∀ n, (A n).IsHermitian)
    (hB_herm : ∀ m n, (B m n).IsHermitian)
    (hB_dist : ∀ m, HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (B m) D (f_m m)) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i) A D f :=
  hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian (eventually_prod_pos_of_one_le hk)
    hD_pos hD_top hf hf_m hf_tendsto h_acs hA_herm hB_herm hB_dist

end SzegoAndACS

section SymmetrizedSingularValues

/-- The multilevel Kronecker product of complexified anti-identity matrices equals the
complexified product-size anti-identity matrix. -/
@[simp]
theorem kronProd_antiIdentity_complex {k : ℕ} (n : Fin k → ℕ) :
    kronProd (fun i : Fin k ↦ (antiIdentity (n i)).map Complex.ofReal) =
      (antiIdentity (∏ i, n i)).map Complex.ofReal := by
  rw [show (fun i : Fin k ↦ (antiIdentity (n i)).map Complex.ofReal) =
      fun i ↦ (antiIdentity (n i)).map Complex.ofRealHom from rfl,
    ← kronProd_map, kronProd_antiIdentity]
  rfl

/-- If `f` has real Fourier coefficients on `MeasureTheory.symmPiBox k`, then every entry of
`Matrix.multilevelToeplitz n f` is real. -/
theorem multilevelToeplitz_im_eq_zero_of_hasRealFourierCoeffs {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf_real : MeasureTheory.HasRealFourierCoeffs f)
    (x y : Fin (∏ i, n i)) :
    (multilevelToeplitz n f x y).im = 0 := by
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [multilevelToeplitz_apply_multiIdxEquivFin]
  exact hf_real _

/-- When `f` has real Fourier coefficients on `MeasureTheory.symmPiBox k`, the symmetrized
multilevel Toeplitz matrix `Y_n T_n[f]` is symmetric for every multi-index `n`. -/
theorem isSymm_antiIdentity_mul_multilevelToeplitz {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f).IsSymm := by
  rw [← map_ofReal_realSymmetrizedToeplitz n hf_real]
  exact (isSymm_realSymmetrizedToeplitz n f).map Complex.ofReal

/-- **Asymptotic singular-value distribution of multilevel symmetrized Toeplitz matrices**: for any
`f ∈ L¹([-π, π]^k)` with real Fourier coefficients, both `{Y_n T_n[f]}_n` (where
`Y_n = Y_{n₁} ⊗ ⋯ ⊗ Y_{nₖ} = Y_{N(n)}`) and `{(realSymmetrizedToeplitz n f).map Complex.ofReal}_n`
have asymptotic singular-value symbol `f` on `MeasureTheory.symmPiBox k`. -/
theorem hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz {k : ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (MeasureTheory.symmPiBox k) f ∧
      HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal)
        (MeasureTheory.symmPiBox k) f := by
  let Y : ∀ n : Fin k → ℕ, Matrix.unitaryGroup (Fin (∏ i, n i)) ℂ := fun n ↦
    ⟨(antiIdentity (∏ i, n i)).map Complex.ofReal,
      antiIdentity_complex_mem_unitaryGroup (∏ i, n i)⟩
  have hY :
      HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
        (MeasureTheory.symmPiBox k) f :=
    (hasSymbolSingularValueDist_multilevelToeplitz hf).unitary_mul Y
  refine ⟨hY, ?_⟩
  have heq :
      (fun n : Fin k → ℕ ↦ (realSymmetrizedToeplitz n f).map Complex.ofReal) =
        fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f :=
    funext fun n ↦ map_ofReal_realSymmetrizedToeplitz n hf_real
  rwa [heq]

end SymmetrizedSingularValues

end Papers.arxiv_2011_10835
