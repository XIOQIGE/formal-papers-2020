module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04520.LinDeterminantInequalities
public import Papers.arxiv_2003_04520.SectorMatrices

import PaperLib.Analysis.Matrix.SchattenNorm
import Papers.arxiv_2003_04520.FiedlerMarkham
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Ando-Type and Sector-Matrix Determinant Inequalities via Matrix Modulus

Formalization of the second half of Section 4 (, matrix modulus `|A|`, the
Yang–Lu–Chen inequality at lines 1051–1054, and , lines 998–1107) of Yongtao Li,
*Extensions of some matrix inequalities related to trace and partial traces* (`arXiv:2003.04520v2`,
`main.tex`), together with concrete non-diagonal and non-Hermitian
`Fin 2 × Fin 2` witnesses.

## Main declarations

* `Papers.arxiv_2003_04520.trace_pow_add_det_partialTraceRight_pow_ge`,
  `Papers.arxiv_2003_04520.trace_pow_add_det_partialTraceRight_pow_ge_complex`,
  `Papers.arxiv_2003_04520.trace_pow_add_det_partialTraceLeft_pow_ge`,
  `Papers.arxiv_2003_04520.trace_pow_add_det_partialTraceLeft_pow_ge_complex`:
  quantitative Ando-type partial-trace determinant inequalities.
* `Papers.arxiv_2003_04520.det_re_abs_eq_norm_det`,
  `Papers.arxiv_2003_04520.trace_hermitianPart_le_trace_abs`:
  determinant and trace bridges between `A`, `A.hermitianPart`, and the modulus `CFC.abs A`.
* `Papers.arxiv_2003_04520.IsSectorMatrix.cos_pow_mul_norm_det_partialTrace_add_le`:
  Yang–Lu–Chen sector-matrix partial-trace determinant inequality.
* `Papers.arxiv_2003_04520.IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceLeft_ge`,
  `Papers.arxiv_2003_04520.IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceRight_ge`:
  sector-matrix partial-trace determinant inequalities via `CFC.abs`.
* `Papers.arxiv_2003_04520.section4Witness_prop44_strict`,
  `Papers.arxiv_2003_04520.sectorWitness_section4_properties`:
  concrete `Fin 2 × Fin 2` strict separation witnesses.

## Source correspondence

Corresponds to `main.tex`, Section 4 (,
lines 998–1107):
*  (lines 1000–1006):
  `trace_pow_add_det_partialTraceRight_pow_ge`,
  `trace_pow_add_det_partialTraceRight_pow_ge_complex`,
  `trace_pow_add_det_partialTraceLeft_pow_ge`,
  `trace_pow_add_det_partialTraceLeft_pow_ge_complex`.
* Matrix modulus `|A| = (A^* A)^{1/2}` & spectral trace/det bridges (lines 1043–1047, 1080–1083):
  `det_re_abs_eq_norm_det`, `trace_hermitianPart_le_trace_abs`.
* Yang–Lu–Chen inequality (lines 1051–1054):
  `IsSectorMatrix.cos_pow_mul_norm_det_partialTrace_add_le`.
*  (lines 1059–1073):
  `IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceLeft_ge`,
  `IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceRight_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Positive Semidefinite Quantitative Ando-Type Inequalities -/

section Prop44

private lemma trace_im_eq_zero_of_posSemidef {k : Type*} [Fintype k]
    {M : Matrix k k ℂ} (hM : M.PosSemidef) : M.trace.im = 0 := by
  rw [← RCLike.im_eq_complex_im]
  exact (RCLike.nonneg_iff.mp hM.trace_nonneg).2

private lemma ofReal_re_trace_of_posSemidef {k : Type*} [Fintype k]
    {M : Matrix k k ℂ} (hM : M.PosSemidef) : (M.trace.re : ℂ) = M.trace :=
  Complex.ext rfl (trace_im_eq_zero_of_posSemidef hM).symm

private lemma complex_ofReal_det_re_of_psd {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosSemidef) : (M.det.re : ℂ) = M.det := by
  simpa [RCLike.re_eq_complex_re] using hM.isHermitian.ofReal_re_det

private lemma complex_pow_re_of_im_zero {z : ℂ} (hz : z.im = 0) (p : ℕ) :
    (z ^ p).re = z.re ^ p := by
  have hc : z = (z.re : ℂ) := Complex.ext rfl hz
  conv_lhs => rw [hc, ← Complex.ofReal_pow]
  exact Complex.ofReal_re _

private lemma card_pow_mul_det_re_le_trace_re_pow {k : Type*} [Fintype k] [DecidableEq k]
    {X : Matrix k k ℂ} (hX : X.PosSemidef) :
    (Fintype.card k : ℝ) ^ Fintype.card k * X.det.re ≤ X.trace.re ^ Fintype.card k := by
  rcases isEmpty_or_nonempty k with _ | _
  · simp [det_isEmpty]
  let μ : k → ℝ := hX.isHermitian.eigenvalues
  have hμ : ∀ i : k, 0 ≤ μ i := hX.eigenvalues_nonneg
  have hdet : X.det.re = ∏ i : k, μ i := by
    rw [hX.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]; rfl
  have htr : X.trace.re = ∑ i : k, μ i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]; rfl
  have hk_pos : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _i : k, (Fintype.card k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : k ↦ (Fintype.card k : ℝ)⁻¹) μ (fun _ _ ↦ by positivity) hw fun i _ ↦ hμ i
  rw [← Finset.mul_sum, inv_mul_eq_div, Real.finsetProd_rpow Finset.univ μ fun i _ ↦ hμ i]
    at hamgm
  have hprod_nn : 0 ≤ ∏ i : k, μ i := Finset.prod_nonneg fun i _ ↦ hμ i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm (Fintype.card k)
  rw [Real.rpow_inv_natCast_pow hprod_nn Fintype.card_ne_zero, div_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hk_pos.le (Fintype.card k))
  rwa [mul_div_cancel₀ _ (pow_ne_zero _ hk_pos.ne'), ← hdet, ← htr] at hmul

private lemma prop44_complex_of_re {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) (c : ℕ)
    (eL eR : ℕ) (hre : (c : ℝ) ^ (Fintype.card m * Fintype.card n) *
        (A.det.re + A.partialTraceLeft.det.re ^ eL) ≤
      A.trace.re ^ (Fintype.card m * Fintype.card n) + A.partialTraceRight.det.re ^ eR) :
    (c : ℂ) ^ (Fintype.card m * Fintype.card n) *
        (A.det + A.partialTraceLeft.det ^ eL) ≤
      A.trace ^ (Fintype.card m * Fintype.card n) + A.partialTraceRight.det ^ eR := by
  have hc := Complex.real_le_real.mpr hre
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    complex_ofReal_det_re_of_psd hA, complex_ofReal_det_re_of_psd hA.partialTraceLeft,
    complex_ofReal_det_re_of_psd hA.partialTraceRight, ofReal_re_trace_of_posSemidef hA] using hc

/-- Quantitative Ando-type partial-trace determinant inequality (`tr₂` form): for positive
semidefinite `A : Matrix (m × n) (m × n) ℂ`,
`(card n) ^ (card m * card n) * (A.det.re + A.partialTraceLeft.det.re ^ card m) ≤
A.trace.re ^ (card m * card n) + A.partialTraceRight.det.re ^ card n`. -/
theorem trace_pow_add_det_partialTraceRight_pow_ge {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (Fintype.card n : ℝ) ^ (Fintype.card m * Fintype.card n) *
        (A.det.re + A.partialTraceLeft.det.re ^ Fintype.card m) ≤
      A.trace.re ^ (Fintype.card m * Fintype.card n) +
        A.partialTraceRight.det.re ^ Fintype.card n := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [Matrix.trace, det_isEmpty]
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Matrix.trace, det_isEmpty]
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (Fintype.card n : ℝ) ^ (Fintype.card m * Fintype.card n) * A.det.re ≤
      A.partialTraceRight.det.re ^ Fintype.card n := by
    have hmul := mul_le_mul_of_nonneg_left (det_le_det_partialTraceRight_div_pow hA)
      (pow_nonneg hn_pos.le (Fintype.card m * Fintype.card n))
    rw [div_pow, ← pow_mul,
      mul_div_cancel₀ _ (pow_ne_zero (Fintype.card m * Fintype.card n) hn_pos.ne')] at hmul
    exact hmul
  have h2 : (Fintype.card n : ℝ) ^ (Fintype.card m * Fintype.card n) *
        A.partialTraceLeft.det.re ^ Fintype.card m ≤
      A.trace.re ^ (Fintype.card m * Fintype.card n) := by
    have hamgm := card_pow_mul_det_re_le_trace_re_pow hA.partialTraceLeft
    have hnn : 0 ≤ (Fintype.card n : ℝ) ^ Fintype.card n * A.partialTraceLeft.det.re :=
      mul_nonneg (pow_nonneg hn_pos.le _) hA.partialTraceLeft.re_det_nonneg
    have hpow := pow_le_pow_left₀ hnn hamgm (Fintype.card m)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card n) (Fintype.card m),
      trace_partialTraceLeft] at hpow
    exact hpow
  rw [mul_add, add_comm (A.trace.re ^ (Fintype.card m * Fintype.card n))]
  exact add_le_add h1 h2

/-- `ComplexOrder` formulation of `trace_pow_add_det_partialTraceRight_pow_ge`. -/
theorem trace_pow_add_det_partialTraceRight_pow_ge_complex {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (Fintype.card n : ℂ) ^ (Fintype.card m * Fintype.card n) *
        (A.det + A.partialTraceLeft.det ^ Fintype.card m) ≤
      A.trace ^ (Fintype.card m * Fintype.card n) +
        A.partialTraceRight.det ^ Fintype.card n :=
  prop44_complex_of_re hA (Fintype.card n) (Fintype.card m) (Fintype.card n)
    (trace_pow_add_det_partialTraceRight_pow_ge hA)

/-- Quantitative Ando-type partial-trace determinant inequality (`tr₁` form): for positive
semidefinite `A : Matrix (m × n) (m × n) ℂ`,
`(card m) ^ (card m * card n) * (A.det.re + A.partialTraceRight.det.re ^ card n) ≤
A.trace.re ^ (card m * card n) + A.partialTraceLeft.det.re ^ card m`. -/
theorem trace_pow_add_det_partialTraceLeft_pow_ge {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (Fintype.card m : ℝ) ^ (Fintype.card m * Fintype.card n) *
        (A.det.re + A.partialTraceRight.det.re ^ Fintype.card n) ≤
      A.trace.re ^ (Fintype.card m * Fintype.card n) +
        A.partialTraceLeft.det.re ^ Fintype.card m := by
  have hswap := trace_pow_add_det_partialTraceRight_pow_ge ((posSemidef_blockSwap A).mpr hA)
  rwa [mul_comm (Fintype.card n) (Fintype.card m), det_blockSwap, trace_blockSwap,
    ← partialTraceRight_eq_partialTraceLeft_blockSwap,
    ← partialTraceLeft_eq_partialTraceRight_blockSwap] at hswap

/-- `ComplexOrder` formulation of `trace_pow_add_det_partialTraceLeft_pow_ge`. -/
theorem trace_pow_add_det_partialTraceLeft_pow_ge_complex {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (Fintype.card m : ℂ) ^ (Fintype.card m * Fintype.card n) *
        (A.det + A.partialTraceRight.det ^ Fintype.card n) ≤
      A.trace ^ (Fintype.card m * Fintype.card n) +
        A.partialTraceLeft.det ^ Fintype.card m := by
  have hswap :=
    trace_pow_add_det_partialTraceRight_pow_ge_complex ((posSemidef_blockSwap A).mpr hA)
  rwa [mul_comm (Fintype.card n) (Fintype.card m), det_blockSwap, trace_blockSwap,
    ← partialTraceRight_eq_partialTraceLeft_blockSwap,
    ← partialTraceLeft_eq_partialTraceRight_blockSwap] at hswap

end Prop44

/-! ### 2. Matrix Modulus Determinant and Trace Bridges -/

section ModulusSpectral

/-- The determinant of the matrix modulus `CFC.abs A` equals `‖A.det‖`:
`(CFC.abs A).det.re = ‖A.det‖`. -/
theorem det_re_abs_eq_norm_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (CFC.abs A).det.re = ‖A.det‖ := by
  have hsq_c : (CFC.abs A).det ^ 2 = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    calc (CFC.abs A).det ^ 2 = (CFC.abs A * CFC.abs A).det := by rw [sq, det_mul]
      _ = (Aᴴ * A).det := by rw [Matrix.abs_mul_self]
      _ = star A.det * A.det := by rw [det_mul, det_conjTranspose]
      _ = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hre : (CFC.abs A).det.re ^ 2 = ‖A.det‖ ^ 2 := by
    have him : (CFC.abs A).det.im = 0 := by
      simpa using congrArg Complex.im (complex_ofReal_det_re_of_psd (posSemidef_abs A)).symm
    have hr := congrArg Complex.re hsq_c
    rwa [complex_pow_re_of_im_zero him 2, Complex.ofReal_re] at hr
  exact (sq_eq_sq₀ (posSemidef_abs A).re_det_nonneg (norm_nonneg _)).mp hre

section AbsNoDecidable

attribute [local instance] Classical.decEq

/-- The trace of `A.hermitianPart` is bounded above by the trace of the matrix modulus `CFC.abs A`:
`A.hermitianPart.trace.re ≤ (CFC.abs A).trace.re`. -/
theorem trace_hermitianPart_le_trace_abs {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) : A.hermitianPart.trace.re ≤ (CFC.abs A).trace.re := by
  have htrace_eq : ∀ {H : Matrix n n ℂ} (hH : H.IsHermitian),
      H.trace.re = ∑ i : Fin (Fintype.card n), hH.eigenvalues₀ i := fun {H} hH ↦ by
    rw [hH.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    change ∑ i, hH.eigenvalues i = ∑ i : Fin (Fintype.card n), hH.eigenvalues₀ i
    refine Fintype.sum_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm _ _ fun k ↦ ?_
    rw [← hH.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
  rw [htrace_eq A.isHermitian_hermitianPart, htrace_eq (isHermitian_abs A)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← singularValues_toEuclideanLin_eq_eigenvalues₀_abs A i]
  exact eigenvalues₀_hermitianPart_le_singularValues A i

private lemma abs_blockSwap {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix (m × n) (m × n) ℂ) : CFC.abs (blockSwap A) = blockSwap (CFC.abs A) := by
  rw [CFC.abs, star_eq_conjTranspose]
  refine (CFC.sqrt_eq_iff ((blockSwap A)ᴴ * blockSwap A) (blockSwap (CFC.abs A))
    (posSemidef_conjTranspose_mul_self _).nonneg
    ((posSemidef_blockSwap (CFC.abs A)).mpr (posSemidef_abs A)).nonneg).mpr ?_
  rw [← blockSwap_mul, Matrix.abs_mul_self, blockSwap_mul, blockSwap_conjTranspose]

end AbsNoDecidable

end ModulusSpectral

/-! ### 3. Yang–Lu–Chen and Sector-Matrix Modulus Inequalities -/

section SectorAndo

private lemma partialTraceLeft_hermitianPart {m n : Type*} [Fintype m]
    (A : Matrix (m × n) (m × n) ℂ) :
    A.hermitianPart.partialTraceLeft = A.partialTraceLeft.hermitianPart := by
  ext i j
  simp only [partialTraceLeft_apply, hermitianPart_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, star_sum]

private lemma partialTraceRight_hermitianPart {m n : Type*} [Fintype n]
    (A : Matrix (m × n) (m × n) ℂ) :
    A.hermitianPart.partialTraceRight = A.partialTraceRight.hermitianPart := by
  ext i j
  simp only [partialTraceRight_apply, hermitianPart_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, star_sum]

private lemma cos_pow_mul_norm_det_partialTraceLeft_pow_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} {α : ℝ}
    (hα : 0 ≤ α ∧ α < Real.pi / 2) (hA : IsSectorMatrix A α) :
    Real.cos α ^ (Fintype.card m * Fintype.card n) *
        ‖A.partialTraceLeft.det‖ ^ Fintype.card m ≤
      A.hermitianPart.partialTraceLeft.det.re ^ Fintype.card m := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hlin := hA.partialTraceLeft.cos_pow_mul_norm_det_le hα
  rw [← partialTraceLeft_hermitianPart] at hlin
  have hpow := pow_le_pow_left₀ (by positivity) hlin (Fintype.card m)
  rwa [mul_pow, ← pow_mul, mul_comm (Fintype.card n) (Fintype.card m)] at hpow

private lemma cos_pow_mul_norm_det_partialTraceRight_pow_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix (m × n) (m × n) ℂ}
    {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2) (hA : IsSectorMatrix A α) :
    Real.cos α ^ (Fintype.card m * Fintype.card n) *
        ‖A.partialTraceRight.det‖ ^ Fintype.card n ≤
      A.hermitianPart.partialTraceRight.det.re ^ Fintype.card n := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hlin := hA.partialTraceRight.cos_pow_mul_norm_det_le hα
  rw [← partialTraceRight_hermitianPart] at hlin
  have hpow := pow_le_pow_left₀ (by positivity) hlin (Fintype.card n)
  rwa [mul_pow, ← pow_mul] at hpow

/-- Yang–Lu–Chen partial-trace determinant inequality for sector matrices: for any sector matrix
`A : Matrix (m × n) (m × n) ℂ` of angle `0 ≤ α < π / 2`,
`Real.cos α ^ (card m * card n) * (‖A.partialTraceLeft.det‖ ^ card m +
  ‖A.partialTraceRight.det‖ ^ card n) ≤
(CFC.abs A).trace.re ^ (card m * card n) + (CFC.abs A).det.re`. -/
theorem IsSectorMatrix.cos_pow_mul_norm_det_partialTrace_add_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hA : IsSectorMatrix A α) :
    Real.cos α ^ (Fintype.card m * Fintype.card n) *
        (‖A.partialTraceLeft.det‖ ^ Fintype.card m +
          ‖A.partialTraceRight.det‖ ^ Fintype.card n) ≤
      (CFC.abs A).trace.re ^ (Fintype.card m * Fintype.card n) + (CFC.abs A).det.re := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [det_isEmpty]
  rcases isEmpty_or_nonempty n with _ | _
  · simp [det_isEmpty]
  have hH_psd : A.hermitianPart.PosSemidef := hA.posDef_hermitianPart.posSemidef
  have hlin_c := Complex.re_le_re (det_partialTrace_pow_add_le_trace_pow_add_det hH_psd)
  have hlin : A.hermitianPart.partialTraceLeft.det.re ^ Fintype.card m +
        A.hermitianPart.partialTraceRight.det.re ^ Fintype.card n ≤
      A.hermitianPart.trace.re ^ (Fintype.card m * Fintype.card n) + A.hermitianPart.det.re := by
    simpa only [Complex.add_re,
      complex_pow_re_of_im_zero
        (by simpa using congrArg Complex.im (complex_ofReal_det_re_of_psd
          hH_psd.partialTraceLeft).symm),
      complex_pow_re_of_im_zero
        (by simpa using congrArg Complex.im (complex_ofReal_det_re_of_psd
          hH_psd.partialTraceRight).symm),
      complex_pow_re_of_im_zero (trace_im_eq_zero_of_posSemidef hH_psd)] using hlin_c
  have htr : A.hermitianPart.trace.re ^ (Fintype.card m * Fintype.card n) ≤
      (CFC.abs A).trace.re ^ (Fintype.card m * Fintype.card n) :=
    pow_le_pow_left₀ (by simpa [RCLike.re_eq_complex_re] using
      (RCLike.nonneg_iff.mp hH_psd.trace_nonneg).1) (trace_hermitianPart_le_trace_abs A) _
  have hdet : A.hermitianPart.det.re ≤ (CFC.abs A).det.re := by
    rw [det_re_abs_eq_norm_det]
    exact det_hermitianPart_le_norm_det hA.posDef_hermitianPart
  rw [mul_add]
  exact (add_le_add (cos_pow_mul_norm_det_partialTraceLeft_pow_le hα hA)
    (cos_pow_mul_norm_det_partialTraceRight_pow_le hα hA)).trans
    (hlin.trans (add_le_add htr hdet))

/-- Sector-matrix Ando-type partial-trace determinant inequality (`tr₁` form): for any sector
matrix `A : Matrix (m × n) (m × n) ℂ` of angle `0 ≤ α < π / 2`,
`(card m * Real.cos α) ^ (card m * card n) * ((CFC.abs A).det.re +
  ‖A.partialTraceRight.det‖ ^ card n) ≤
(CFC.abs A).trace.re ^ (card m * card n) + ‖A.partialTraceLeft.det‖ ^ card m`. -/
theorem IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceLeft_ge {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hA : IsSectorMatrix A α) :
    (Fintype.card m * Real.cos α) ^ (Fintype.card m * Fintype.card n) *
        ((CFC.abs A).det.re + ‖A.partialTraceRight.det‖ ^ Fintype.card n) ≤
      (CFC.abs A).trace.re ^ (Fintype.card m * Fintype.card n) +
        ‖A.partialTraceLeft.det‖ ^ Fintype.card m := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [det_isEmpty]
  rcases isEmpty_or_nonempty n with _ | _
  · simp [det_isEmpty]
  have hH_psd : A.hermitianPart.PosSemidef := hA.posDef_hermitianPart.posSemidef
  have hdetA : Real.cos α ^ (Fintype.card m * Fintype.card n) * (CFC.abs A).det.re ≤
      A.hermitianPart.det.re := by
    rw [det_re_abs_eq_norm_det]
    simpa [Fintype.card_prod] using hA.cos_pow_mul_norm_det_le hα
  have hdetL : A.hermitianPart.partialTraceLeft.det.re ^ Fintype.card m ≤
      ‖A.partialTraceLeft.det‖ ^ Fintype.card m := by
    rw [partialTraceLeft_hermitianPart]
    have hpd := hA.partialTraceLeft.posDef_hermitianPart
    exact pow_le_pow_left₀ hpd.posSemidef.re_det_nonneg (det_hermitianPart_le_norm_det hpd) _
  have htr : A.hermitianPart.trace.re ^ (Fintype.card m * Fintype.card n) ≤
      (CFC.abs A).trace.re ^ (Fintype.card m * Fintype.card n) :=
    pow_le_pow_left₀ (by simpa [RCLike.re_eq_complex_re] using
      (RCLike.nonneg_iff.mp hH_psd.trace_nonneg).1) (trace_hermitianPart_le_trace_abs A) _
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add hdetA (cos_pow_mul_norm_det_partialTraceRight_pow_le hα hA))
    (pow_nonneg (Nat.cast_nonneg (Fintype.card m)) (Fintype.card m * Fintype.card n))
  rw [← mul_add, ← mul_assoc, ← mul_pow] at hmul
  exact hmul.trans ((trace_pow_add_det_partialTraceLeft_pow_ge hH_psd).trans
    (add_le_add htr hdetL))

/-- Sector-matrix Ando-type partial-trace determinant inequality (`tr₂` form): for any sector
matrix `A : Matrix (m × n) (m × n) ℂ` of angle `0 ≤ α < π / 2`,
`(card n * Real.cos α) ^ (card m * card n) * ((CFC.abs A).det.re +
  ‖A.partialTraceLeft.det‖ ^ card m) ≤
(CFC.abs A).trace.re ^ (card m * card n) + ‖A.partialTraceRight.det‖ ^ card n`. -/
theorem IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceRight_ge {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} {α : ℝ} (hα : 0 ≤ α ∧ α < Real.pi / 2)
    (hA : IsSectorMatrix A α) :
    (Fintype.card n * Real.cos α) ^ (Fintype.card m * Fintype.card n) *
        ((CFC.abs A).det.re + ‖A.partialTraceLeft.det‖ ^ Fintype.card m) ≤
      (CFC.abs A).trace.re ^ (Fintype.card m * Fintype.card n) +
        ‖A.partialTraceRight.det‖ ^ Fintype.card n := by
  have hswap := hA.blockSwap.abs_trace_pow_add_norm_det_partialTraceLeft_ge hα
  rwa [mul_comm (Fintype.card n) (Fintype.card m), abs_blockSwap, det_blockSwap, trace_blockSwap,
    ← partialTraceRight_eq_partialTraceLeft_blockSwap,
    ← partialTraceLeft_eq_partialTraceRight_blockSwap] at hswap

end SectorAndo

/-! ### 4. Concrete `Fin 2 × Fin 2` Strict Witnesses -/

section Witnesses

/-- Strict verification of both real-part and `ComplexOrder` quantitative Ando-type determinant
inequalities on the non-diagonal complex `Fin 2 × Fin 2` positive definite witness
`section4Witness`. -/
theorem section4Witness_prop44_strict :
    let A := section4Witness
    A.PosSemidef ∧
      ((2 : ℝ) ^ (2 * 2) * (A.det.re + A.partialTraceRight.det.re ^ 2) <
        A.trace.re ^ (2 * 2) + A.partialTraceLeft.det.re ^ 2) ∧
      ((2 : ℝ) ^ (2 * 2) * (A.det.re + A.partialTraceLeft.det.re ^ 2) <
        A.trace.re ^ (2 * 2) + A.partialTraceRight.det.re ^ 2) ∧
      ((2 : ℂ) ^ (2 * 2) * (A.det + A.partialTraceRight.det ^ 2) <
        A.trace ^ (2 * 2) + A.partialTraceLeft.det ^ 2) ∧
      ((2 : ℂ) ^ (2 * 2) * (A.det + A.partialTraceLeft.det ^ 2) <
        A.trace ^ (2 * 2) + A.partialTraceRight.det ^ 2) := by
  dsimp only
  obtain ⟨hpsd, htrL, htrR, htr, hdet, -⟩ := section4Witness_strict_bounds
  have hre1 : (2 : ℝ) ^ (2 * 2) *
        (section4Witness.det.re + section4Witness.partialTraceRight.det.re ^ 2) <
      section4Witness.trace.re ^ (2 * 2) + section4Witness.partialTraceLeft.det.re ^ 2 := by
    rw [hdet, htrR, htr, htrL]; norm_num
  have hre2 : (2 : ℝ) ^ (2 * 2) *
        (section4Witness.det.re + section4Witness.partialTraceLeft.det.re ^ 2) <
      section4Witness.trace.re ^ (2 * 2) + section4Witness.partialTraceRight.det.re ^ 2 := by
    rw [hdet, htrL, htr, htrR]; norm_num
  refine ⟨hpsd, hre1, hre2, ?_, ?_⟩ <;>
    · rw [hdet, htrL, htrR, htr]
      refine lt_of_le_of_ne (RCLike.le_iff_re_im.mpr ⟨by norm_num, by norm_num⟩) ?_
      intro h
      have hr := congrArg Complex.re h
      norm_num at hr

/-- Concrete non-Hermitian `Fin 2 × Fin 2` witness on `sectorWitness` at angle `α = π / 4`,
verifying `0 < (CFC.abs sectorWitness).det.re`,
`(CFC.abs sectorWitness).det.re = ‖sectorWitness.det‖`,
`sectorWitness.hermitianPart.trace.re ≤ (CFC.abs sectorWitness).trace.re`, and strict inequalities
in the Yang–Lu–Chen and sector-matrix modulus determinant bounds. -/
theorem sectorWitness_section4_properties :
    sectorWitness ≠ sectorWitnessᴴ ∧ IsSectorMatrix sectorWitness (Real.pi / 4) ∧
      0 < (CFC.abs sectorWitness).det.re ∧
      (CFC.abs sectorWitness).det.re = ‖sectorWitness.det‖ ∧
      sectorWitness.hermitianPart.trace.re ≤ (CFC.abs sectorWitness).trace.re ∧
      (Real.cos (Real.pi / 4) ^ (2 * 2) *
          (‖sectorWitness.partialTraceLeft.det‖ ^ 2 +
            ‖sectorWitness.partialTraceRight.det‖ ^ 2) <
        (CFC.abs sectorWitness).trace.re ^ (2 * 2) + (CFC.abs sectorWitness).det.re) ∧
      ((2 * Real.cos (Real.pi / 4)) ^ (2 * 2) *
          ((CFC.abs sectorWitness).det.re + ‖sectorWitness.partialTraceRight.det‖ ^ 2) <
        (CFC.abs sectorWitness).trace.re ^ (2 * 2) +
          ‖sectorWitness.partialTraceLeft.det‖ ^ 2) ∧
      ((2 * Real.cos (Real.pi / 4)) ^ (2 * 2) *
          ((CFC.abs sectorWitness).det.re + ‖sectorWitness.partialTraceLeft.det‖ ^ 2) <
        (CFC.abs sectorWitness).trace.re ^ (2 * 2) +
          ‖sectorWitness.partialTraceRight.det‖ ^ 2) := by
  have hα : (0 : ℝ) ≤ Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsw := isSectorMatrix_sectorWitness
  have hdet_eq : (CFC.abs sectorWitness).det.re = ‖sectorWitness.det‖ :=
    det_re_abs_eq_norm_det sectorWitness
  have hdet_pos : 0 < (CFC.abs sectorWitness).det.re := by
    rw [hdet_eq]
    have hpd := hsw.posDef_hermitianPart
    have hpos_herm : 0 < sectorWitness.hermitianPart.det.re := by
      rw [hpd.isHermitian.det_eq_prod_eigenvalues]
      simpa [← Complex.ofReal_prod] using Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i
    exact hpos_herm.trans_le (det_hermitianPart_le_norm_det hpd)
  have htr_le : sectorWitness.hermitianPart.trace.re ≤ (CFC.abs sectorWitness).trace.re :=
    trace_hermitianPart_le_trace_abs sectorWitness
  have htr_re : sectorWitness.hermitianPart.trace.re = 11 := by
    norm_num [trace, Fintype.sum_prod_type, Fin.sum_univ_two, hermitianPart_apply,
      sectorWitness_apply, map_ofNat]
  have htr_abs_ge : 11 ≤ (CFC.abs sectorWitness).trace.re := htr_re ▸ htr_le
  have hdet_re_h : sectorWitness.hermitianPart.det.re = 40 := by
    let u : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 1) then 0 else 1
    let d : Fin 2 × Fin 2 → ℂ := fun _ ↦ 2
    let Dinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := diagonal fun _ ↦ (1 / 2 : ℂ)
    have hH_eq : sectorWitness.hermitianPart = diagonal d + vecMulVec u (star u) := by
      ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
      fin_cases i₁ <;> fin_cases l₁ <;> fin_cases i₂ <;> fin_cases l₂ <;>
        simp [hermitianPart_apply, sectorWitness_apply, u, d, vecMulVec_apply] <;> ring
    have hD_mul : diagonal d * Dinv = 1 := by
      ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩
      fin_cases i₁ <;> fin_cases l₁ <;> fin_cases i₂ <;> fin_cases l₂ <;> simp [d, Dinv]
    have hfac :
        sectorWitness.hermitianPart = diagonal d * (1 + vecMulVec (Dinv *ᵥ u) (star u)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_vecMulVec, ← Matrix.mul_assoc, hD_mul,
        Matrix.one_mul, hH_eq]
    have hdetD : (diagonal d).det = 16 := by
      rw [det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two]
      simp [d]; norm_num
    have hdet_full : sectorWitness.hermitianPart.det = 40 := by
      rw [hfac, det_mul, hdetD, det_add_vecMulVec, det_one, adjugate_one, one_mulVec]
      norm_num [Dinv, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, u, map_ofNat]
    rw [hdet_full]; norm_num
  have hdet_abs_le : (CFC.abs sectorWitness).det.re ≤ 160 := by
    have hlin := hsw.norm_det_le hα
    rw [Fintype.card_prod, Fintype.card_fin, Real.cos_pi_div_four, hdet_re_h] at hlin
    have hcos4 : ((Real.sqrt 2 / 2 : ℝ)⁻¹) ^ (2 * 2) = 4 := by
      rw [show (2 * 2 : ℕ) = 4 by rfl, inv_pow]
      have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by ring_nf; norm_num
      rw [show (Real.sqrt 2 / 2 : ℝ) ^ 4 = ((Real.sqrt 2 / 2 : ℝ) ^ 2) ^ 2 by ring, hsq]
      norm_num
    rw [← hdet_eq, hcos4] at hlin
    linarith
  have hpt_det_eq : ∀ M ∈ ({sectorWitness.partialTraceLeft, sectorWitness.partialTraceRight} :
      Finset (Matrix (Fin 2) (Fin 2) ℂ)), M.det = 30 - Complex.I := by
    rintro M hM
    rcases (by simpa using hM : M = _ ∨ M = _) with rfl | rfl
    · have h00 : sectorWitness.partialTraceLeft 0 0 = 6 + Complex.I := by
        simp [partialTraceLeft_apply, Fin.sum_univ_two, sectorWitness_apply]; ring
      have h01 : sectorWitness.partialTraceLeft 0 1 = 1 := by
        simp [partialTraceLeft_apply, Fin.sum_univ_two, sectorWitness_apply]
      have h10 : sectorWitness.partialTraceLeft 1 0 = 1 := by
        simp [partialTraceLeft_apply, Fin.sum_univ_two, sectorWitness_apply]
      have h11 : sectorWitness.partialTraceLeft 1 1 = 5 - Complex.I := by
        simp [partialTraceLeft_apply, Fin.sum_univ_two, sectorWitness_apply]; ring
      rw [det_fin_two, h00, h01, h10, h11]
      linear_combination -Complex.I_sq
    · have h00 : sectorWitness.partialTraceRight 0 0 = 6 + Complex.I := by
        simp [partialTraceRight_apply, Fin.sum_univ_two, sectorWitness_apply]; ring
      have h01 : sectorWitness.partialTraceRight 0 1 = 1 := by
        simp [partialTraceRight_apply, Fin.sum_univ_two, sectorWitness_apply]
      have h10 : sectorWitness.partialTraceRight 1 0 = 1 := by
        simp [partialTraceRight_apply, Fin.sum_univ_two, sectorWitness_apply]
      have h11 : sectorWitness.partialTraceRight 1 1 = 5 - Complex.I := by
        simp [partialTraceRight_apply, Fin.sum_univ_two, sectorWitness_apply]; ring
      rw [det_fin_two, h00, h01, h10, h11]
      linear_combination -Complex.I_sq
  have hnorm_L : ‖sectorWitness.partialTraceLeft.det‖ ^ 2 = 901 := by
    rw [hpt_det_eq _ (by simp), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hnorm_R : ‖sectorWitness.partialTraceRight.det‖ ^ 2 = 901 := by
    rw [hpt_det_eq _ (by simp), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hcos4 : Real.cos (Real.pi / 4) ^ (2 * 2) = 1 / 4 := by
    rw [Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by ring_nf; norm_num
    rw [show (2 * 2 : ℕ) = 4 by rfl,
      show (Real.sqrt 2 / 2 : ℝ) ^ 4 = ((Real.sqrt 2 / 2 : ℝ) ^ 2) ^ 2 by ring, hsq]
    norm_num
  have htr_pow : (14641 : ℝ) ≤ (CFC.abs sectorWitness).trace.re ^ (2 * 2) := by
    calc (14641 : ℝ) = (11 : ℝ) ^ (2 * 2) := by norm_num
      _ ≤ (CFC.abs sectorWitness).trace.re ^ (2 * 2) := pow_le_pow_left₀ (by norm_num) htr_abs_ge _
  refine ⟨sectorWitness_ne_conjTranspose, hsw, hdet_pos, hdet_eq, htr_le, ?_, ?_, ?_⟩
  · rw [hcos4, hnorm_L, hnorm_R]
    calc (1 / 4 : ℝ) * (901 + 901) < 14641 + 0 := by norm_num
      _ ≤ (CFC.abs sectorWitness).trace.re ^ (2 * 2) + (CFC.abs sectorWitness).det.re :=
          add_le_add htr_pow hdet_pos.le
  · rw [mul_pow, hcos4, hnorm_L, hnorm_R, show (2 : ℝ) ^ (2 * 2) = 16 by norm_num]
    calc (16 : ℝ) * (1 / 4) * ((CFC.abs sectorWitness).det.re + 901)
        ≤ 16 * (1 / 4) * (160 + 901) := by gcongr
      _ < 14641 + 901 := by norm_num
      _ ≤ (CFC.abs sectorWitness).trace.re ^ (2 * 2) + 901 := add_le_add htr_pow le_rfl
  · rw [mul_pow, hcos4, hnorm_L, hnorm_R, show (2 : ℝ) ^ (2 * 2) = 16 by norm_num]
    calc (16 : ℝ) * (1 / 4) * ((CFC.abs sectorWitness).det.re + 901)
        ≤ 16 * (1 / 4) * (160 + 901) := by gcongr
      _ < 14641 + 901 := by norm_num
      _ ≤ (CFC.abs sectorWitness).trace.re ^ (2 * 2) + 901 := add_le_add htr_pow le_rfl

end Witnesses

end Papers.arxiv_2003_04520
