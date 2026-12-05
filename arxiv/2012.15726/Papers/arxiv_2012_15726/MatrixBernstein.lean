module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geovani Rizk, Igor Colin, Albert Thomas,
   Moez Draief, "Refined bounds for randomized experimental design", arXiv:2012.15726,
   https://arxiv.org/abs/2012.15726. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15726.MatrixLemmas
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrix Bennett and Bernstein Inequalities (`arxiv:2012.15726`)

Formalizes Appendix A.2.2 (`concentration.tex`, lines 287–399) from
Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`), built on `Mathlib`, `TauCeti`, `PaperLib`,
and `Papers.«arxiv-2012.15726».MatrixLemmas`:

1. **Matrix Bennett MGF and Tail Bounds (`lma:bennett`, `thm:bennett`)**:
   `bennett_mgf_bound` (one-sided Loewner upper bound `X ≤ L • 1`),
   `bennett_mgf_bound_of_norm_le` (two-sided norm bound `‖X‖ ≤ L`),
   one-sided `bennett_matrix_lambdaMax`, repaired two-sided `bennett_matrix_norm`
   (prefactor `2 * d`),
   and the 1×1 Rademacher counterexample `not_bennett_matrix_norm_prefactor_one` to prefactor `d`.
2. **Matrix Bernstein MGF and Tail Bounds (`lma:bernstein`, `thm:bernstein`)**:
   `bernstein_mgf_bound` (scalar-variance RHS `((t²/2)/(1 - c*t) * σ²) • 1`),
   `bernstein_mgf_bound_loewner` (Loewner moment condition with matrix-variance RHS),
   `not_bernstein_mgf_bound_matrix_var` (2×2 diagonal counterexample showing norm-only moment
   bounds do not yield the matrix-variance exponent), `bernstein_matrix_lambdaMax`,
   `bernstein_matrix_norm`, and `not_bernstein_matrix_norm_prefactor_one`.

## Source correspondence

* `concentration.tex`:
  - `lma:bennett`: `bennett_mgf_bound`, `bennett_mgf_bound_of_norm_le`.
  - `thm:bennett`: `bennett_matrix_lambdaMax`, `bennett_matrix_norm`,
    `not_bennett_matrix_norm_prefactor_one`.
  - `lma:bernstein`: `bernstein_mgf_bound`, `bernstein_mgf_bound_loewner`,
    `not_bernstein_mgf_bound_matrix_var`.
  - `thm:bernstein`: `bernstein_matrix_lambdaMax`, `bernstein_matrix_norm`,
    `not_bernstein_matrix_norm_prefactor_one`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2012_15726

/-! ### Private Helpers -/

section Helpers

private lemma isSymm_finsetSum_mc2 {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iIndepFun_fin1_mc2 {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hS : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h0, fun i _ ↦ Subsingleton.elim i 0⟩
    simp [hS]
  · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rw [Subsingleton.elim i 0] at hi; exact h0 hi
    simp [hS]

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma l2_opNorm_one_eq_one [Nonempty d] : ‖(1 : Matrix d d ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const (1 : ℝ), norm_one]

private lemma cfc_diagonal_real (f : ℝ → ℝ) (v : d → ℝ) :
    cfc f (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ f (v i)) := by
  have hD : (Matrix.diagonal v).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal v)
  apply Matrix.toEuclideanLin.injective
  apply (EuclideanSpace.basisFun d ℝ).toBasis.ext
  intro i
  have heig : Matrix.toEuclideanLin (Matrix.diagonal v)
      ((EuclideanSpace.basisFun d ℝ).toBasis i) =
      (v i) • ((EuclideanSpace.basisFun d ℝ).toBasis i) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
  simp [Matrix.diagonal_apply]

private lemma measurable_posPart : Measurable (posPart : Matrix d d ℝ → Matrix d d ℝ) := by
  have h : (posPart : Matrix d d ℝ → Matrix d d ℝ) = fun M ↦ cfc (fun x : ℝ ↦ max x 0) M := by
    funext M; exact posPart_def M
  rw [h]
  exact TauCeti.measurable_matrix_cfc (continuous_id.max continuous_const)

private lemma isSymm_integral_mc2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun r A ↦ Matrix.transpose_smul r A }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]
  exact integral_congr_ae hf_symm

private lemma posSemidef_integral_mc2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_psd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) : (∫ ω, f ω ∂μ).PosSemidef := by
  have hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm := by
    filter_upwards [hf_psd] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_integral_mc2 hf_int hf_symm)) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, f ω ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ f ω *ᵥ v) ∂μ :=
    (L.integral_comp_comm hf_int).symm
  rw [hL]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf_psd] with ω hω
  exact hω.re_dotProduct_nonneg v

private lemma integral_mono_loewner_ae_mc2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  refine posSemidef_integral_mc2 (hg.sub hf) ?_
  filter_upwards [hfg] with ω hω
  exact Matrix.le_iff.mp hω

private lemma norm_exp_le_of_symm_mc2 {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ}
    (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hle : |hH.eigenvalues i| ≤ ‖A‖ := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    exact norm_le_pi_norm hH.eigenvalues i
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hle.trans hAr))

private lemma trace_exp_smul_one_eq_mc2 (c : ℝ) :
    (exp (c • (1 : Matrix d d ℝ))).trace = (Fintype.card d : ℝ) * Real.exp c := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have h1 : (1 : Matrix d d ℝ).IsHermitian := Matrix.isHermitian_one
  have hc1 : (c • (1 : Matrix d d ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul c)
  rw [← CFC.real_exp_eq_normedSpace_exp hc1.isSelfAdjoint,
    ← cfc_comp_smul c Real.exp (1 : Matrix d d ℝ) Real.continuous_exp.continuousOn
      h1.isSelfAdjoint,
    h1.trace_cfc]
  have heig (i : d) : h1.eigenvalues i = 1 := by
    have hmem : h1.eigenvalues i ∈ spectrum ℝ (1 : Matrix d d ℝ) := by
      rw [h1.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have : Nonempty d := ⟨i⟩
    simpa [spectrum.one_eq] using hmem
  simp [heig]

end Helpers

/-! ### 4. Matrix Bennett Lemma and Tail Bounds (`lma:bennett`, `thm:bennett`) -/

section MatrixBennettPaper

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma bennettPhi_div_sq_le_bernstein {L t : ℝ} (hL : 0 < L) (ht0 : 0 ≤ t)
    (htL : t < 3 / L) :
    ProbabilityTheory.bennettPhi (t * L) / L ^ 2 ≤ (t ^ 2 / 2) / (1 - t * L / 3) := by
  have hlt3 : t * L < 3 := (lt_div_iff₀ hL).mp htL
  have hden : 0 < 1 - t * L / 3 := by linarith
  have hexp : Real.exp (t * L) ≤
      1 + t * L + ((t * L) ^ 2 / (2 * (1 - t * L / 3))) := by
    have hmat := Matrix.exp_smul_le_one_add_add_sq (X := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      Matrix.isSymm_one (b := 1) (θ := t * L) (by simp) (mul_nonneg ht0 hL.le)
      (by simpa using hlt3)
    have h00 := (Matrix.le_iff.mp hmat).re_dotProduct_nonneg (fun _ : Fin 1 ↦ 1)
    have hdiag : (t * L) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ : Fin 1 ↦ t * L) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hexp_diag : exp (Matrix.diagonal (fun _ : Fin 1 ↦ t * L)) =
        Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (t * L)) := by
      let _ : NormedAlgebra ℝ (Matrix (Fin 1) (Fin 1) ℝ) := Matrix.l2OpNormedAlgebraReal
      have hH : (Matrix.diagonal (fun _ : Fin 1 ↦ t * L)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
      rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint, cfc_diagonal_real]
    rw [hdiag, hexp_diag] at h00
    simp only [RCLike.re_to_real, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, star_trivial, one_mul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      one_pow, smul_eq_mul, mul_one] at h00
    linarith
  rw [ProbabilityTheory.bennettPhi_def]
  have hphi : Real.exp (t * L) - 1 - t * L ≤ (t * L) ^ 2 / (2 * (1 - t * L / 3)) := by
    linarith
  calc (Real.exp (t * L) - 1 - t * L) / L ^ 2
      ≤ ((t * L) ^ 2 / (2 * (1 - t * L / 3))) / L ^ 2 :=
        div_le_div_of_nonneg_right hphi (sq_nonneg L)
    _ = (t ^ 2 / 2) / (1 - t * L / 3) := by
        field_simp [hL.ne', hden.ne']

private lemma scalar_exp_le_bennett_upper {L t x : ℝ} (hL : 0 < L) (ht0 : 0 ≤ t)
    (htL : t < 3 / L) (hxL : x ≤ L) :
    Real.exp (t * x) ≤ 1 + t * x + ((t ^ 2 / 2) / (1 - t * L / 3)) * x ^ 2 := by
  have h1 := ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi hL ht0 hxL
  have h2 := bennettPhi_div_sq_le_bernstein hL ht0 htL
  nlinarith [sq_nonneg x]

private lemma matrix_exp_smul_le_bennett_upper {A : Matrix d d ℝ} (hA : A.IsSymm)
    {L t : ℝ} (hL : 0 < L) (ht0 : 0 ≤ t) (htL : t < 3 / L) (hAL : A ≤ L • (1 : Matrix d d ℝ)) :
    exp (t • A) ≤
      1 + t • A + ((t ^ 2 / 2) / (1 - t * L / 3)) • A ^ 2 := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  set c : ℝ := (t ^ 2 / 2) / (1 - t * L / 3)
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hfin := A.finite_real_spectrum
  have htH : (t • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul t)
  rw [← CFC.real_exp_eq_normedSpace_exp htH.isSelfAdjoint,
    ← cfc_comp_smul t Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show (1 : Matrix d d ℝ) + t • A + c • A ^ 2 =
        cfc (fun x : ℝ ↦ 1 + t * x + c * x ^ 2) A by
      rw [cfc_add A (fun x : ℝ ↦ 1 + t * x) (fun x : ℝ ↦ c * x ^ 2)
        (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ t * x)
        (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) A, map_one, cfc_const_mul t _ A (hfin.continuousOn _),
        cfc_id' ℝ A hH.isSelfAdjoint, cfc_const_mul c _ A (hfin.continuousOn _),
        cfc_pow_id A 2 hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hne : Nonempty d := ⟨i⟩
  have hlam : A.lambdaMax ≤ L := (hA.lambdaMax_le_iff_le_smul_one L).mpr hAL
  exact scalar_exp_le_bennett_upper hL ht0 htL ((hH.le_lambdaMax_eigenvalues i).trans hlam)

section BennettMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Matrix Bennett MGF Lemma (`lma:bennett`, `concentration.tex:302-338`, one-sided Loewner
form)**: if `X` is a.e. symmetric with `∫ X = 0`, `‖X ω‖ ≤ B` a.e. (ensuring Bochner
integrability), and `X ω ≤ L • 1` a.e. (`L > 0`), then for `0 < t < 3 / L`,
`∫ exp (t • X) ≤ exp (((t ^ 2 / 2) / (1 - t * L / 3)) • ∫ X ^ 2)`. -/
theorem bennett_mgf_bound {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXmean : ∫ ω, X ω ∂μ = 0)
    {B L : ℝ} (hL : 0 < L) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    (hXle : ∀ᵐ ω ∂μ, X ω ≤ L • (1 : Matrix d d ℝ)) {t : ℝ} (ht0 : 0 < t) (htL : t < 3 / L) :
    ∫ ω, exp (t • X ω) ∂μ ≤
      exp (((t ^ 2 / 2) / (1 - t * L / 3)) • ∫ ω, (X ω) ^ 2 ∂μ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  set c : ℝ := (t ^ 2 / 2) / (1 - t * L / 3)
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable B hXb
  have hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := Integrable.of_bound
    (hXm.pow_const 2).aestronglyMeasurable (B ^ 2) (by
      filter_upwards [hXb] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hexp_int : Integrable (fun ω ↦ exp (t • X ω)) μ := Integrable.of_bound
    ((NormedSpace.exp_continuous).measurable.comp_aemeasurable
      (hXm.const_smul t)).aestronglyMeasurable
    (Real.exp (t * B)) (by
      filter_upwards [hXs, hXb] with ω hs hb
      refine norm_exp_le_of_symm_mc2 (hs.smul t) ?_
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left hb ht0.le)
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) μ := integrable_const _
  have h2 : Integrable (fun ω ↦ t • X ω) μ := hXint.smul t
  have h3 : Integrable (fun ω ↦ c • (X ω) ^ 2) μ := hXsq_int.smul c
  have h12 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + t • X ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + t • X ω + c • (X ω) ^ 2) μ := h12.add h3
  have hint_le : ∫ ω, exp (t • X ω) ∂μ ≤ 1 + c • ∫ ω, (X ω) ^ 2 ∂μ :=
    (integral_mono_loewner_ae_mc2 hexp_int h123 (by
      filter_upwards [hXs, hXle] with ω hs hle
      exact matrix_exp_smul_le_bennett_upper hs hL ht0.le htL hle)).trans_eq (by
      rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
        integral_smul, integral_smul, hXmean, smul_zero, add_zero])
  have hcV_herm : (c • ∫ ω, (X ω) ^ 2 ∂μ).IsHermitian := by
    refine Matrix.isHermitian_iff_isSymm.mpr ((isSymm_integral_mc2 hXsq_int ?_).smul c)
    filter_upwards [hXs] with ω hω
    rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hω.eq]
  exact hint_le.trans (Matrix.one_add_le_exp_of_isHermitian hcV_herm)

/-- **Matrix Bennett MGF Lemma (`lma:bennett`, two-sided norm specialization)**: if `X` is a.e.
symmetric with `∫ X = 0` and `‖X ω‖ ≤ L` a.e. (`L > 0`), then for `0 < t < 3 / L`,
`∫ exp (t • X) ≤ exp (((t ^ 2 / 2) / (1 - t * L / 3)) • ∫ X ^ 2)`. -/
theorem bennett_mgf_bound_of_norm_le {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXmean : ∫ ω, X ω ∂μ = 0)
    {L : ℝ} (hL : 0 < L) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ L) {t : ℝ} (ht0 : 0 < t) (htL : t < 3 / L) :
    ∫ ω, exp (t • X ω) ∂μ ≤
      exp (((t ^ 2 / 2) / (1 - t * L / 3)) • ∫ ω, (X ω) ^ 2 ∂μ) := by
  refine bennett_mgf_bound hXm hXs hXmean hL hXb ?_ ht0 htL
  filter_upwards [hXs, hXb] with ω hs hb
  by_cases hd : Nonempty d
  · exact (hs.lambdaMax_le_iff_le_smul_one L).mp (hs.lambdaMax_le_norm.trans hb)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [Subsingleton.elim (X ω) 0, Subsingleton.elim (L • (1 : Matrix d d ℝ)) 0]

end BennettMGF

section BennettTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Matrix Bennett one-sided upper-tail bound (`thm:bennett`, `concentration.tex:291-298`)**:
for independent centered symmetric random matrices `X : Fin n → Ω → Matrix d d ℝ` with
`‖X i ω‖ ≤ L` a.e. (`L > 0`) and `‖∑ i, ∫ (X i) ^ 2‖ ≤ n * σ_sq`, for every `t > 0`,
`μ.real {ω | t ≤ (∑ i, X i ω).lambdaMax} ≤
  card d * exp (-t ^ 2 / (2 * L * t / 3 + 2 * n * σ_sq))`. -/
theorem bennett_matrix_lambdaMax [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {L : ℝ} (hL : 0 < L) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {σ_sq : ℝ} (hσ : ‖∑ i, ∫ ω, (X i ω) ^ 2 ∂μ‖ ≤ (n : ℝ) * σ_sq)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ i, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * L * t / 3 + 2 * (n : ℝ) * σ_sq)) := by
  set V : Matrix d d ℝ := ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ
  have hb := Matrix.matrix_bernstein_lambdaMax hX_ind hX_meas (s := Finset.univ) hL.le
    (fun i _ ↦ hX_symm i) (fun i _ ↦ hX_mean i) (fun i _ ↦ hX_bdd i) (V := V) le_rfl ht.le
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hd1 : 0 < ‖V‖ + L * t / 3 := by positivity
  have hd2 : 0 < (n : ℝ) * σ_sq + L * t / 3 := by linarith
  have hdiv : (t ^ 2 / 2) / ((n : ℝ) * σ_sq + L * t / 3) ≤
      (t ^ 2 / 2) / (‖V‖ + L * t / 3) :=
    div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
  calc -(t ^ 2 / 2) / (‖V‖ + L * t / 3)
      = -((t ^ 2 / 2) / (‖V‖ + L * t / 3)) := neg_div _ _
    _ ≤ -((t ^ 2 / 2) / ((n : ℝ) * σ_sq + L * t / 3)) := neg_le_neg hdiv
    _ = -t ^ 2 / (2 * L * t / 3 + 2 * (n : ℝ) * σ_sq) := by
        field_simp [hd2.ne']; ring

/-- **Matrix Bennett two-sided norm bound (`thm:bennett`, repaired with prefactor `2 * d`)**:
for independent centered symmetric random matrices `X : Fin n → Ω → Matrix d d ℝ` with
`‖X i ω‖ ≤ L` a.e. (`L > 0`) and `‖∑ i, ∫ (X i) ^ 2‖ ≤ n * σ_sq`, for every `t > 0`,
`μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤
  2 * card d * exp (-t ^ 2 / (2 * L * t / 3 + 2 * n * σ_sq))`. -/
theorem bennett_matrix_norm [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {L : ℝ} (hL : 0 < L) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {σ_sq : ℝ} (hσ : ‖∑ i, ∫ ω, (X i ω) ^ 2 ∂μ‖ ≤ (n : ℝ) * σ_sq)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤
      2 * (Fintype.card d : ℝ) *
        Real.exp (-t ^ 2 / (2 * L * t / 3 + 2 * (n : ℝ) * σ_sq)) := by
  set V : Matrix d d ℝ := ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ
  have hb := Matrix.matrix_bernstein_norm hX_ind hX_meas (s := Finset.univ) hL.le
    (fun i _ ↦ hX_symm i) (fun i _ ↦ hX_mean i) (fun i _ ↦ hX_bdd i) (V := V) le_rfl ht.le
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hd1 : 0 < ‖V‖ + L * t / 3 := by positivity
  have hd2 : 0 < (n : ℝ) * σ_sq + L * t / 3 := by linarith
  have hdiv : (t ^ 2 / 2) / ((n : ℝ) * σ_sq + L * t / 3) ≤
      (t ^ 2 / 2) / (‖V‖ + L * t / 3) :=
    div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
  calc -(t ^ 2 / 2) / (‖V‖ + L * t / 3)
      = -((t ^ 2 / 2) / (‖V‖ + L * t / 3)) := neg_div _ _
    _ ≤ -((t ^ 2 / 2) / ((n : ℝ) * σ_sq + L * t / 3)) := neg_le_neg hdiv
    _ = -t ^ 2 / (2 * L * t / 3 + 2 * (n : ℝ) * σ_sq) := by
        field_simp [hd2.ne']; ring

end BennettTail

/-- **Erratum counterexample for `thm:bennett` (`concentration.tex:295`)**: for `d = 1`, `n = 1`,
and Rademacher `X₁ ∈ {-1, 1}` with `L = 1`, `σ² = 1`, `t = 1`,
`d * exp (-t² / (2 L t / 3 + 2 n σ²)) = exp (-3 / 8) < 1 = P(‖S₁‖ ≥ 1)`. -/
theorem not_bennett_matrix_norm_prefactor_one :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let X : Fin 1 → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ b ↦ if b then 1 else -1
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i ω, (X i ω).IsSymm) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧ (∀ i ω, ‖X i ω‖ ≤ (1 : ℝ)) ∧
      ‖∑ i : Fin 1, ∫ ω, (X i ω) ^ 2 ∂μ‖ = 1 ∧
      (Fintype.card (Fin 1) : ℝ) *
          Real.exp (-(1 : ℝ) ^ 2 / (2 * 1 * 1 / 3 + 2 * (1 : ℝ) * 1)) <
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := by
  intro μ X
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hind : iIndepFun X μ := iIndepFun_fin1_mc2 X
  have hsymm : ∀ i ω, (X i ω).IsSymm := fun _ b ↦ by
    dsimp only [X]; split_ifs
    · exact Matrix.isSymm_one
    · exact Matrix.isSymm_one.neg
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun _ ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp [μ, Measure.real, X, smul_neg]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := l2_opNorm_one_eq_one
  have hbdd : ∀ i ω, ‖X i ω‖ ≤ (1 : ℝ) := fun _ b ↦ by
    dsimp only [X]; split_ifs <;> simp [hnorm1]
  have hsq : ‖∑ i : Fin 1, ∫ ω, (X i ω) ^ 2 ∂μ‖ = 1 := by
    have hint_sq : ∫ ω, (X 0 ω) ^ 2 ∂μ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hsq_eq : ∀ b : Bool, (X 0 b) ^ 2 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun b ↦ by
        dsimp only [X]; split_ifs <;> simp
      simp_rw [hsq_eq]
      rw [integral_const, probReal_univ, one_smul]
    simp [hint_sq, hnorm1]
  have hLHS : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    have huniv : {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = Set.univ := by
      ext b
      simp only [mem_ofPred_eq, Set.mem_univ, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      dsimp only [X]; split_ifs <;> simp [hnorm1]
    rw [huniv, probReal_univ]
  have hRHS_lt : (Fintype.card (Fin 1) : ℝ) *
      Real.exp (-(1 : ℝ) ^ 2 / (2 * 1 * 1 / 3 + 2 * (1 : ℝ) * 1)) < 1 := by
    simp only [Fintype.card_fin, Nat.cast_one, one_mul]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hlt : (Fintype.card (Fin 1) : ℝ) *
      Real.exp (-(1 : ℝ) ^ 2 / (2 * 1 * 1 / 3 + 2 * (1 : ℝ) * 1)) <
      μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := by
    calc (Fintype.card (Fin 1) : ℝ) *
          Real.exp (-(1 : ℝ) ^ 2 / (2 * 1 * 1 / 3 + 2 * (1 : ℝ) * 1))
        < 1 := hRHS_lt
      _ = μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := hLHS.symm
  exact ⟨hprob, hind, hsymm, hmean, hbdd, hsq, hlt⟩

end MatrixBennettPaper

/-! ### 5. Matrix Bernstein Lemma and Tail Bounds (`lma:bernstein`, `thm:bernstein`) -/

section MatrixBernsteinPaper

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma real_exp_le_quad_add_posPart_tsum {x t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * x) ≤ 1 + t * x + (t ^ 2 / 2) * x ^ 2 +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * (max x 0) ^ (k + 3) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    have hshift := (hasSum_nat_add_iff' 3).mpr
      (show HasSum (fun k : ℕ ↦ (t * x) ^ k / (k.factorial : ℝ)) (Real.exp (t * x)) by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t * x))
    rw [show ∑ i ∈ Finset.range 3, (t * x) ^ i / (i.factorial : ℝ) =
        1 + t * x + (t ^ 2 / 2) * x ^ 2 by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      push_cast; ring] at hshift
    have hterm_eq : (fun k : ℕ ↦ (t * x) ^ (k + 3) / ((k + 3).factorial : ℝ)) =
        fun k : ℕ ↦ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * x ^ (k + 3) := by
      ext k; rw [mul_pow, div_mul_eq_mul_div]
    rw [hterm_eq] at hshift
    linarith [hshift.tsum_eq]
  · push Not at hx
    rw [max_eq_right hx.le]
    simp only [ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, tsum_zero, add_zero]
    set u : ℝ := t * x
    have hu : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hx.le
    have hphi := ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral u
    rw [ProbabilityTheory.bennettPhi_def] at hphi
    have hint_le : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) ≤ 1 / 2 := by
      calc ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u)
          ≤ ∫ s in (0 : ℝ)..1, (1 - s) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((continuous_const.sub continuous_id).mul
                (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable
                0 1)
              ((continuous_const.sub continuous_id).intervalIntegrable 0 1) fun s hs ↦ ?_
            have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
            have hexp1 : Real.exp (s * u) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hu)
            nlinarith
        _ = 1 / 2 := by
            rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ s)
              (continuous_const.intervalIntegrable 0 1)
              (continuous_id.intervalIntegrable 0 1),
              intervalIntegral.integral_const, integral_id]
            norm_num
    have hsq_le : u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) ≤ u ^ 2 / 2 := by
      nlinarith [sq_nonneg u]
    have hu2 : u ^ 2 / 2 = (t ^ 2 / 2) * x ^ 2 := by simp only [u]; ring
    linarith

private lemma posPart_pow_eq_cfc {A : Matrix d d ℝ} (hA : A.IsSymm) (q : ℕ) :
    (posPart A) ^ q = cfc (fun x : ℝ ↦ (max x 0) ^ q) A := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [posPart_def, ← cfc_pow (fun x : ℝ ↦ max x 0) q A (A.finite_real_spectrum.continuousOn _)
    hH.isSelfAdjoint]

private lemma cfc_tsum_of_hermitian (A : Matrix d d ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ x ∈ spectrum ℝ A, Summable fun k ↦ f k x) :
    (∑' k : ℕ, cfc (f k) A) = cfc (fun x ↦ ∑' k : ℕ, f k x) A := by
  classical
  let g : ℕ → ℝ → ℝ := fun k x ↦ if x ∈ spectrum ℝ A then f k x else 0
  have hg_sum : ∀ x : ℝ, Summable fun k ↦ g k x := fun x ↦ by
    by_cases hx : x ∈ spectrum ℝ A
    · simp only [g, hx, ↓reduceIte]; exact hf x hx
    · simp only [g, hx, ↓reduceIte]; exact summable_zero
  have hcfc_eq (k : ℕ) : cfc (f k) A = cfc (g k) A :=
    cfc_congr fun x hx ↦ by simp [g, hx]
  have hcfc_lim : cfc (fun x ↦ ∑' k : ℕ, f k x) A = cfc (fun x ↦ ∑' k : ℕ, g k x) A :=
    cfc_congr fun x hx ↦ tsum_congr fun k ↦ by simp [g, hx]
  have hhas : HasSum (fun k : ℕ ↦ cfc (f k) A) (cfc (fun x ↦ ∑' k : ℕ, f k x) A) := by
    rw [HasSum, hcfc_lim]
    have hlim := TauCeti.tendsto_matrix_cfc_fun (fun x ↦ (hg_sum x).hasSum) A
    refine hlim.congr fun s ↦ ?_
    have hsum_fn : (fun x ↦ ∑ b ∈ s, g b x) = ∑ b ∈ s, g b := by
      ext x; simp
    rw [hsum_fn, cfc_sum g A s (fun k _ ↦ A.finite_real_spectrum.continuousOn _)]
    exact Finset.sum_congr rfl fun k _ ↦ (hcfc_eq k).symm
  exact hhas.tsum_eq

private lemma matrix_exp_smul_le_posPart_tsum {A : Matrix d d ℝ} (hA : A.IsSymm)
    {t : ℝ} (ht : 0 ≤ t) :
    exp (t • A) ≤ 1 + t • A + (t ^ 2 / 2) • A ^ 2 +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • (posPart A) ^ (k + 3) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hfin := A.finite_real_spectrum
  have htH : (t • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul t)
  have hsumm : ∀ x ∈ spectrum ℝ A,
      Summable fun k : ℕ ↦ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * (max x 0) ^ (k + 3) := by
    intro x _
    have hfull : Summable fun k : ℕ ↦ (t * max x 0) ^ k / (k.factorial : ℝ) :=
      (NormedSpace.expSeries_div_hasSum_exp (t * max x 0)).summable
    have hsh := (summable_nat_add_iff 3).mpr hfull
    refine hsh.congr fun k ↦ ?_
    rw [mul_pow, div_mul_eq_mul_div]
  have hrhs : (1 : Matrix d d ℝ) + t • A + (t ^ 2 / 2) • A ^ 2 +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • (posPart A) ^ (k + 3) =
      cfc (fun x : ℝ ↦ 1 + t * x + (t ^ 2 / 2) * x ^ 2 +
        ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * (max x 0) ^ (k + 3)) A := by
    have hts : (∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • (posPart A) ^ (k + 3)) =
        cfc (fun x : ℝ ↦
          ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * (max x 0) ^ (k + 3)) A := by
      have heq : (fun k : ℕ ↦ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • (posPart A) ^ (k + 3)) =
          fun k : ℕ ↦ cfc (fun x : ℝ ↦
            (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * (max x 0) ^ (k + 3)) A := by
        ext k
        rw [posPart_pow_eq_cfc hA, ← cfc_const_mul _ _ A (hfin.continuousOn _)]
      rw [heq, cfc_tsum_of_hermitian A _ hsumm]
    rw [hts, cfc_add A (fun x : ℝ ↦ 1 + t * x + (t ^ 2 / 2) * x ^ 2) _
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_add A (fun x : ℝ ↦ 1 + t * x) (fun x : ℝ ↦ (t ^ 2 / 2) * x ^ 2)
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ t * x)
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (1 : ℝ) A, map_one, cfc_const_mul t _ A (hfin.continuousOn _),
      cfc_id' ℝ A hH.isSelfAdjoint, cfc_const_mul (t ^ 2 / 2) _ A (hfin.continuousOn _),
      cfc_pow_id A 2 hH.isSelfAdjoint]
  rw [← CFC.real_exp_eq_normedSpace_exp htH.isSelfAdjoint,
    ← cfc_comp_smul t Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint, hrhs]
  exact cfc_mono (fun x _ ↦ real_exp_le_quad_add_posPart_tsum ht)
    (hfin.continuousOn _) (hfin.continuousOn _)

section BernsteinMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma norm_posPart_le_of_symm {A : Matrix d d ℝ} (hA : A.IsSymm) :
    ‖posPart A‖ ≤ ‖A‖ := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [posPart_def]
  refine norm_cfc_le (norm_nonneg A) fun x hx ↦ ?_
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hle : |hH.eigenvalues i| ≤ ‖A‖ := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    exact norm_le_pi_norm hH.eigenvalues i
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans hle) (norm_nonneg A)

private lemma integrable_posPart_pow {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {B : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B) (q : ℕ) :
    Integrable (fun ω ↦ (posPart (X ω)) ^ q) μ := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hpos_meas : AEMeasurable (fun ω ↦ posPart (X ω)) μ :=
      measurable_posPart.comp_aemeasurable hXm
    have hpos_bdd : ∀ᵐ ω ∂μ, ‖posPart (X ω)‖ ≤ B := by
      filter_upwards [hXs, hXb] with ω hs hb
      exact (norm_posPart_le_of_symm hs).trans hb
    exact Integrable.of_bound (hpos_meas.pow_const q).aestronglyMeasurable (B ^ q) (by
      filter_upwards [hpos_bdd] with ω hb
      exact (norm_pow_le' _ (Nat.pos_of_ne_zero hq0)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hb q))

private lemma integral_exp_smul_le_posPart_tsum [IsProbabilityMeasure μ]
    {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXmean : ∫ ω, X ω ∂μ = 0)
    {B : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, exp (t • X ω) ∂μ ≤ 1 + (t ^ 2 / 2) • ∫ ω, (X ω) ^ 2 ∂μ +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
        ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ := by
  let f : ℕ → Ω → Matrix d d ℝ := fun k ω ↦
    (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • (posPart (X ω)) ^ (k + 3)
  let bound : ℕ → ℝ := fun k ↦
    (t ^ (k + 3) / ((k + 3).factorial : ℝ)) * B ^ (k + 3)
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) μ := fun k ↦
    (integrable_posPart_pow hXm hXs hXb (k + 3)).aestronglyMeasurable.const_smul
      (t ^ (k + 3) / ((k + 3).factorial : ℝ))
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hB0 : 0 ≤ B := by
    obtain ⟨ω, hω⟩ := hXb.exists
    exact (norm_nonneg _).trans hω
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable B hXb
  have hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := Integrable.of_bound
    (hXm.pow_const 2).aestronglyMeasurable (B ^ 2) (by
      filter_upwards [hXb] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hf_bdd : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖f k ω‖ ≤ bound k := fun k ↦ by
    filter_upwards [hXs, hXb] with ω hs hb
    have hpb : ‖posPart (X ω)‖ ≤ B := (norm_posPart_le_of_symm hs).trans hb
    dsimp only [f, bound]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hpb _)
  have hbound_sum : Summable bound := by
    have hfull : Summable fun k : ℕ ↦ (t * B) ^ k / (k.factorial : ℝ) :=
      (NormedSpace.expSeries_div_hasSum_exp (t * B)).summable
    refine ((summable_nat_add_iff 3).mpr hfull).congr fun k ↦ ?_
    dsimp only [bound]
    rw [mul_pow, div_mul_eq_mul_div]
  have htsum_ae : ∀ᵐ ω ∂μ, ∀ k : ℕ, ‖f k ω‖ ≤ bound k := ae_all_iff.mpr hf_bdd
  have htsum_int : Integrable (fun ω ↦ ∑' k : ℕ, f k ω) μ :=
    Integrable.of_bound (AEStronglyMeasurable.tsum hf_meas) (∑' k : ℕ, bound k) (by
      filter_upwards [htsum_ae] with ω hω
      have hsum_norm : Summable fun k : ℕ ↦ ‖f k ω‖ :=
        hbound_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hω
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum hω hbound_sum))
  have htsum_comm : (∫ ω, ∑' k : ℕ, f k ω ∂μ) = ∑' k : ℕ, ∫ ω, f k ω ∂μ :=
    (hasSum_integral_of_dominated_convergence (fun k _ ↦ bound k) hf_meas hf_bdd
      (Filter.Eventually.of_forall fun _ ↦ hbound_sum) (integrable_const _) (by
        filter_upwards [htsum_ae] with ω hω
        exact (Summable.of_norm_bounded hbound_sum hω).hasSum)).tsum_eq.symm
  have hexp_int : Integrable (fun ω ↦ exp (t • X ω)) μ := Integrable.of_bound
    ((NormedSpace.exp_continuous).measurable.comp_aemeasurable
      (hXm.const_smul t)).aestronglyMeasurable
    (Real.exp (t * B)) (by
      filter_upwards [hXs, hXb] with ω hs hb
      refine norm_exp_le_of_symm_mc2 (hs.smul t) ?_
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hb ht)
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) μ := integrable_const _
  have h2 : Integrable (fun ω ↦ t • X ω) μ := hXint.smul t
  have h3 : Integrable (fun ω ↦ (t ^ 2 / 2) • (X ω) ^ 2) μ := hXsq_int.smul (t ^ 2 / 2)
  have h12 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + t • X ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + t • X ω + (t ^ 2 / 2) • (X ω) ^ 2) μ :=
    h12.add h3
  have hrhs_int : Integrable
      (fun ω ↦ (1 : Matrix d d ℝ) + t • X ω + (t ^ 2 / 2) • (X ω) ^ 2 + ∑' k : ℕ, f k ω) μ :=
    h123.add htsum_int
  refine (integral_mono_loewner_ae_mc2 hexp_int hrhs_int (by
    filter_upwards [hXs] with ω hs
    exact matrix_exp_smul_le_posPart_tsum hs ht)).trans_eq ?_
  rw [integral_add h123 htsum_int, integral_add h12 h3, integral_add h1 h2, integral_const,
    probReal_univ, one_smul, integral_smul, integral_smul, hXmean, smul_zero, add_zero,
    htsum_comm]
  congr 1
  refine tsum_congr fun k ↦ ?_
  dsimp only [f]
  rw [integral_smul]

private lemma tsum_posPart_le_of_le {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {B c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (hct : t < 1 / c)
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B) {W : Matrix d d ℝ} (hWs : W.IsSymm)
    (hM_le : ∀ k : ℕ, ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
      (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1)) • W) :
    (∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
      ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ) ≤
      ((t ^ 2 / 2) * (c * t / (1 - c * t))) • W := by
  have hct1 : c * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hct
  have hgeom_sum : Summable fun k : ℕ ↦ (t ^ 2 / 2) * (c * t) ^ (k + 1) := by
    have hg := summable_geometric_of_lt_one (mul_nonneg hc.le ht0.le) hct1
    have hsh : Summable fun k : ℕ ↦ (c * t) ^ (k + 1) := by
      simpa only [pow_succ'] using hg.mul_left (c * t)
    exact hsh.mul_left (t ^ 2 / 2)
  have hmom_le (k : ℕ) :
      (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
        ((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W := by
    have hcoeff_nn : 0 ≤ t ^ (k + 3) / ((k + 3).factorial : ℝ) :=
      div_nonneg (pow_nonneg ht0.le _) (Nat.cast_nonneg _)
    have hfac_ne : ((k + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hscal : (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
        (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1)) =
        (t ^ 2 / 2) * (c * t) ^ (k + 1) := by
      rw [mul_pow, pow_add t k 3, pow_add t k 1, pow_one]; field_simp [hfac_ne]
    calc (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ
        ≤ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
            ((((k + 3).factorial / 2 : ℝ) * c ^ (k + 1)) • W) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (hM_le k)).smul hcoeff_nn
      _ = ((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W := by rw [← mul_smul, hscal]
  have hsumm_lhs : Summable fun k : ℕ ↦
      (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦
      (t ^ 2 / 2) * (c * t) ^ (k + 1) * ‖W‖) (hgeom_sum.mul_right ‖W‖) fun k ↦ ?_
    have hMpsd : (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ).PosSemidef :=
      posSemidef_integral_mc2 (integrable_posPart_pow hXm hXs hXb (k + 3))
        (Filter.Eventually.of_forall fun ω ↦ (posPart_posSemidef (X ω)).pow (k + 3))
    have hMnorm : ‖∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ‖ ≤
        ((k + 3).factorial / 2 : ℝ) * c ^ (k + 1) * ‖W‖ := by
      by_cases hd : Nonempty d
      · rw [← hMpsd.lambdaMax_eq_norm]
        have hle' : ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
            (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1) * ‖W‖) • (1 : Matrix d d ℝ) := by
          refine (hM_le k).trans ?_
          rw [mul_smul, mul_smul, mul_smul, Matrix.le_iff, ← smul_sub, ← smul_sub]
          have hW1 : W ≤ ‖W‖ • (1 : Matrix d d ℝ) :=
            (hWs.lambdaMax_le_iff_le_smul_one ‖W‖).mp hWs.lambdaMax_le_norm
          exact ((Matrix.le_iff.mp hW1).smul (pow_nonneg hc.le _)).smul (by positivity)
        exact (hMpsd.isHermitian.isSymm.lambdaMax_le_iff_le_smul_one _).mpr hle'
      · have : IsEmpty d := not_nonempty_iff.mp hd
        rw [Subsingleton.elim (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ) 0, norm_zero]
        positivity
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg ht0.le _) (Nat.cast_nonneg _))]
    have hfac_ne : ((k + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
          ‖∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ‖
        ≤ (t ^ (k + 3) / ((k + 3).factorial : ℝ)) *
            (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1) * ‖W‖) :=
          mul_le_mul_of_nonneg_left hMnorm (div_nonneg (pow_nonneg ht0.le _) (Nat.cast_nonneg _))
      _ = (t ^ 2 / 2) * (c * t) ^ (k + 1) * ‖W‖ := by
          rw [mul_pow, pow_add t k 3, pow_add t k 1, pow_one]; field_simp [hfac_ne]
  have hsumm_rhs : Summable fun k : ℕ ↦ ((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W :=
    hgeom_sum.smul_const W
  have h1 : (∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
      ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ) ≤
      ∑' k : ℕ, ((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W := by
    rw [Matrix.le_iff, ← hsumm_rhs.tsum_sub hsumm_lhs]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
    · have hsym_term : ∀ k : ℕ, (((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W -
          (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
            ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ).IsSymm := fun k ↦ by
        have hMs : (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ).IsSymm :=
          isSymm_integral_mc2 (integrable_posPart_pow hXm hXs hXb (k + 3))
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Matrix.IsSymm, Matrix.transpose_pow, (posPart_isSymm (X ω)).eq])
        exact (hWs.smul _).sub (hMs.smul _)
      let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose
          map_add' := Matrix.transpose_add
          map_smul' := fun (r : ℝ) (A : Matrix d d ℝ) ↦ Matrix.transpose_smul r A }
      change T (∑' k : ℕ, (((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W -
        (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ)) = _
      rw [T.map_tsum (hsumm_rhs.sub hsumm_lhs)]
      exact tsum_congr fun k ↦ hsym_term k
    · let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
          map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
      change 0 ≤ L (∑' k : ℕ, (((t ^ 2 / 2) * (c * t) ^ (k + 1)) • W -
        (t ^ (k + 3) / ((k + 3).factorial : ℝ)) • ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ))
      rw [L.map_tsum (hsumm_rhs.sub hsumm_lhs)]
      exact tsum_nonneg fun k ↦ (Matrix.le_iff.mp (hmom_le k)).re_dotProduct_nonneg v
  refine h1.trans_eq ?_
  rw [hgeom_sum.tsum_smul_const W]
  congr 1
  rw [tsum_mul_left]
  have hgeom_val : (∑' k : ℕ, (c * t) ^ (k + 1)) = c * t / (1 - c * t) := by
    have hg := tsum_geometric_of_lt_one (mul_nonneg hc.le ht0.le) hct1
    have hsh : (∑' k : ℕ, (c * t) ^ (k + 1)) = (c * t) * ∑' k : ℕ, (c * t) ^ k := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [hsh, hg, div_eq_mul_inv]
  rw [hgeom_val]

variable [IsProbabilityMeasure μ]

/-- **Matrix Bernstein MGF Lemma (`lma:bernstein`, `concentration.tex:383-393`, scalar-variance
form)**: under `∫ X = 0`, `‖∫ X ^ 2‖ ≤ σ_sq`, and
`‖∫ (posPart X) ^ q‖ ≤ (q! / 2) * σ_sq * c ^ (q - 2)` for `q ≥ 3`, for every `0 < t < 1 / c`,
`∫ exp (t • X) ≤ exp (((t ^ 2 / 2) / (1 - c * t) * σ_sq) • 1)`. -/
theorem bernstein_mgf_bound {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXmean : ∫ ω, X ω ∂μ = 0)
    {B σ_sq c : ℝ} (hσ : 0 < σ_sq) (hc : 0 < c) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    (hXvar : ‖∫ ω, (X ω) ^ 2 ∂μ‖ ≤ σ_sq)
    (hXmom : ∀ q ≥ 3, ‖∫ ω, (posPart (X ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * σ_sq * c ^ (q - 2))
    {t : ℝ} (ht0 : 0 < t) (hct : t < 1 / c) :
    ∫ ω, exp (t • X ω) ∂μ ≤
      exp (((t ^ 2 / 2) / (1 - c * t) * σ_sq) • (1 : Matrix d d ℝ)) := by
  have hct1 : c * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hct
  have h1ct : 0 < 1 - c * t := sub_pos.mpr hct1
  have h1tc : 1 - t * c ≠ 0 := by linarith
  have hbase := integral_exp_smul_le_posPart_tsum hXm hXs hXmean hXb ht0.le
  have hM_le (k : ℕ) : ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
      (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1)) • (σ_sq • (1 : Matrix d d ℝ)) := by
    have hMpsd : (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ).PosSemidef :=
      posSemidef_integral_mc2 (integrable_posPart_pow hXm hXs hXb (k + 3))
        (Filter.Eventually.of_forall fun ω ↦ (posPart_posSemidef (X ω)).pow (k + 3))
    have hMs : (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hMpsd.isHermitian
    have hnorm := hXmom (k + 3) (by omega)
    have hsub3 : k + 3 - 2 = k + 1 := by omega
    rw [hsub3] at hnorm
    rw [← mul_smul,
      show (((k + 3).factorial / 2 : ℝ) * c ^ (k + 1)) * σ_sq =
        ((k + 3).factorial / 2 : ℝ) * σ_sq * c ^ (k + 1) by ring]
    by_cases hd : Nonempty d
    · exact (hMs.lambdaMax_le_iff_le_smul_one _).mp (hMs.lambdaMax_le_norm.trans hnorm)
    · have : IsEmpty d := not_nonempty_iff.mp hd
      rw [Subsingleton.elim (∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ) 0,
        Subsingleton.elim (_ • (1 : Matrix d d ℝ)) 0]
  have htsum_le := tsum_posPart_le_of_le hXm hXs hc ht0 hct hXb (Matrix.isSymm_one.smul σ_sq) hM_le
  have hvar_le : (t ^ 2 / 2) • ∫ ω, (X ω) ^ 2 ∂μ ≤ ((t ^ 2 / 2) * σ_sq) • (1 : Matrix d d ℝ) := by
    have hVpsd : (∫ ω, (X ω) ^ 2 ∂μ).PosSemidef := Matrix.posSemidef_integral_sq hXm hXs hXb
    have hVs : (∫ ω, (X ω) ^ 2 ∂μ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hVpsd.isHermitian
    have hV1 : ∫ ω, (X ω) ^ 2 ∂μ ≤ σ_sq • (1 : Matrix d d ℝ) := by
      by_cases hd : Nonempty d
      · exact (hVs.lambdaMax_le_iff_le_smul_one σ_sq).mp (hVs.lambdaMax_le_norm.trans hXvar)
      · have : IsEmpty d := not_nonempty_iff.mp hd
        rw [Subsingleton.elim (∫ ω, (X ω) ^ 2 ∂μ) 0,
          Subsingleton.elim (σ_sq • (1 : Matrix d d ℝ)) 0]
    rw [mul_smul, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hV1).smul (by positivity)
  have hsum_all : (1 : Matrix d d ℝ) + (t ^ 2 / 2) • ∫ ω, (X ω) ^ 2 ∂μ +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
        ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
      1 + (((t ^ 2 / 2) / (1 - c * t)) * σ_sq) • (1 : Matrix d d ℝ) := by
    have hadd := add_le_add (add_le_add_right hvar_le 1) htsum_le
    refine hadd.trans_eq ?_
    have hscal : (t ^ 2 / 2) + (t ^ 2 / 2) * (c * t / (1 - c * t)) =
        (t ^ 2 / 2) / (1 - c * t) := by
      field_simp [h1ct.ne', h1tc]; ring
    rw [← mul_smul, add_assoc, ← add_smul, ← add_mul, hscal]
  have hσ_psd : (σ_sq • (1 : Matrix d d ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul hσ.le
  have h1_herm : ((((t ^ 2 / 2) / (1 - c * t)) * σ_sq) • (1 : Matrix d d ℝ)).IsHermitian := by
    rw [mul_smul]
    exact Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isHermitian_iff_isSymm.mp hσ_psd.isHermitian).smul _)
  exact (hbase.trans hsum_all).trans (Matrix.one_add_le_exp_of_isHermitian h1_herm)

/-- **Matrix Bernstein MGF Lemma (`lma:bernstein`, Loewner-variance form)**: if `∫ X = 0` and
`∫ (posPart X) ^ q ≤ ((q! / 2) * c ^ (q - 2)) • ∫ X ^ 2` for every `q ≥ 3`, then for
`0 < t < 1 / c`, `∫ exp (t • X) ≤ exp (((t ^ 2 / 2) / (1 - c * t)) • ∫ X ^ 2)`. -/
theorem bernstein_mgf_bound_loewner {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXmean : ∫ ω, X ω ∂μ = 0)
    {B c : ℝ} (hc : 0 < c) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    (hXmom : ∀ q ≥ 3, ∫ ω, (posPart (X ω)) ^ q ∂μ ≤
      ((q.factorial / 2 : ℝ) * c ^ (q - 2)) • ∫ ω, (X ω) ^ 2 ∂μ)
    {t : ℝ} (ht0 : 0 < t) (hct : t < 1 / c) :
    ∫ ω, exp (t • X ω) ∂μ ≤
      exp (((t ^ 2 / 2) / (1 - c * t)) • ∫ ω, (X ω) ^ 2 ∂μ) := by
  have hct1 : c * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hct
  have h1ct : 0 < 1 - c * t := sub_pos.mpr hct1
  have h1tc : 1 - t * c ≠ 0 := by linarith
  have hbase := integral_exp_smul_le_posPart_tsum hXm hXs hXmean hXb ht0.le
  set V : Matrix d d ℝ := ∫ ω, (X ω) ^ 2 ∂μ
  have hVpsd : V.PosSemidef := Matrix.posSemidef_integral_sq hXm hXs hXb
  have hVs : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hVpsd.isHermitian
  have htsum_le := tsum_posPart_le_of_le hXm hXs hc ht0 hct hXb hVs fun k ↦ by
    have hle := hXmom (k + 3) (by omega)
    have hsub3 : k + 3 - 2 = k + 1 := by omega
    rwa [hsub3] at hle
  have hsum_all : (1 : Matrix d d ℝ) + (t ^ 2 / 2) • V +
      ∑' k : ℕ, (t ^ (k + 3) / ((k + 3).factorial : ℝ)) •
        ∫ ω, (posPart (X ω)) ^ (k + 3) ∂μ ≤
      1 + ((t ^ 2 / 2) / (1 - c * t)) • V := by
    have hadd := add_le_add_right htsum_le ((1 : Matrix d d ℝ) + (t ^ 2 / 2) • V)
    refine hadd.trans_eq ?_
    have hscal : (t ^ 2 / 2) + (t ^ 2 / 2) * (c * t / (1 - c * t)) =
        (t ^ 2 / 2) / (1 - c * t) := by
      field_simp [h1ct.ne', h1tc]; ring
    rw [add_assoc, ← add_smul, hscal]
  have hV_herm : (((t ^ 2 / 2) / (1 - c * t)) • V).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hVs.smul _)
  exact (hbase.trans hsum_all).trans (Matrix.one_add_le_exp_of_isHermitian hV_herm)

end BernsteinMGF

private lemma ten_pow_le_factorial (q : ℕ) (hq : 3 ≤ q) :
    (10 : ℝ) ^ q ≤ (q.factorial : ℝ) * 10000 := by
  have hnat : 10 ^ q ≤ q.factorial * 10000 := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      by_cases hk10 : k < 10
      · interval_cases k <;> decide
      · push Not at hk10
        rw [pow_succ, Nat.factorial_succ]
        calc 10 ^ k * 10 ≤ (k.factorial * 10000) * 10 := Nat.mul_le_mul_right 10 ih
          _ ≤ (k.factorial * 10000) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = ((k + 1) * k.factorial) * 10000 := by ring
  exact_mod_cast hnat

/-- **Erratum counterexample for `lma:bernstein` (`concentration.tex:385-391`)**: on `Fin 2`
diagonal matrices (`p = 10⁻⁶`, `X 0 = diag(10, 0)` with prob `p`, `X 1 = diag(-10 p/(1-p), 1)`
with prob `(1-p)/2`, `X 2 = diag(-10 p/(1-p), -1)` with prob `(1-p)/2`), `𝔼[X] = 0`,
`‖𝔼[X²]‖ = 1 - p ≤ 1`, and `‖𝔼[(X)_+^q]‖ ≤ (q!/2) * 1 * 1^{q-2}` for all `q ≥ 3`, yet at
`t = 1/2 ∈ (0, 1)`, `(𝔼 exp(t X)) 0 0 > 1 + 142 * 10⁻⁶ > exp((1/4) * (𝔼[X²]) 0 0)`. -/
theorem not_bernstein_mgf_bound_matrix_var :
    let p : ℝ := 1 / 1000000
    let μ : Measure (Fin 3) :=
      ENNReal.ofReal p • Measure.dirac 0 +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac 1 +
      ENNReal.ofReal ((1 - p) / 2) • Measure.dirac 2
    let X : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦
      match ω with
      | 0 => Matrix.diagonal ![10, 0]
      | 1 => Matrix.diagonal ![-10 * p / (1 - p), 1]
      | 2 => Matrix.diagonal ![-10 * p / (1 - p), -1]
    IsProbabilityMeasure μ ∧ (∀ ω, (X ω).IsSymm) ∧ (∫ ω, X ω ∂μ = 0) ∧
      ‖∫ ω, (X ω) ^ 2 ∂μ‖ ≤ 1 ∧
      (∀ q ≥ 3, ‖∫ ω, (posPart (X ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * 1 * (1 : ℝ) ^ (q - 2)) ∧
      ¬ (∫ ω, exp ((1 / 2 : ℝ) • X ω) ∂μ ≤
          exp ((((1 / 2 : ℝ) ^ 2 / (2 * (1 - 1 * (1 / 2 : ℝ)))) • ∫ ω, (X ω) ^ 2 ∂μ))) := by
  intro p μ X
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num [p]) (by norm_num [p]),
      ← ENNReal.ofReal_add (by norm_num [p]) (by norm_num [p])]
    norm_num [p]
  have hint_eq (f : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
      ∫ ω, f ω ∂μ = p • f 0 + ((1 - p) / 2) • f 1 + ((1 - p) / 2) • f 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_three, μ, Measure.real, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply]
    norm_num [p]
  have hsymm : ∀ ω, (X ω).IsSymm := fun ω ↦ by
    fin_cases ω <;> exact Matrix.isSymm_diagonal _
  have hmean : ∫ ω, X ω ∂μ = 0 := by
    rw [hint_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, p]; norm_num
  have hvar_eq : ∫ ω, (X ω) ^ 2 ∂μ =
      Matrix.diagonal ![100 * p / (1 - p), 1 - p] := by
    rw [hint_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, sq, p]; norm_num
  have hvar_norm : ‖∫ ω, (X ω) ^ 2 ∂μ‖ ≤ 1 := by
    rw [hvar_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [p] <;> norm_num
  have hpos_diag (v : Fin 2 → ℝ) :
      posPart (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ max (v i) 0) := by
    rw [posPart_def, cfc_diagonal_real]
  have hmom : ∀ q ≥ 3, ‖∫ ω, (posPart (X ω)) ^ q ∂μ‖ ≤
      (q.factorial / 2 : ℝ) * 1 * (1 : ℝ) ^ (q - 2) := by
    intro q hq
    have hq0 : q ≠ 0 := by omega
    have hpos0 : (posPart (X 0)) ^ q = Matrix.diagonal ![(10 : ℝ) ^ q, 0] := by
      dsimp only [X]; rw [hpos_diag, Matrix.diagonal_pow]
      congr 1; ext i; fin_cases i <;> simp [zero_pow hq0]
    have hpos1 : (posPart (X 1)) ^ q = Matrix.diagonal ![0, 1] := by
      dsimp only [X]; rw [hpos_diag, Matrix.diagonal_pow]
      congr 1; ext i; fin_cases i
      · simp [p, hq0]; norm_num
      · simp
    have hpos2 : (posPart (X 2)) ^ q = 0 := by
      dsimp only [X]; rw [hpos_diag, Matrix.diagonal_pow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p, hq0]; norm_num
    have hmom_eq : ∫ ω, (posPart (X ω)) ^ q ∂μ =
        Matrix.diagonal ![p * (10 : ℝ) ^ q, (1 - p) / 2] := by
      rw [hint_eq, hpos0, hpos1, hpos2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmom_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    have hfac : (3 : ℝ) ≤ (q.factorial : ℝ) / 2 := by
      have h6 : 6 ≤ q.factorial := by
        calc 6 = (3 : ℕ).factorial := rfl
          _ ≤ q.factorial := Nat.factorial_le hq
      have h6r : (6 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast h6
      linarith
    intro i
    fin_cases i
    · simp only [Real.norm_eq_abs, one_pow, mul_one]
      have hnn : 0 ≤ (![p * (10 : ℝ) ^ q, (1 - p) / 2] : Fin 2 → ℝ) ⟨0, by omega⟩ := by
        simp [p]
      rw [abs_of_nonneg hnn]
      have h10 := ten_pow_le_factorial q hq
      have hp : p = 1 / 1000000 := rfl
      simp only [hp] at h10 ⊢
      change (1 / 1000000 : ℝ) * (10 : ℝ) ^ q ≤ (q.factorial : ℝ) / 2
      linarith
    · simp only [Real.norm_eq_abs, one_pow, mul_one]
      rw [abs_of_nonneg (by norm_num [p])]
      norm_num [p] at hfac ⊢
      linarith
  have hexp_diag (v : Fin 2 → ℝ) :
      exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Real.exp (v i)) := by
    let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
    have hH : (Matrix.diagonal v).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal v)
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint, cfc_diagonal_real]
  have hsmul_diag (c : ℝ) (v : Fin 2 → ℝ) :
      c • Matrix.diagonal v = Matrix.diagonal (fun i ↦ c * v i) := by
    ext i j; simp [Matrix.diagonal_apply]
  refine ⟨hprob, hsymm, hmean, hvar_norm, hmom, fun hle ↦ ?_⟩
  have h00 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  have h00' : (∫ ω, exp ((1 / 2 : ℝ) • X ω) ∂μ) 0 0 ≤
      (exp ((((1 / 2 : ℝ) ^ 2 / (2 * (1 - 1 * (1 / 2 : ℝ)))) • ∫ ω, (X ω) ^ 2 ∂μ))) 0 0 := by
    simp only [RCLike.re_to_real, dotProduct, Matrix.mulVec, Pi.single_apply, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, star_trivial, one_mul, zero_mul, add_zero, Matrix.sub_apply] at h00
    linarith
  have hlhs00 : (∫ ω, exp ((1 / 2 : ℝ) • X ω) ∂μ) 0 0 =
      p * Real.exp 5 + (1 - p) * Real.exp (-5 * p / (1 - p)) := by
    rw [hint_eq]
    simp only [X, hsmul_diag, hexp_diag, Matrix.add_apply, Matrix.diagonal_apply_eq]
    norm_num [p]
    ring
  have hrhs00 : (exp ((((1 / 2 : ℝ) ^ 2 / (2 * (1 - 1 * (1 / 2 : ℝ)))) •
      ∫ ω, (X ω) ^ 2 ∂μ))) 0 0 = Real.exp (25 * p / (1 - p)) := by
    rw [hvar_eq, hsmul_diag, hexp_diag, Matrix.diagonal_apply_eq]
    congr 1
    norm_num [p]
  rw [hlhs00, hrhs00] at h00'
  have hexp5 : (148 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h27 : (2.718 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 7
      simp [Finset.sum_range_succ, Nat.factorial] at this
      norm_num at this
      linarith
    rw [h5]
    exact (by norm_num : (148 : ℝ) ≤ (2.718 : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) h27 5)
  have hexp_neg : 1 + (-5 * p / (1 - p)) ≤ Real.exp (-5 * p / (1 - p)) := by
    linarith [Real.add_one_le_exp (-5 * p / (1 - p))]
  have hexp_pos : Real.exp (25 * p / (1 - p)) ≤ 1 + 2 * (25 * p / (1 - p)) := by
    have h1 := (abs_sub_le_iff.mp
      (Real.exp_bound (x := 25 * p / (1 - p)) (by norm_num [p]) (by norm_num : 0 < 2))).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one] at h1
    norm_num [p] at h1 ⊢
    linarith
  norm_num [p] at hexp_neg hexp_pos h00'
  linarith

section BernsteinTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Matrix Bernstein one-sided upper-tail bound (`thm:bernstein`, `concentration.tex:368-379`)**:
for independent centered symmetric random matrices `X : Fin n → Ω → Matrix d d ℝ` with
`‖X i ω‖ ≤ B` a.e., `‖∫ (X i) ^ 2‖ ≤ σ_sq` (`σ_sq > 0`), and
`‖∫ (posPart (X i)) ^ q‖ ≤ (q! / 2) * σ_sq * c ^ (q - 2)` for `q ≥ 3` (`c > 0`), for every `t > 0`,
`μ.real {ω | √(2 * n * σ_sq * t) + 2 * c * t ≤ (∑ i, X i ω).lambdaMax} ≤ card d * exp (-t)`. -/
theorem bernstein_matrix_lambdaMax [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {B σ_sq c : ℝ} (hσ : 0 < σ_sq) (hc : 0 < c) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hX_var : ∀ i, ‖∫ ω, (X i ω) ^ 2 ∂μ‖ ≤ σ_sq)
    (hX_mom : ∀ i, ∀ q ≥ 3,
      ‖∫ ω, (posPart (X i ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * σ_sq * c ^ (q - 2))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | Real.sqrt (2 * (n : ℝ) * σ_sq * t) + 2 * c * t ≤
        (∑ i, X i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω | Real.sqrt (2 * (0 : ℕ) * σ_sq * t) + 2 * c * t ≤
        (∑ i : Fin 0, X i ω).lambdaMax} = ∅ := by
      ext ω
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add,
        Finset.univ_eq_empty, Finset.sum_empty, Matrix.lambdaMax_zero, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [hemp, measureReal_empty]
    positivity
  · set u : ℝ := Real.sqrt (2 * (n : ℝ) * σ_sq * t) + 2 * c * t
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hu : 0 < u := by positivity
    set denom : ℝ := (n : ℝ) * σ_sq + c * u
    have hdenom : 0 < denom := by positivity
    set η : ℝ := u / denom
    have hη0 : 0 < η := div_pos hu hdenom
    have hcη_lt : c * η < 1 := by
      rw [show c * η = c * u / denom by simp only [η]; ring, div_lt_iff₀ hdenom]
      simp only [denom]
      linarith [mul_pos hn_pos hσ]
    have hη_lt : η < 1 / c := by
      rw [lt_div_iff₀ hc, mul_comm]
      exact hcη_lt
    have hmaster := master_bound_lambdaMax_of_pos hX_ind hX_meas (s := Finset.univ)
      (fun i _ ↦ hX_symm i) (fun i _ ↦ hX_bdd i) u hη0
    have hlog_le (i : Fin n) :
        cfc Real.log (∫ ω, exp (η • X i ω) ∂μ) ≤
          (((η ^ 2 / 2) / (1 - c * η)) * σ_sq) • (1 : Matrix d d ℝ) := by
      have hmgf := bernstein_mgf_bound (hX_meas i) (hX_symm i) (hX_mean i) hσ hc (hX_bdd i)
        (hX_var i) (hX_mom i) hη0 hη_lt
      have hηm : AEMeasurable (fun ω ↦ η • X i ω) μ := (hX_meas i).const_smul η
      have hηs : ∀ᵐ ω ∂μ, (η • X i ω).IsSymm := by
        filter_upwards [hX_symm i] with ω hω; exact hω.smul η
      have hηb : ∀ᵐ ω ∂μ, ‖η • X i ω‖ ≤ η * B := by
        filter_upwards [hX_bdd i] with ω hω
        rw [norm_smul, Real.norm_of_nonneg hη0.le]
        exact mul_le_mul_of_nonneg_left hω hη0.le
      have hpd := Matrix.posDef_integral_exp_real hηm hηs hηb
      have h1h : ((((η ^ 2 / 2) / (1 - c * η)) * σ_sq) • (1 : Matrix d d ℝ)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _)
      exact (log_mono_of_posDef_le hpd hmgf).trans_eq h1h.cfc_log_exp
    have hsum_le : ∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ) ≤
        ((n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq)) • (1 : Matrix d d ℝ) := by
      calc ∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ)
          ≤ ∑ _i : Fin n, (((η ^ 2 / 2) / (1 - c * η)) * σ_sq) • (1 : Matrix d d ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hlog_le i
        _ = ((n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq)) • (1 : Matrix d d ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul (R := ℝ), smul_smul]
    have hsum_s : (∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ)).IsSymm :=
      isSymm_finsetSum_mc2 fun _ _ ↦
        Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (cfc_predicate _ _))
    have htr : (exp (∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace ≤
        (Fintype.card d : ℝ) * Real.exp ((n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq)) :=
      (trace_exp_le_of_le hsum_s hsum_le).trans_eq (trace_exp_smul_one_eq_mc2 _)
    have hexp_eq : -η * u + (n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq) =
        -(u ^ 2 / 2) / denom := by
      have h1sub : 1 - c * η = ((n : ℝ) * σ_sq) / denom := by
        simp only [η, denom]; field_simp [hdenom.ne']; ring
      rw [h1sub]
      simp only [η, denom]
      field_simp [hdenom.ne', hn_pos.ne', hσ.ne']
      ring
    have hu_bound : t ≤ (u ^ 2 / 2) / denom := by
      rw [le_div_iff₀ hdenom]
      set s : ℝ := Real.sqrt (2 * (n : ℝ) * σ_sq * t)
      have hs_sq : s ^ 2 = 2 * (n : ℝ) * σ_sq * t := Real.sq_sqrt (by positivity)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hu_eq : u = s + 2 * c * t := rfl
      have hdiff : (s + 2 * c * t) ^ 2 / 2 - t * ((n : ℝ) * σ_sq + c * (s + 2 * c * t)) =
          s * c * t := by
        calc (s + 2 * c * t) ^ 2 / 2 - t * ((n : ℝ) * σ_sq + c * (s + 2 * c * t))
            = (s ^ 2 - 2 * (n : ℝ) * σ_sq * t) / 2 + s * c * t := by ring
          _ = s * c * t := by rw [hs_sq]; field_simp; ring
      have hnn : 0 ≤ s * c * t := by positivity
      simp only [denom, hu_eq]
      linarith
    calc μ.real {ω | u ≤ (∑ i, X i ω).lambdaMax}
        ≤ Real.exp (-η * u) *
            (exp (∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := hmaster
      _ ≤ Real.exp (-η * u) *
            ((Fintype.card d : ℝ) *
              Real.exp ((n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq))) :=
          mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le
      _ = (Fintype.card d : ℝ) *
            (Real.exp (-η * u) *
              Real.exp ((n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq))) := by ring
      _ = (Fintype.card d : ℝ) *
            Real.exp (-η * u + (n : ℝ) * (((η ^ 2 / 2) / (1 - c * η)) * σ_sq)) := by
          rw [← Real.exp_add]
      _ = (Fintype.card d : ℝ) * Real.exp (-(u ^ 2 / 2) / denom) := by rw [hexp_eq]
      _ ≤ (Fintype.card d : ℝ) * Real.exp (-t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          rw [neg_div]
          exact neg_le_neg hu_bound

/-- **Matrix Bernstein two-sided norm bound (`thm:bernstein`, repaired with prefactor `2 * d`
and threshold `√(2 n σ² t) + 2 c t`)**: for independent centered symmetric random matrices
`X : Fin n → Ω → Matrix d d ℝ` with `‖X i ω‖ ≤ B` a.e., `‖∫ (X i) ^ 2‖ ≤ σ_sq` (`σ_sq > 0`),
and `‖∫ (posPart (X i)) ^ q‖ ≤ (q! / 2) * σ_sq * c ^ (q - 2)` and
`‖∫ (posPart (-X i)) ^ q‖ ≤ (q! / 2) * σ_sq * c ^ (q - 2)` for `q ≥ 3` (`c > 0`), for every `t > 0`,
`μ.real {ω | √(2 * n * σ_sq * t) + 2 * c * t ≤ ‖∑ i, X i ω‖} ≤ 2 * card d * exp (-t)`. -/
theorem bernstein_matrix_norm [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {B σ_sq c : ℝ} (hσ : 0 < σ_sq) (hc : 0 < c) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hX_var : ∀ i, ‖∫ ω, (X i ω) ^ 2 ∂μ‖ ≤ σ_sq)
    (hX_mom_pos : ∀ i, ∀ q ≥ 3,
      ‖∫ ω, (posPart (X i ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * σ_sq * c ^ (q - 2))
    (hX_mom_neg : ∀ i, ∀ q ≥ 3,
      ‖∫ ω, (posPart (-X i ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * σ_sq * c ^ (q - 2))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | Real.sqrt (2 * (n : ℝ) * σ_sq * t) + 2 * c * t ≤ ‖∑ i, X i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t) := by
  set u : ℝ := Real.sqrt (2 * (n : ℝ) * σ_sq * t) + 2 * c * t
  have hS_symm : ∀ᵐ ω ∂μ, (∑ i, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
      fun i _ ↦ hX_symm i] with ω hω
    exact isSymm_finsetSum_mc2 fun i _ ↦ hω i (Finset.mem_univ i)
  have hnull : μ.real {ω | ¬ (∑ i, X i ω).IsSymm} = 0 := by
    simp [Measure.real, ae_iff.mp hS_symm]
  have hsub : {ω | u ≤ ‖∑ i, X i ω‖} ⊆
      ({ω | u ≤ (∑ i, X i ω).lambdaMax} ∪ {ω | u ≤ (∑ i, -X i ω).lambdaMax}) ∪
        {ω | ¬ (∑ i, X i ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (∑ i, X i ω).IsSymm
    · refine Or.inl ?_
      dsimp only [mem_ofPred_eq] at hω ⊢
      rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      simpa only [mem_union, mem_ofPred_eq, Finset.sum_neg_distrib] using hω
    · exact Or.inr hsy
  have hmeas_le : μ.real {ω | u ≤ ‖∑ i, X i ω‖} ≤
      μ.real {ω | u ≤ (∑ i, X i ω).lambdaMax} + μ.real {ω | u ≤ (∑ i, -X i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((by rw [hnull, add_zero] : _ = _).trans_le (measureReal_union_le _ _)))
  have hpos := bernstein_matrix_lambdaMax hX_ind hX_meas hX_symm hX_mean hσ hc hX_bdd
    hX_var hX_mom_pos ht
  have hneg := bernstein_matrix_lambdaMax (X := fun i ω ↦ -X i ω)
    (hX_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg)) (fun i ↦ (hX_meas i).neg)
    (fun i ↦ by filter_upwards [hX_symm i] with ω hω; exact hω.neg)
    (fun i ↦ by rw [integral_neg, hX_mean i, neg_zero])
    hσ hc
    (fun i ↦ by filter_upwards [hX_bdd i] with ω hω; simpa only [norm_neg] using hω)
    (fun i ↦ by simpa only [neg_sq] using hX_var i)
    hX_mom_neg ht
  linarith

end BernsteinTail

/-- **Erratum counterexample for `thm:bernstein` (`concentration.tex:377`)**: for `d = 1`, `n = 1`,
Rademacher `X₁ ∈ {-1, 1}`, `σ² = 1`, `c = 1`, and `t = 1 / 10`,
`d * exp (-t) = exp (-1 / 10) < 1 = P(‖X₁‖ ≥ √(2 * 1 * 1 * (1/10)) + 1 * (1/10))`. -/
theorem not_bernstein_matrix_norm_prefactor_one :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let X : Fin 1 → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun _ b ↦ if b then 1 else -1
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i ω, (X i ω).IsSymm) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧ ‖∫ ω, (X 0 ω) ^ 2 ∂μ‖ ≤ 1 ∧
      (∀ q ≥ 3, ‖∫ ω, (posPart (X 0 ω)) ^ q ∂μ‖ ≤ (q.factorial / 2 : ℝ) * 1 * (1 : ℝ) ^ (q - 2)) ∧
      (Fintype.card (Fin 1) : ℝ) * Real.exp (-(1 / 10 : ℝ)) <
        μ.real {ω | Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤
          ‖∑ i : Fin 1, X i ω‖} := by
  intro μ X
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hind : iIndepFun X μ := iIndepFun_fin1_mc2 X
  have hsymm : ∀ i ω, (X i ω).IsSymm := fun _ b ↦ by
    dsimp only [X]; split_ifs
    · exact Matrix.isSymm_one
    · exact Matrix.isSymm_one.neg
  have hint_eq (f : Bool → Matrix (Fin 1) (Fin 1) ℝ) :
      ∫ ω, f ω ∂μ = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
    rw [integral_fintype Integrable.of_finite]
    simp [μ, Measure.real]
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun _ ↦ by
    rw [hint_eq]
    simp only [X, ↓reduceIte, Bool.false_eq_true, smul_neg]
    exact add_neg_cancel _
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := l2_opNorm_one_eq_one
  have hvar : ‖∫ ω, (X 0 ω) ^ 2 ∂μ‖ ≤ 1 := by
    have hint_sq : ∫ ω, (X 0 ω) ^ 2 ∂μ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hsq_eq : ∀ b : Bool, (X 0 b) ^ 2 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun b ↦ by
        dsimp only [X]; split_ifs <;> simp
      simp_rw [hsq_eq]
      rw [integral_const, probReal_univ, one_smul]
    rw [hint_sq, hnorm1]
  have hmom : ∀ q ≥ 3, ‖∫ ω, (posPart (X 0 ω)) ^ q ∂μ‖ ≤
      (q.factorial / 2 : ℝ) * 1 * (1 : ℝ) ^ (q - 2) := by
    intro q hq
    have hq0 : q ≠ 0 := by omega
    have hpos_true : (posPart (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ q = 1 := by
      rw [posPart_pow_eq_cfc Matrix.isSymm_one, ← Matrix.diagonal_one, cfc_diagonal_real]
      ext i j; fin_cases i; fin_cases j; simp
    have hpos_false : (posPart (-1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ q = 0 := by
      rw [posPart_pow_eq_cfc Matrix.isSymm_one.neg,
        show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) by
          ext i j; fin_cases i; fin_cases j; simp,
        cfc_diagonal_real]
      ext i j; fin_cases i; fin_cases j; simp [zero_pow hq0]
    have heq : ∫ ω, (posPart (X 0 ω)) ^ q ∂μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hint_eq]
      simp [X, hpos_true, hpos_false]
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, mul_one, one_pow, mul_one,
      mul_one]
    have h6 : 6 ≤ q.factorial := by
      calc 6 = (3 : ℕ).factorial := rfl
        _ ≤ q.factorial := Nat.factorial_le hq
    have h6r : (6 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast h6
    linarith
  have hthr : Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤ 1 := by
    have hsq : Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hLHS : μ.real {ω | Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤
      ‖∑ i : Fin 1, X i ω‖} = 1 := by
    have huniv : {ω | Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤
        ‖∑ i : Fin 1, X i ω‖} = Set.univ := by
      ext b
      have hn1 : ‖X 0 b‖ = 1 := by dsimp only [X]; split_ifs <;> simp [hnorm1]
      have hle1 : Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤ ‖X 0 b‖ := by
        linarith [hthr, hn1]
      simpa only [mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] using hle1
    rw [huniv, probReal_univ]
  have hRHS_lt : (Fintype.card (Fin 1) : ℝ) * Real.exp (-(1 / 10 : ℝ)) < 1 := by
    simp only [Fintype.card_fin, Nat.cast_one, one_mul]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hlt : (Fintype.card (Fin 1) : ℝ) * Real.exp (-(1 / 10 : ℝ)) <
      μ.real {ω | Real.sqrt (2 * (1 : ℝ) * 1 * (1 / 10)) + 1 * (1 / 10) ≤
        ‖∑ i : Fin 1, X i ω‖} := by
    linarith [hRHS_lt, hLHS]
  exact ⟨hprob, hind, hsymm, hmean, hvar, hmom, hlt⟩

end MatrixBernsteinPaper

end Papers.arxiv_2012_15726
