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
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrix Chernoff, Bennett, and Bernstein Inequalities (`arxiv:2012.15726`)

Formalizes Appendix A.2.1–A.2.2 (`concentration.tex`, lines 159–399) from
Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`), built on `Mathlib`, `TauCeti`, `PaperLib`,
and `Papers.«arxiv-2012.15726».MatrixLemmas`:

1. **PSD Matrix MGF Bound (`lma:mgf-bound`)**: `mgf_bound_posSemidef`, bounding `∫ exp (t • X)`
   between `1 + ((exp (t * L) - 1) / L) • ∫ X` and `exp (((exp (t * L) - 1) / L) • ∫ X)`.
2. **Matrix Chernoff Inequalities (`thm:chernoff-matrix` and Corollary)**:
   `chernoff_matrix_lambdaMin`, `chernoff_matrix_norm`, the exponential-form corollary
   `chernoff_matrix_lambdaMin_exp` (with factor `n`), and its weakened form
   `chernoff_matrix_lambdaMin_exp_weak` (matching the literal formula in `concentration.tex:188`).
3. **Canonical Basis Tightness Remark (`concentration.tex:238-240`)**:
   `canonical_basis_norm_eq_card_mul_mean`, showing `‖X i‖ = 1 = d * ‖𝔼 X‖` for uniform
   diagonal basis matrices `Eᵢᵢ`.
4. **Matrix Bennett MGF and Tail Bounds (`lma:bennett`, `thm:bennett`)**:
   `bennett_mgf_bound` (one-sided Loewner upper bound `X ≤ L • 1`),
   `bennett_mgf_bound_of_norm_le` (two-sided norm bound `‖X‖ ≤ L`),
   one-sided `bennett_matrix_lambdaMax`, repaired two-sided `bennett_matrix_norm`
   (prefactor `2 * d`),
   and the 1×1 Rademacher counterexample `not_bennett_matrix_norm_prefactor_one` to prefactor `d`.
5. **Matrix Bernstein MGF and Tail Bounds (`lma:bernstein`, `thm:bernstein`)**:
   `bernstein_mgf_bound` (scalar-variance RHS `((t²/2)/(1 - c*t) * σ²) • 1`),
   `bernstein_mgf_bound_loewner` (Loewner moment condition with matrix-variance RHS),
   `not_bernstein_mgf_bound_matrix_var` (2×2 diagonal counterexample showing norm-only moment
   bounds do not yield the matrix-variance exponent), `bernstein_matrix_lambdaMax`,
   `bernstein_matrix_norm`, and `not_bernstein_matrix_norm_prefactor_one`.

## Source correspondence

* `concentration.tex`:
  - `lma:mgf-bound`: `mgf_bound_posSemidef`.
  - `thm:chernoff-matrix`: `chernoff_matrix_lambdaMin`, `chernoff_matrix_norm`.
  - Corollary (`concentration.tex:184-190`): `chernoff_matrix_lambdaMin_exp`,
    `chernoff_matrix_lambdaMin_exp_weak`.
  - Remark (`concentration.tex:238-240`): `canonical_basis_norm_eq_card_mul_mean`.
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

private lemma posSemidef_finsetSum_mc2 {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.PosSemidef.zero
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
  simp only [OrthonormalBasis.coe_toBasis]
  have heig : Matrix.toEuclideanLin (Matrix.diagonal v) (EuclideanSpace.basisFun d ℝ i) =
      (v i) • (EuclideanSpace.basisFun d ℝ i) := by
    ext j
    simp only [EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toLpLin,
      PiLp.ofLp_single, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one,
      Matrix.col_diagonal, Pi.smul_apply, one_smul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Pi.single_apply, eq_comm]
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toLpLin,
    PiLp.ofLp_single, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one,
    Matrix.col_diagonal, Pi.smul_apply, one_smul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Pi.single_apply, eq_comm, RCLike.ofReal_real_eq_id, id_eq]

private lemma measurable_posPart : Measurable (posPart : Matrix d d ℝ → Matrix d d ℝ) := by
  have heq : (posPart : Matrix d d ℝ → Matrix d d ℝ) = cfc (fun x : ℝ ↦ max x 0) :=
    funext posPart_def
  rw [heq]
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

/-! ### 1. PSD Matrix MGF Bound (`lma:mgf-bound`) -/

section MGFBoundPSD

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **PSD Matrix MGF Bound (`lma:mgf-bound`, `concentration.tex:194-217`)**: if `X` is a.e.
measurable, positive semidefinite, and satisfies `‖X ω‖ ≤ L` a.e. for `L > 0`, then for every
`t : ℝ`,
`∫ exp (t • X) ≤ 1 + ((exp (t * L) - 1) / L) • ∫ X ≤ exp (((exp (t * L) - 1) / L) • ∫ X)`. -/
theorem mgf_bound_posSemidef {X : Ω → Matrix d d ℝ} (hXm : AEMeasurable X μ)
    (hXpsd : ∀ᵐ ω ∂μ, (X ω).PosSemidef) {L : ℝ} (hL : 0 < L)
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ L) (t : ℝ) :
    ∫ ω, exp (t • X ω) ∂μ ≤ 1 + ((Real.exp (t * L) - 1) / L) • ∫ ω, X ω ∂μ ∧
      1 + ((Real.exp (t * L) - 1) / L) • ∫ ω, X ω ∂μ ≤
        exp (((Real.exp (t * L) - 1) / L) • ∫ ω, X ω ∂μ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  set c : ℝ := (Real.exp (t * L) - 1) / L
  have hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm := by
    filter_upwards [hXpsd] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have htm : AEMeasurable (fun ω ↦ t • X ω) μ := hXm.const_smul t
  have hts : ∀ᵐ ω ∂μ, (t • X ω).IsSymm := by
    filter_upwards [hXs] with ω hω; exact hω.smul t
  have htb : ∀ᵐ ω ∂μ, ‖t • X ω‖ ≤ |t| * L := by
    filter_upwards [hXb] with ω hω
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg t)
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable L hXb
  have hexp_int : Integrable (fun ω ↦ exp (t • X ω)) μ := Integrable.of_bound
    ((NormedSpace.exp_continuous).measurable.comp_aemeasurable htm).aestronglyMeasurable
    (Real.exp (|t| * L)) (by
      filter_upwards [hts, htb] with ω hs hb; exact norm_exp_le_of_symm_mc2 hs hb)
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) μ := integrable_const _
  have hcX : Integrable (fun ω ↦ c • X ω) μ := hXint.smul c
  have hrhs_int : Integrable (fun ω ↦ (1 : Matrix d d ℝ) + c • X ω) μ := h1.add hcX
  have hint_le : ∫ ω, exp (t • X ω) ∂μ ≤ 1 + c • ∫ ω, X ω ∂μ :=
    (integral_mono_loewner_ae_mc2 hexp_int hrhs_int (by
      filter_upwards [hXpsd, hXb] with ω hpsd hbd
      exact hpsd.exp_smul_le_one_add hL hbd t)).trans_eq (by
      rw [integral_add h1 hcX, integral_const, probReal_univ, one_smul, integral_smul])
  have hcE_herm : (c • ∫ ω, X ω ∂μ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_integral_mc2 hXint hXs).smul c)
  exact ⟨hint_le, Matrix.one_add_le_exp_of_isHermitian hcE_herm⟩

end MGFBoundPSD

/-! ### 2. Matrix Chernoff Inequalities (`thm:chernoff-matrix` and Corollary) -/

section MatrixChernoffPaper

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Matrix Chernoff lower-tail bound (`thm:chernoff-matrix`, `concentration.tex:172-174`)**:
for independent PSD `X : Fin n → Ω → Matrix d d ℝ` with `‖X i ω‖ ≤ L` a.e. (`L > 0`),
`S = ∑ i, X i`, and `0 < ε < 1`,
`μ.real {ω | (S ω).lambdaMin ≤ (1 - ε) * (∑ i, ∫ X i).lambdaMin} ≤
  card d * (exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((∑ i, ∫ X i).lambdaMin / L)`. -/
theorem chernoff_matrix_lambdaMin [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {L : ℝ} (hL : 0 < L)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | (∑ i, X i ω).lambdaMin ≤ (1 - ε) * (∑ i, ∫ ω, X i ω ∂μ).lambdaMin} ≤
      (Fintype.card d : ℝ) *
        (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((∑ i, ∫ ω, X i ω ∂μ).lambdaMin / L) := by
  have hch := Matrix.matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := Finset.univ)
    (fun i _ ↦ hX_psd i) hL (fun i _ ↦ hX_bdd i) le_rfl hε0.le hε1
  refine hch.trans_eq ?_
  congr 1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hbase : 0 < Real.exp (-ε) / (1 - ε) ^ (1 - ε) :=
    div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1ε _)
  rw [Real.rpow_def_of_pos hbase,
    Real.log_div (Real.exp_ne_zero _) (Real.rpow_pos_of_pos h1ε _).ne',
    Real.log_exp, Real.log_rpow h1ε, Matrix.chernoffLowerRate_def]
  ring_nf

/-- **Matrix Chernoff upper-tail norm bound (`thm:chernoff-matrix`, `concentration.tex:177-179`)**:
for independent PSD `X : Fin n → Ω → Matrix d d ℝ` with `‖X i ω‖ ≤ L` a.e. (`L > 0`),
`S = ∑ i, X i`, and `0 < ε < 1`,
`μ.real {ω | (1 + ε) * ‖∑ i, ∫ X i‖ ≤ ‖S ω‖} ≤
  card d * (exp ε / (1 + ε) ^ (1 + ε)) ^ (‖∑ i, ∫ X i‖ / L)`. -/
theorem chernoff_matrix_norm [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {L : ℝ} (hL : 0 < L)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | (1 + ε) * ‖∑ i, ∫ ω, X i ω ∂μ‖ ≤ ‖∑ i, X i ω‖} ≤
      (Fintype.card d : ℝ) *
        (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖∑ i, ∫ ω, X i ω ∂μ‖ / L) := by
  set E : Matrix d d ℝ := ∑ i, ∫ ω, X i ω ∂μ
  have hE_psd : E.PosSemidef := posSemidef_finsetSum_mc2 fun i _ ↦
    posSemidef_integral_mc2 (Integrable.of_bound (hX_meas i).aestronglyMeasurable L (hX_bdd i))
      (hX_psd i)
  have hS_psd : ∀ᵐ ω ∂μ, (∑ i, X i ω).PosSemidef := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
      fun i _ ↦ hX_psd i] with ω hω
    exact posSemidef_finsetSum_mc2 fun i _ ↦ hω i (Finset.mem_univ i)
  have hnull : μ.real {ω | ¬ (∑ i, X i ω).PosSemidef} = 0 := by
    simp [Measure.real, ae_iff.mp hS_psd]
  have hsub : {ω | (1 + ε) * ‖E‖ ≤ ‖∑ i, X i ω‖} ⊆
      {ω | (1 + ε) * E.lambdaMax ≤ (∑ i, X i ω).lambdaMax} ∪
        {ω | ¬ (∑ i, X i ω).PosSemidef} := fun ω hω ↦ by
    by_cases hp : (∑ i, X i ω).PosSemidef
    · refine Or.inl ?_
      dsimp only [mem_ofPred_eq] at hω ⊢
      rwa [hE_psd.lambdaMax_eq_norm, hp.lambdaMax_eq_norm]
    · exact Or.inr hp
  have hmeas_le : μ.real {ω | (1 + ε) * ‖E‖ ≤ ‖∑ i, X i ω‖} ≤
      μ.real {ω | (1 + ε) * E.lambdaMax ≤ (∑ i, X i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hch := Matrix.matrix_chernoff_lambdaMax_ge hX_ind hX_meas (s := Finset.univ)
    (fun i _ ↦ hX_psd i) hL (fun i _ ↦ hX_bdd i) (μ_max := E.lambdaMax) le_rfl hε0.le
  refine (hmeas_le.trans hch).trans_eq ?_
  rw [hE_psd.lambdaMax_eq_norm]
  congr 1
  have h1ε : 0 < 1 + ε := by linarith
  have hbase : 0 < Real.exp ε / (1 + ε) ^ (1 + ε) :=
    div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1ε _)
  rw [Real.rpow_def_of_pos hbase,
    Real.log_div (Real.exp_ne_zero _) (Real.rpow_pos_of_pos h1ε _).ne',
    Real.log_exp, Real.log_rpow h1ε, Matrix.chernoffUpperRate_def]
  ring_nf

/-- **Exponential Matrix Chernoff Corollary (`concentration.tex:184-190`, strong form with `n`)**:
for independent PSD `X : Fin n → Ω → Matrix d d ℝ` with identical mean `E₀ = ∫ X i`,
`‖X i ω‖ ≤ L` a.e. (`L > 0`), and `0 < ε < 1`,
`μ.real {ω | (∑ i, X i ω).lambdaMin ≤ (1 - ε) * (∑ i, ∫ X i).lambdaMin} ≤
  card d * exp (-n * ε² * E₀.lambdaMin / (2 * L))`. -/
theorem chernoff_matrix_lambdaMin_exp [Nonempty d] {n : ℕ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {L : ℝ} (hL : 0 < L)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) {E₀ : Matrix d d ℝ}
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | (∑ i, X i ω).lambdaMin ≤ (1 - ε) * (∑ i, ∫ ω, X i ω ∂μ).lambdaMin} ≤
      (Fintype.card d : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 * E₀.lambdaMin / (2 * L)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hch := Matrix.matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := Finset.univ)
      (fun i _ ↦ hX_psd i) hL (fun i _ ↦ hX_bdd i) le_rfl hε0.le hε1
    simpa using hch
  have hsum : ∑ i : Fin n, ∫ ω, X i ω ∂μ = (n : ℝ) • E₀ := by
    simp only [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  let i₀ : Fin n := ⟨0, hn⟩
  have hE₀_psd : E₀.PosSemidef := by
    rw [← hX_mean i₀]
    exact posSemidef_integral_mc2
      (Integrable.of_bound (hX_meas i₀).aestronglyMeasurable L (hX_bdd i₀)) (hX_psd i₀)
  have hE₀_symm : E₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE₀_psd.isHermitian
  have hsum_min : (∑ i : Fin n, ∫ ω, X i ω ∂μ).lambdaMin = (n : ℝ) * E₀.lambdaMin := by
    rw [hsum, hE₀_symm.lambdaMin_smul (Nat.cast_nonneg n)]
  have hch := Matrix.matrix_chernoff_lambdaMin_le hX_ind hX_meas (s := Finset.univ)
    (fun i _ ↦ hX_psd i) hL (fun i _ ↦ hX_bdd i) le_rfl hε0.le hε1
  rw [hsum_min] at hch ⊢
  refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hrate : ε ^ 2 / 2 ≤ Matrix.chernoffLowerRate ε := by
    rw [Matrix.chernoffLowerRate_eq_bennettRate_neg]
    exact ProbabilityTheory.sq_div_two_le_bennettRate_neg hε0.le hε1
  have hcoeff : 0 ≤ (n : ℝ) * E₀.lambdaMin / L :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) hE₀_psd.lambdaMin_nonneg) hL.le
  calc -(((n : ℝ) * E₀.lambdaMin) / L) * Matrix.chernoffLowerRate ε
      ≤ -(((n : ℝ) * E₀.lambdaMin) / L) * (ε ^ 2 / 2) := by nlinarith
    _ = -(n : ℝ) * ε ^ 2 * E₀.lambdaMin / (2 * L) := by ring

/-- **Exponential Matrix Chernoff Corollary (`concentration.tex:188`, literal form)**: for
`1 ≤ n`, dropping the factor `n ≥ 1` in the negative exponent yields the weaker bound
`card d * exp (-ε² * E₀.lambdaMin / (2 * L))`. -/
theorem chernoff_matrix_lambdaMin_exp_weak [Nonempty d] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    {L : ℝ} (hL : 0 < L) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) {E₀ : Matrix d d ℝ}
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real {ω | (∑ i, X i ω).lambdaMin ≤ (1 - ε) * (∑ i, ∫ ω, X i ω ∂μ).lambdaMin} ≤
      (Fintype.card d : ℝ) * Real.exp (-ε ^ 2 * E₀.lambdaMin / (2 * L)) := by
  have hstrong := chernoff_matrix_lambdaMin_exp hX_ind hX_meas hX_psd hL hX_bdd hX_mean hε0 hε1
  refine hstrong.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnum : 0 ≤ ε ^ 2 * E₀.lambdaMin := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · omega
    · let i₀ : Fin n := ⟨0, hn0⟩
      have hE₀_psd : E₀.PosSemidef := by
        rw [← hX_mean i₀]
        exact posSemidef_integral_mc2
          (Integrable.of_bound (hX_meas i₀).aestronglyMeasurable L (hX_bdd i₀)) (hX_psd i₀)
      exact mul_nonneg (sq_nonneg ε) hE₀_psd.lambdaMin_nonneg
  have hle : ε ^ 2 * E₀.lambdaMin ≤ (n : ℝ) * ε ^ 2 * E₀.lambdaMin := by
    calc ε ^ 2 * E₀.lambdaMin = 1 * (ε ^ 2 * E₀.lambdaMin) := (one_mul _).symm
      _ ≤ (n : ℝ) * (ε ^ 2 * E₀.lambdaMin) := mul_le_mul_of_nonneg_right hn1 hnum
      _ = (n : ℝ) * ε ^ 2 * E₀.lambdaMin := by ring
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end MatrixChernoffPaper

/-! ### 3. Tightness of `𝔼‖X‖ ≤ d ‖𝔼 X‖` on Canonical Basis (`concentration.tex:238-240`) -/

section CanonicalBasisRemark

/-- **Canonical-basis tightness witness (`concentration.tex:238-240`)**: for nonempty `d`, let
`X i = Matrix.single i i 1` be the `i`-th diagonal canonical basis matrix sampled uniformly on `d`.
Then `‖X i‖ = 1` for every `i`, `‖(card d)⁻¹ • ∑ i, X i‖ = (card d)⁻¹`, and
`1 = (card d : ℝ) * ‖(card d)⁻¹ • ∑ i, X i‖`. -/
theorem canonical_basis_norm_eq_card_mul_mean (d : Type*) [Fintype d] [DecidableEq d]
    [Nonempty d] :
    let _ : MeasurableSpace d := ⊤
    let X : d → Matrix d d ℝ := fun i ↦ Matrix.single i i 1
    let μ : Measure d := (Fintype.card d : ℝ≥0∞)⁻¹ • Measure.count
    IsProbabilityMeasure μ ∧
      (∀ i : d, ‖X i‖ = 1) ∧
      (∫ i, X i ∂μ = (Fintype.card d : ℝ)⁻¹ • ∑ i : d, X i) ∧
      ‖(Fintype.card d : ℝ)⁻¹ • ∑ i : d, X i‖ = (Fintype.card d : ℝ)⁻¹ ∧
      (1 : ℝ) = (Fintype.card d : ℝ) * ‖(Fintype.card d : ℝ)⁻¹ • ∑ i : d, X i‖ := by
  intro _ X μ
  have _ : MeasurableSingletonClass d := ⟨fun _ ↦ trivial⟩
  have hcard_ne : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hsum1 : ∑ i : d, X i = (1 : Matrix d d ℝ) := by
    ext j k
    simp only [X, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : ∀ i : d, ¬ (i = j ∧ i = k) := fun i ⟨hij, hik⟩ ↦ hjk (hij.symm.trans hik)
      simp [hjk, hne]
  have hnorm_Xi : ∀ i : d, ‖X i‖ = 1 := fun i ↦ by
    have hdiag : X i = Matrix.diagonal (Pi.single i (1 : ℝ)) := by
      ext j k
      simp only [X, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hij : i = j <;> simp [hij, eq_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjk h), ite_eq_right_iff]
        rintro ⟨hij, hik⟩
        exact False.elim (hjk (hij.symm.trans hik))
    rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_one]
  have hint : ∫ i, X i ∂μ = (Fintype.card d : ℝ)⁻¹ • ∑ i : d, X i := by
    rw [integral_fintype Integrable.of_finite]
    simp [μ, Measure.real, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.smul_sum]
  have hnorm_mean : ‖(Fintype.card d : ℝ)⁻¹ • ∑ i : d, X i‖ = (Fintype.card d : ℝ)⁻¹ := by
    rw [hsum1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      l2_opNorm_one_eq_one, mul_one]
  exact ⟨hprob, hnorm_Xi, hint, hnorm_mean, by rw [hnorm_mean, mul_inv_cancel₀ hcard_ne]⟩

end CanonicalBasisRemark

end Papers.arxiv_2012_15726
