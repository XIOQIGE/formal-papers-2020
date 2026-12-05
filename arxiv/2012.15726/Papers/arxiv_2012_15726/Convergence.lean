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

public import Papers.arxiv_2012_15726.OptimalDesign
public import Papers.arxiv_2012_15726.MatrixChernoff
public import Papers.arxiv_2012_15726.MatrixBernstein
public import Papers.arxiv_2012_15726.IntrinsicDimension

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Convergence Rates for Randomized E- and G-Optimal Experimental Design (`arxiv:2012.15726`)

Formalizes Section 3 (`convergence.tex`, lines 46–64 and 110–123) and Appendix A.2.3
(`concentration.tex`, lines 400–432) from Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`) under
standard Lean axioms:

1. **Randomized E-optimal design convergence (`thm:big-result`, E-optimality)**:
   `eOptimal_randomized_convergence`, proving that for `n` i.i.d. draws from an E-optimal discrete
   design `μ_star` with `n > 2 L ‖M(μ_star)⁻¹‖ log(d / δ)`, with probability at least `1 - δ`, the
   empirical information matrix `S_n` is positive definite and
   `f_E(S_n⁻¹) ≤ (1 + 1 / (√(n / (2 L ‖M(μ_star)⁻¹‖ log(d / δ))) - 1)) f_{E,n}^*`.
2. **Randomized G-optimal design convergence (`thm:big-result`, G-optimality)**:
   - `gOptimal_randomized_convergence_explicit`, combining Matrix Chernoff and Matrix Bennett via
     union bound to prove that with probability at least `1 - 2 δ`, `S_n ≻ 0` and
     `f_G(S_n⁻¹) ≤ (1 + (L / d) ‖M(μ_star)⁻¹‖² ((t_b / n) / (1 - ε_h))) f_{G,n}^*`.
   - `gOptimal_randomized_convergence_isLittleO`, proving that the excess relative-error rate
     beyond `(L / d) ‖M(μ_star)⁻¹‖² √(2 σ² log(2 d / δ) / n)` is `o(1 / √n)` as `n → ∞`.
3. **Refined intrinsic-dimension G-optimal design convergence (`convergence.tex:110-123`)**:
   - `gOptimal_refined_intdim_convergence`, replacing the ambient dimension `d` in the leading
     variance log-factor by `d_tilde_exact = updim(V) + lowdim(V) exp(-n ‖V‖ (1 - κ_V⁻¹) / 4)` via
     the refined intrinsic Matrix Bernstein inequality (`bernstein_matrix_int_norm`).
   - `gOptimal_refined_intdim_convergence_quarter`, the specialization under `1 / 4 ≤ ‖V‖` with
     decay exponent `-n (1 - κ_V⁻¹) / 16` (`bernstein_matrix_int_norm_quarter`).
4. **Non-degenerate intended-domain witness**:
   `two_dim_scaled_basis_design_witness`, instantiating `d = Fin 2`, `K = Fin 2`,
   `x 0 = ![1, 0]`, `x 1 = ![0, 1 / 2]`, and uniform `μ_star` (`1 / 2, 1 / 2`), verifying
   G-optimality, positive definiteness and spectral gap `0 < λ_min(V) < ‖V‖` of
   `V = designSampleCov x μ_star`, and
   `gOptimalSampleValue x (designInfoMatrix x μ_star) 10 = 2 / 10`.

## Main declarations

* `eOptimal_randomized_convergence`
* `gOptimal_randomized_convergence_explicit`
* `gOptimal_randomized_convergence_isLittleO`
* `gOptimal_refined_intdim_convergence`
* `gOptimal_refined_intdim_convergence_quarter`
* `two_dim_scaled_basis_design_witness`

## Source correspondence

* `convergence.tex`:
  - `thm:big-result` (`convergence.tex:46-64`): `eOptimal_randomized_convergence`,
    `gOptimal_randomized_convergence_explicit`, `gOptimal_randomized_convergence_isLittleO`.
  - Section 3.1 theorem (`convergence.tex:110-123`): `gOptimal_refined_intdim_convergence`,
    `gOptimal_refined_intdim_convergence_quarter`.
* `concentration.tex`:
  - Proof of `thm:big-result` (`concentration.tex:400-432`): `eOptimal_randomized_convergence`,
    `gOptimal_randomized_convergence_explicit`, `gOptimal_randomized_convergence_isLittleO`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2012_15726

/-! ### Private Helpers -/

section Helpers

private lemma posDef_of_isSymm_of_lambdaMin_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hlam : 0 < A.lambdaMin) : A.PosDef := by
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp [Matrix.lambdaMin_empty] at hlam
  have hle : A.lambdaMin • (1 : Matrix ι ι ℝ) ≤ A :=
    (hA.le_lambdaMin_iff_smul_one_le A.lambdaMin).mp le_rfl
  have hdiff_psd : (A - A.lambdaMin • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hle
  have heq : A = A.lambdaMin • (1 : Matrix ι ι ℝ) + (A - A.lambdaMin • (1 : Matrix ι ι ℝ)) := by
    abel
  rw [heq]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef hdiff_psd

private lemma pos_of_norm_toLp_sq_le {κ ι : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι]
    (x : κ → ι → ℝ) (μ : ProbabilityTheory.DiscreteDesign κ)
    (hpos : (designInfoMatrix x μ).PosDef) {L : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L) : 0 < L := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hL0 : 0 ≤ L := (sq_nonneg _).trans (hx k₀)
  by_contra hL
  push Not at hL
  have hL_eq : L = 0 := le_antisymm hL hL0
  have hx0 : ∀ k : κ, x k = 0 := fun k ↦ by
    have hsq : ‖WithLp.toLp 2 (x k)‖ ^ 2 = 0 :=
      le_antisymm (hL_eq ▸ hx k) (sq_nonneg _)
    rw [sq_eq_zero_iff, norm_eq_zero] at hsq
    exact congrArg WithLp.ofLp hsq
  have hM0 : designInfoMatrix x μ = 0 := by
    rw [designInfoMatrix_eq_univ_sum]
    simp [hx0]
  have hdet := hpos.det_pos
  rw [hM0, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

private lemma sum_elemInfoMatrix_isSymm {κ ι Ω : Type*}
    (x : κ → ι → ℝ) {n : ℕ} (I : Fin n → Ω → κ) (ω : Ω) :
    (∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (x (I i ω))).IsSymm := by
  induction n with
  | zero => simp [Matrix.isSymm_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ I i.castSucc)).add
      (Matrix.isHermitian_iff_isSymm.mp
        (ProbabilityTheory.elemInfoMatrix_isHermitian (x (I (Fin.last m) ω))))

private lemma probReal_ge_one_sub_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] {B G : Set Ω} (hsub : Bᶜ ⊆ G) :
    1 - μP.real B ≤ μP.real G := by
  have huniv : (Set.univ : Set Ω) ⊆ G ∪ B := fun ω _ ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · exact Or.inl (hsub hB)
  have h1 : (1 : ℝ) ≤ μP.real G + μP.real B := by
    calc
      (1 : ℝ) = μP.real (Set.univ : Set Ω) := probReal_univ.symm
      _ ≤ μP.real (G ∪ B) := measureReal_mono huniv
      _ ≤ μP.real G + μP.real B := measureReal_union_le G B
  linarith

private lemma probReal_ge_one_sub_two_of_compl_inter_subset {Ω : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] {B₁ B₂ G : Set Ω}
    (hsub : B₁ᶜ ∩ B₂ᶜ ⊆ G) :
    1 - (μP.real B₁ + μP.real B₂) ≤ μP.real G := by
  have huniv : (Set.univ : Set Ω) ⊆ (G ∪ B₁) ∪ B₂ := fun ω _ ↦ by
    by_cases hB₂ : ω ∈ B₂
    · exact Or.inr hB₂
    · by_cases hB₁ : ω ∈ B₁
      · exact Or.inl (Or.inr hB₁)
      · exact Or.inl (Or.inl (hsub ⟨hB₁, hB₂⟩))
  have h0 : μP.real (Set.univ : Set Ω) ≤ μP.real ((G ∪ B₁) ∪ B₂) := measureReal_mono huniv
  have h1 : μP.real ((G ∪ B₁) ∪ B₂) ≤ μP.real (G ∪ B₁) + μP.real B₂ :=
    measureReal_union_le (G ∪ B₁) B₂
  have h2 : μP.real (G ∪ B₁) ≤ μP.real G + μP.real B₁ := measureReal_union_le G B₁
  have huniv_eq : μP.real (Set.univ : Set Ω) = 1 := probReal_univ
  linarith

private lemma inv_one_sub_inv_eq_one_add {R : ℝ} (hR1 : 1 < R) :
    1 / (1 - R⁻¹) = 1 + 1 / (R - 1) := by
  have hR0 : R ≠ 0 := by linarith
  have hRm1 : R - 1 ≠ 0 := sub_ne_zero.mpr hR1.ne'
  have h1m : 1 - R⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hR1))
  field_simp [hR0, hRm1, h1m]
  ring

private lemma chernoff_elemInfoMatrix_bound {κ ι Ω : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hM_pos : (designInfoMatrix x μ_star).PosDef) {L δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let ε_h : ℝ :=
      Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
    0 < L ∧ 0 < n ∧ 0 < ε_h ∧ ε_h < 1 ∧
      μP.real {ω | (∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (x (I i ω))).lambdaMin ≤
        (1 - ε_h) * ((n : ℝ) * M.lambdaMin)} ≤ δ := by
  intro M ε_h
  have hL : 0 < L := pos_of_norm_toLp_sq_le x μ_star hM_pos hx
  obtain ⟨i₀, hi₀⟩ := hM_pos.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hM_min_pos : 0 < M.lambdaMin := hi₀ ▸ hM_pos.eigenvalues_pos i₀
  have hMinv_norm : ‖M⁻¹‖ = (M.lambdaMin)⁻¹ := norm_inv_eq_inv_lambdaMin hM_pos
  have hMinv_pos : 0 < ‖M⁻¹‖ := by
    rw [hMinv_norm]
    exact inv_pos.mpr hM_min_pos
  set u_h : ℝ := Real.log ((Fintype.card ι : ℝ) / δ)
  have hthr_pos : 0 < 2 * L * ‖M⁻¹‖ * u_h := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hthr_pos hn
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  have hε0 : 0 < ε_h := Real.sqrt_pos.mpr (div_pos hthr_pos hn_pos)
  have hε1 : ε_h < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (div_nonneg hthr_pos.le hn_pos.le) ((div_lt_one hn_pos).mpr hn)
  have hM_symm : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (designInfoMatrix_isHermitian x μ_star)
  let X : Fin n → Ω → Matrix ι ι ℝ := fun i ω ↦ ProbabilityTheory.elemInfoMatrix (x (I i ω))
  have hch_raw := chernoff_matrix_lambdaMin_exp
    (hI_ind.comp (fun _ k ↦ ProbabilityTheory.elemInfoMatrix (x k))
      (fun _ ↦ measurable_of_finite _))
    (fun i ↦ aemeasurable_elemInfoMatrix_comp x (hI_law i).aemeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ProbabilityTheory.elemInfoMatrix_posSemidef _)
    hL
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ norm_elemInfoMatrix_le hL.le (hx (I i ω)))
    (fun i ↦ integral_elemInfoMatrix_comp x μ_star (hI_law i))
    hε0 hε1
  have hch :
      μP.real {ω | (∑ i : Fin n, X i ω).lambdaMin ≤
        (1 - ε_h) * (∑ i : Fin n, ∫ ω, X i ω ∂μP).lambdaMin} ≤
        (Fintype.card ι : ℝ) * Real.exp (-(n : ℝ) * ε_h ^ 2 * M.lambdaMin / (2 * L)) := hch_raw
  have hsum_mean : (∑ i : Fin n, ∫ ω, X i ω ∂μP).lambdaMin = (n : ℝ) * M.lambdaMin := by
    have hsum_eq : ∑ i : Fin n, ∫ ω, X i ω ∂μP = (n : ℝ) • M := by
      calc
        ∑ i : Fin n, ∫ ω, X i ω ∂μP
          = ∑ _i : Fin n, M :=
            Finset.sum_congr rfl fun i _ ↦ integral_elemInfoMatrix_comp x μ_star (hI_law i)
        _ = (n : ℝ) • M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hsum_eq, hM_symm.lambdaMin_smul hn_pos.le]
  rw [hsum_mean] at hch
  have hε_sq : ε_h ^ 2 = 2 * L * ‖M⁻¹‖ * u_h / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg hthr_pos.le hn_pos.le)
  have hexp_arg : -(n : ℝ) * ε_h ^ 2 * M.lambdaMin / (2 * L) = -u_h := by
    rw [hε_sq, hMinv_norm]
    field_simp [hn_pos.ne', hL.ne', hM_min_pos.ne']
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_pos : 0 < (Fintype.card ι : ℝ) / δ := div_pos hd_pos hδ0
  refine ⟨hL, hn_nat_pos, hε0, hε1, hch.trans_eq ?_⟩
  rw [hexp_arg, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  field_simp [hd_pos.ne']

private lemma centered_elemInfoMatrix_props {κ ι Ω : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) (μ_star : ProbabilityTheory.DiscreteDesign κ)
    {L : ℝ} (hL : 0 < L) (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    {n : ℕ} {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let Y : Fin n → Ω → Matrix ι ι ℝ :=
      fun i ω ↦ ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M
    iIndepFun Y μP ∧
      (∀ i : Fin n, AEMeasurable (Y i) μP) ∧
      (∀ i : Fin n, ∀ᵐ ω ∂μP, (Y i ω).IsSymm) ∧
      (∀ i : Fin n, ∫ ω, Y i ω ∂μP = 0) ∧
      (∀ i : Fin n, ∀ᵐ ω ∂μP, ‖Y i ω‖ ≤ L) ∧
      (∀ ω : Ω, ∑ i : Fin n, Y i ω =
        (∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (x (I i ω))) - (n : ℝ) • M) ∧
      (∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μP = (n : ℝ) • designSampleCov x μ_star) := by
  intro M Y
  have hM_symm : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (designInfoMatrix_isHermitian x μ_star)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hI_ind.comp (fun _ k ↦ ProbabilityTheory.elemInfoMatrix (x k) - M)
      (fun _ ↦ measurable_of_finite _)
  · exact fun i ↦ (aemeasurable_elemInfoMatrix_comp x (hI_law i).aemeasurable).sub
      aemeasurable_const
  · exact fun _ ↦ Filter.Eventually.of_forall fun ω ↦
      (Matrix.isHermitian_iff_isSymm.mp
        (ProbabilityTheory.elemInfoMatrix_isHermitian (x (I _ ω)))).sub hM_symm
  · intro i
    have hX_int : Integrable (fun ω ↦ ProbabilityTheory.elemInfoMatrix (x (I i ω))) μP :=
      Integrable.of_bound
        (aemeasurable_elemInfoMatrix_comp x (hI_law i).aemeasurable).aestronglyMeasurable L
        (Filter.Eventually.of_forall fun ω ↦ norm_elemInfoMatrix_le hL.le (hx (I i ω)))
    change ∫ ω, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M) ∂μP = 0
    rw [integral_sub hX_int (integrable_const M),
      integral_elemInfoMatrix_comp x μ_star (hI_law i), integral_const, probReal_univ, one_smul,
      sub_self]
  · exact fun i ↦ Filter.Eventually.of_forall fun ω ↦
      norm_elemInfoMatrix_sub_designInfoMatrix_le x μ_star hL.le hx (I i) ω
  · intro ω
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  · calc
      ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂μP
        = ∑ _i : Fin n, designSampleCov x μ_star :=
          Finset.sum_congr rfl fun i _ ↦
            integral_elemInfoMatrix_sub_sq_comp x μ_star (hI_law i)
      _ = (n : ℝ) • designSampleCov x μ_star := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private lemma gOptimal_sample_inv_bound_of_events {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {n : ℕ} (hn : 0 < n)
    {L ε_h Δ_norm : ℝ} (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hε0 : 0 ≤ ε_h) (hε1 : ε_h < 1)
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm)
    (hS_min : (1 - ε_h) * ((n : ℝ) * (designInfoMatrix x μ_star).lambdaMin) < S.lambdaMin)
    (hS_norm : ‖S - (n : ℝ) • designInfoMatrix x μ_star‖ ≤ Δ_norm) :
    S.PosDef ∧
      gOptimality x S⁻¹ ≤
        (1 + (L / (Fintype.card ι : ℝ)) * ‖(designInfoMatrix x μ_star)⁻¹‖ ^ 2 *
          ((Δ_norm / (n : ℝ)) / (1 - ε_h))) *
          gOptimalSampleValue x (designInfoMatrix x μ_star) n := by
  set M : Matrix ι ι ℝ := designInfoMatrix x μ_star
  have hM_pos : M.PosDef := ((isGOptimalDesign_def x μ_star).mp hopt).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1ε_pos : 0 < 1 - ε_h := sub_pos.mpr hε1
  obtain ⟨i₀, hi₀⟩ := hM_pos.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hM_min_pos : 0 < M.lambdaMin := hi₀ ▸ hM_pos.eigenvalues_pos i₀
  have hS_min_pos : 0 < S.lambdaMin :=
    lt_trans (mul_pos h1ε_pos (mul_pos hn_pos hM_min_pos)) hS_min
  have hS_pos : S.PosDef := posDef_of_isSymm_of_lambdaMin_pos hS_symm hS_min_pos
  have hM_symm : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (designInfoMatrix_isHermitian x μ_star)
  have hMn_min : ((n : ℝ) • M).lambdaMin = (n : ℝ) * M.lambdaMin :=
    hM_symm.lambdaMin_smul hn_pos.le
  have hS_min_ge : (1 - ε_h) * ((n : ℝ) • M).lambdaMin ≤ S.lambdaMin := by
    rw [hMn_min]
    exact hS_min.le
  have hMn_pos : ((n : ℝ) • M).PosDef := hM_pos.smul hn_pos
  have hMn_inv_norm : ‖((n : ℝ) • M)⁻¹‖ = ‖M⁻¹‖ / (n : ℝ) := by
    simpa only [eOptimality_eq_norm] using eOptimality_smul_inv hM_pos hn_pos
  have hS_inv_norm : ‖S⁻¹‖ ≤ (‖M⁻¹‖ / (n : ℝ)) / (1 - ε_h) := by
    have h1 := norm_inv_le_of_lambdaMin_ge hS_pos hMn_pos hε0 hε1 hS_min_ge
    rwa [hMn_inv_norm] at h1
  set Δ : ℝ := (‖M⁻¹‖ ^ 2 * ((Δ_norm / (n : ℝ)) / (1 - ε_h))) / (n : ℝ)
  have hΔ : ‖S⁻¹ - ((n : ℝ) • M)⁻¹‖ ≤ Δ := by
    calc
      ‖S⁻¹ - ((n : ℝ) • M)⁻¹‖
        ≤ ‖S⁻¹‖ * ‖S - (n : ℝ) • M‖ * ‖((n : ℝ) • M)⁻¹‖ := norm_inv_sub_inv_le hS_pos hMn_pos
      _ ≤ ((‖M⁻¹‖ / (n : ℝ)) / (1 - ε_h)) * Δ_norm * (‖M⁻¹‖ / (n : ℝ)) := by
          rw [hMn_inv_norm]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (norm_nonneg _) hn_pos.le)
          exact mul_le_mul hS_inv_norm hS_norm (norm_nonneg _)
            (div_nonneg (div_nonneg (norm_nonneg _) hn_pos.le) h1ε_pos.le)
      _ = Δ := by
          simp only [Δ]
          field_simp [hn_pos.ne', h1ε_pos.ne']
  have hG := gOptimality_sample_inv_le_of_isGOptimalDesign x hopt hn hS_pos hx hΔ
  have hpref : (1 + (L / (Fintype.card ι : ℝ)) * (n : ℝ) * Δ) =
      1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 * ((Δ_norm / (n : ℝ)) / (1 - ε_h)) := by
    simp only [Δ]
    field_simp [hn_pos.ne']
  rw [hpref] at hG
  exact ⟨hS_pos, hG⟩

private lemma gOptimal_intdim_of_bernstein {κ ι Ω : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {L δ d_tilde : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    (hV_min : 0 < (designSampleCov x μ_star).lambdaMin)
    (hV_gap : (designSampleCov x μ_star).lambdaMin < ‖designSampleCov x μ_star‖)
    (hd_pos : 0 < d_tilde)
    (ht_lo : Real.sqrt n * ‖designSampleCov x μ_star‖ + L / (3 * Real.sqrt n) <
      Real.sqrt (4 * ‖designSampleCov x μ_star‖ * Real.log (2 * d_tilde / δ)))
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP)
    (hbern :
      let V : Matrix ι ι ℝ := designSampleCov x μ_star
      let t_int : ℝ := Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde / δ))
      μP.real {ω | Real.sqrt n * t_int ≤
        ‖∑ i : Fin n, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) -
          designInfoMatrix x μ_star)‖} ≤
        2 * d_tilde * Real.exp (-t_int ^ 2 / (4 * ‖V‖))) :
    1 - 2 * δ ≤ μP.real {ω | (∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (x (I i ω))).PosDef ∧
      gOptimality x (∑ i : Fin n, ProbabilityTheory.elemInfoMatrix (x (I i ω)))⁻¹ ≤
        (1 + (L / (Fintype.card ι : ℝ)) * ‖(designInfoMatrix x μ_star)⁻¹‖ ^ 2 *
          (Real.sqrt (4 * (L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)) *
            Real.log (2 * d_tilde / δ) / (n : ℝ)) /
            (1 - Real.sqrt (2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
              Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))))) *
          gOptimalSampleValue x (designInfoMatrix x μ_star) n} := by
  set S_n : Ω → Matrix ι ι ℝ := fun ω ↦ ∑ i, ProbabilityTheory.elemInfoMatrix (x (I i ω))
  set M : Matrix ι ι ℝ := designInfoMatrix x μ_star
  set σ_sq : ℝ := L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)
  set ε_h : ℝ :=
    Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
  have hM_pos : M.PosDef := ((isGOptimalDesign_def x μ_star).mp hopt).1
  obtain ⟨hL, hn_nat_pos, hεh0, hεh1, hch_bound⟩ :=
    chernoff_elemInfoMatrix_bound x hM_pos hx hδ0 hlog hn hI_ind hI_law
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat_pos
  obtain ⟨_, _, _, _, _, hsum_Y, _⟩ :=
    centered_elemInfoMatrix_props x μ_star hL hx hI_ind hI_law
  set V : Matrix ι ι ℝ := designSampleCov x μ_star
  set t_int : ℝ := Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde / δ))
  have hV_norm_pos : 0 < ‖V‖ := lt_trans hV_min hV_gap
  have ht_pos : 0 < t_int := lt_trans (by positivity) ht_lo
  have harg_pos : 0 < 4 * ‖V‖ * Real.log (2 * d_tilde / δ) := by
    by_contra hle
    push Not at hle
    have ht0 : t_int = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hlog_pos : 0 < Real.log (2 * d_tilde / δ) := pos_of_mul_pos_right harg_pos (by positivity)
  have h2d_pos : 0 < 2 * d_tilde / δ := by positivity
  have hint_bound : μP.real {ω | Real.sqrt n * t_int ≤ ‖S_n ω - (n : ℝ) • M‖} ≤ δ := by
    have hev :
        {ω | Real.sqrt n * t_int ≤
          ‖∑ i : Fin n, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M)‖} =
          {ω | Real.sqrt n * t_int ≤ ‖S_n ω - (n : ℝ) • M‖} := by
      ext ω
      dsimp only [mem_ofPred_eq]
      rw [hsum_Y ω]
    have hbern' := hbern
    dsimp only at hbern'
    rw [hev] at hbern'
    refine hbern'.trans_eq ?_
    have ht_sq : t_int ^ 2 = 4 * ‖V‖ * Real.log (2 * d_tilde / δ) := Real.sq_sqrt harg_pos.le
    have hexp_eq : -t_int ^ 2 / (4 * ‖V‖) = -Real.log (2 * d_tilde / δ) := by
      rw [ht_sq]
      field_simp [hV_norm_pos.ne']
    rw [hexp_eq, Real.exp_neg, Real.exp_log h2d_pos, inv_div]
    field_simp [hd_pos.ne']
  have hV_le_σ : ‖V‖ ≤ σ_sq := norm_designSampleCov_le_sigmaSq x μ_star hL.le hx
  have ht_le : t_int ≤ Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ)) :=
    Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_le_σ (by norm_num)) hlog_pos.le)
  have hσ_nn : 0 ≤ σ_sq := (norm_nonneg V).trans hV_le_σ
  have hsq_n : Real.sqrt ((n : ℝ) ^ 2) = (n : ℝ) := Real.sqrt_sq hn_pos.le
  have hΔ_le :
      (Real.sqrt n * t_int) / (n : ℝ) ≤
        Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ) / (n : ℝ)) := by
    calc
      (Real.sqrt n * t_int) / (n : ℝ)
        ≤ (Real.sqrt n * Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le (Real.sqrt_nonneg _)) hn_pos.le
      _ = Real.sqrt ((n : ℝ) * (4 * σ_sq * Real.log (2 * d_tilde / δ))) /
            Real.sqrt ((n : ℝ) ^ 2) := by
          rw [← Real.sqrt_mul hn_pos.le, hsq_n]
      _ = Real.sqrt (((n : ℝ) * (4 * σ_sq * Real.log (2 * d_tilde / δ))) / (n : ℝ) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ) / (n : ℝ)) := by
          congr 1
          field_simp [hn_pos.ne']
  have hunion_le :
      1 - (μP.real {ω | (S_n ω).lambdaMin ≤ (1 - ε_h) * ((n : ℝ) * M.lambdaMin)} +
        μP.real {ω | Real.sqrt n * t_int ≤ ‖S_n ω - (n : ℝ) • M‖}) ≤
      μP.real {ω | (S_n ω).PosDef ∧
        gOptimality x (S_n ω)⁻¹ ≤
          (1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 *
            (Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ) / (n : ℝ)) / (1 - ε_h))) *
            gOptimalSampleValue x M n} := by
    refine probReal_ge_one_sub_two_of_compl_inter_subset fun ω ⟨hω1, hω2⟩ ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω1 hω2
    have hbase := gOptimal_sample_inv_bound_of_events x hopt hn_nat_pos hx hεh0.le hεh1
      (sum_elemInfoMatrix_isSymm x I ω) hω1 hω2.le
    refine ⟨hbase.1, hbase.2.trans ?_⟩
    have hg_nn : 0 ≤ gOptimalSampleValue x M n := by
      rw [gOptimalSampleValue_def]
      exact gOptimality_nonneg_of_posSemidef x (hM_pos.smul hn_pos).inv.posSemidef
    refine mul_le_mul_of_nonneg_right ?_ hg_nn
    refine add_le_add_right ?_ 1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right hΔ_le (sub_pos.mpr hεh1).le
  linarith

end Helpers

/-! ### 1. Randomized E-Optimal Design Convergence (`thm:big-result`) -/

section EOptimalConvergence

/-- **Randomized E-optimal design convergence (`thm:big-result`, `convergence.tex:46-57`)**:
if `μ_star` is an E-optimal discrete design for `x : κ → ι → ℝ` with `‖x_k‖₂² ≤ L`, `0 < δ ≤ 1`,
`0 < log(d / δ)`, and `n > 2 L ‖M(μ_star)⁻¹‖ log(d / δ)`, then for `n` i.i.d. draws `I_i ~ μ_star`
and `S_n = ∑_i x_{I_i} x_{I_i}ᵀ`, with probability at least `1 - δ`, `S_n ≻ 0` and
`f_E(S_n⁻¹) ≤ (1 + 1 / (√(n / (2 L ‖M(μ_star)⁻¹‖ log(d / δ))) - 1)) f_{E,n}^*`. -/
theorem eOptimal_randomized_convergence {κ ι Ω : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsEOptimalDesign x μ_star) {L δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let S_n : Ω → Matrix ι ι ℝ := fun ω ↦ ∑ i, ProbabilityTheory.elemInfoMatrix (x (I i ω))
    1 - δ ≤ μP.real {ω | (S_n ω).PosDef ∧
      eOptimality (S_n ω)⁻¹ ≤
        (1 + 1 / (Real.sqrt ((n : ℝ) /
          (2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
            Real.log ((Fintype.card ι : ℝ) / δ))) - 1)) *
          eOptimalSampleValue (designInfoMatrix x μ_star) n} := by
  intro S_n
  set M : Matrix ι ι ℝ := designInfoMatrix x μ_star
  set u : ℝ := Real.log ((Fintype.card ι : ℝ) / δ)
  have hM_pos : M.PosDef := ((isEOptimalDesign_def x μ_star).mp hopt).1
  obtain ⟨hL, hn_nat_pos, hε0, hε1, hch⟩ :=
    chernoff_elemInfoMatrix_bound x hM_pos hx hδ0 hlog hn hI_ind hI_law
  set ε : ℝ := Real.sqrt (2 * L * ‖M⁻¹‖ * u / (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat_pos
  obtain ⟨i₀, hi₀⟩ := hM_pos.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hM_min_pos : 0 < M.lambdaMin := hi₀ ▸ hM_pos.eigenvalues_pos i₀
  have hMinv_pos : 0 < ‖M⁻¹‖ := by
    rw [norm_inv_eq_inv_lambdaMin hM_pos]
    exact inv_pos.mpr hM_min_pos
  have hthr_pos : 0 < 2 * L * ‖M⁻¹‖ * u := by positivity
  set R : ℝ := Real.sqrt ((n : ℝ) / (2 * L * ‖M⁻¹‖ * u))
  have hR_gt1 : 1 < R := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hthr_pos).mpr hn)
  have hε_eq_Rinv : ε = R⁻¹ := by
    simp only [ε, R]
    rw [← Real.sqrt_inv, inv_div]
  refine (probReal_ge_one_sub_of_compl_subset ?_).trans' (sub_le_sub_left hch 1)
  intro ω hω
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
  have hS_min_pos : 0 < (S_n ω).lambdaMin :=
    lt_trans (mul_pos (sub_pos.mpr hε1) (mul_pos hn_pos hM_min_pos)) hω
  have hS_pos : (S_n ω).PosDef :=
    posDef_of_isSymm_of_lambdaMin_pos (sum_elemInfoMatrix_isSymm x I ω) hS_min_pos
  have hM_symm : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (designInfoMatrix_isHermitian x μ_star)
  have hS_min_ge : (1 - ε) * ((n : ℝ) • M).lambdaMin ≤ (S_n ω).lambdaMin := by
    rw [hM_symm.lambdaMin_smul hn_pos.le]
    exact hω.le
  have he_le := eOptimality_inv_le_of_lambdaMin_ge hS_pos (hM_pos.smul hn_pos) hε0.le hε1 hS_min_ge
  rw [← eOptimalSampleValue_def] at he_le
  have hdiv_eq : eOptimalSampleValue M n / (1 - ε) =
      (1 + 1 / (R - 1)) * eOptimalSampleValue M n := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, hε_eq_Rinv, inv_one_sub_inv_eq_one_add hR_gt1]
  exact ⟨hS_pos, he_le.trans_eq hdiv_eq⟩

end EOptimalConvergence

/-! ### 2. Randomized G-Optimal Design Convergence (`thm:big-result`) -/

section GOptimalConvergence

/-- **Randomized G-optimal design convergence, explicit finite-`n` bound (`thm:big-result`,
`convergence.tex:59-64` & `concentration.tex:400-430`)**:
combining Matrix Chernoff and Matrix Bennett via union bound over `n` i.i.d. draws from a
G-optimal design `μ_star`, with probability at least `1 - 2 δ`, `S_n ≻ 0` and
`f_G(S_n⁻¹) ≤ (1 + (L / d) ‖M(μ_star)⁻¹‖² ((t_b / n) / (1 - ε_h))) f_{G,n}^*`. -/
theorem gOptimal_randomized_convergence_explicit {κ ι Ω : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {L δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let S_n : Ω → Matrix ι ι ℝ := fun ω ↦ ∑ i, ProbabilityTheory.elemInfoMatrix (x (I i ω))
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let σ_sq : ℝ := L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)
    let u_b : ℝ := Real.log (2 * (Fintype.card ι : ℝ) / δ)
    let t_b : ℝ := (2 * L / 3) * u_b + Real.sqrt (2 * (n : ℝ) * σ_sq * u_b)
    let ε_h : ℝ :=
      Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
    1 - 2 * δ ≤ μP.real {ω | (S_n ω).PosDef ∧
      gOptimality x (S_n ω)⁻¹ ≤
        (1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 * ((t_b / (n : ℝ)) / (1 - ε_h))) *
          gOptimalSampleValue x M n} := by
  intro S_n M σ_sq u_b t_b ε_h
  have hM_pos : M.PosDef := ((isGOptimalDesign_def x μ_star).mp hopt).1
  obtain ⟨hL, hn_nat_pos, hεh0, hεh1, hch_bound⟩ :=
    chernoff_elemInfoMatrix_bound x hM_pos hx hδ0 hlog hn hI_ind hI_law
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat_pos
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_pos : 0 < (Fintype.card ι : ℝ) / δ := div_pos hd_pos hδ0
  have hub_gt1 : 1 < 2 * (Fintype.card ι : ℝ) / δ := by
    have h1 : 1 < (Fintype.card ι : ℝ) / δ := (Real.log_pos_iff hratio_pos.le).mp hlog
    linarith [show 2 * (Fintype.card ι : ℝ) / δ = 2 * ((Fintype.card ι : ℝ) / δ) by ring]
  have hub_pos : 0 < u_b := Real.log_pos hub_gt1
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (sq_nonneg L)
    (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (μ_star.apply_nonneg k) (sub_nonneg.mpr (μ_star.apply_le_one k)))
  have htb_pos : 0 < t_b := add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨hY_ind, hY_meas, hY_symm, hY_mean, hY_bdd, hsum_Y, hsum_sq⟩ :=
    centered_elemInfoMatrix_props x μ_star hL hx hI_ind hI_law
  have hY_var :
      ‖∑ i : Fin n, ∫ ω,
        (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M) ^ 2 ∂μP‖ ≤ (n : ℝ) * σ_sq := by
    rw [hsum_sq, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_designSampleCov_le_sigmaSq x μ_star hL.le hx) hn_pos.le
  have hben := bennett_matrix_norm hY_ind hY_meas hY_symm hY_mean hL hY_bdd hY_var htb_pos
  have hben_bound : μP.real {ω | t_b ≤ ‖S_n ω - (n : ℝ) • M‖} ≤ δ := by
    have hev :
        {ω | t_b ≤ ‖∑ i : Fin n, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M)‖} =
          {ω | t_b ≤ ‖S_n ω - (n : ℝ) • M‖} := by
      ext ω
      dsimp only [mem_ofPred_eq]
      rw [hsum_Y ω]
    rw [hev] at hben
    refine hben.trans ?_
    set s : ℝ := Real.sqrt (2 * (n : ℝ) * σ_sq * u_b)
    have hs_sq : s ^ 2 = 2 * (n : ℝ) * σ_sq * u_b := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 2 * L * t_b / 3 + 2 * (n : ℝ) * σ_sq := by positivity
    have hquad : u_b * (2 * L * t_b / 3 + 2 * (n : ℝ) * σ_sq) ≤ t_b ^ 2 := by
      have hid : t_b ^ 2 - u_b * (2 * L * t_b / 3 + 2 * (n : ℝ) * σ_sq) =
          (2 * L / 3) * u_b * s + (s ^ 2 - 2 * (n : ℝ) * σ_sq * u_b) := by
        dsimp only [t_b]; ring
      have hterm_nn : 0 ≤ (2 * L / 3) * u_b * s := by positivity
      linarith
    have hexp_le : -t_b ^ 2 / (2 * L * t_b / 3 + 2 * (n : ℝ) * σ_sq) ≤ -u_b := by
      rw [neg_div]
      exact neg_le_neg ((le_div_iff₀ hden_pos).mpr hquad)
    have h2ratio_pos : 0 < 2 * (Fintype.card ι : ℝ) / δ := div_pos (by positivity) hδ0
    calc
      2 * (Fintype.card ι : ℝ) * Real.exp (-t_b ^ 2 / (2 * L * t_b / 3 + 2 * (n : ℝ) * σ_sq))
        ≤ 2 * (Fintype.card ι : ℝ) * Real.exp (-u_b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = δ := by
          simp only [u_b]
          rw [Real.exp_neg, Real.exp_log h2ratio_pos, inv_div]
          field_simp [hd_pos.ne']
  have hunion_le :
      1 - (μP.real {ω | (S_n ω).lambdaMin ≤ (1 - ε_h) * ((n : ℝ) * M.lambdaMin)} +
        μP.real {ω | t_b ≤ ‖S_n ω - (n : ℝ) • M‖}) ≤
      μP.real {ω | (S_n ω).PosDef ∧
        gOptimality x (S_n ω)⁻¹ ≤
          (1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 * ((t_b / (n : ℝ)) / (1 - ε_h))) *
            gOptimalSampleValue x M n} := by
    refine probReal_ge_one_sub_two_of_compl_inter_subset fun ω ⟨hω1, hω2⟩ ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω1 hω2
    exact gOptimal_sample_inv_bound_of_events x hopt hn_nat_pos hx hεh0.le hεh1
      (sum_elemInfoMatrix_isSymm x I ω) hω1 hω2.le
  linarith

/-- **Asymptotic `o(1 / √n)` excess rate for randomized G-optimal design (`thm:big-result`,
`convergence.tex:61` & `concentration.tex:427`)**:
as `n → ∞`, the difference between the finite-`n` relative-error coefficient
`(L / d) ‖M(μ_star)⁻¹‖² ((t_b(n) / n) / (1 - ε_h(n)))` and the leading term
`(L / d) ‖M(μ_star)⁻¹‖² √(2 σ² / n · log(2 d / δ))` is `o(1 / √n)`. -/
theorem gOptimal_randomized_convergence_isLittleO {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι]
    (x : κ → ι → ℝ) (μ_star : ProbabilityTheory.DiscreteDesign κ)
    {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ)
    (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ)) :
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let σ_sq : ℝ := L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)
    let u_b : ℝ := Real.log (2 * (Fintype.card ι : ℝ) / δ)
    let t_b : ℕ → ℝ := fun n ↦ (2 * L / 3) * u_b + Real.sqrt (2 * (n : ℝ) * σ_sq * u_b)
    let ε_h : ℕ → ℝ := fun n ↦
      Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
    (fun n : ℕ ↦
      (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 * ((t_b n / (n : ℝ)) / (1 - ε_h n)) -
        (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 * Real.sqrt (2 * σ_sq / (n : ℝ) * u_b))
      =o[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) := by
  intro M σ_sq u_b t_b ε_h
  set C : ℝ := (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2
  set c_h : ℝ := 2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ)
  have hc_h_nn : 0 ≤ c_h := by positivity
  have hσ_nn : 0 ≤ σ_sq := mul_nonneg (sq_nonneg L)
    (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (μ_star.apply_nonneg k) (sub_nonneg.mpr (μ_star.apply_le_one k)))
  have hub_nn : 0 ≤ u_b := by
    have hratio : 0 < (Fintype.card ι : ℝ) / δ := by
      have : (0 : ℝ) < (Fintype.card ι : ℝ) := by
        by_contra h
        push Not at h
        have h0 : (Fintype.card ι : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        simp [h0] at hlog
      exact div_pos this hδ0
    have h1 : 1 ≤ 2 * (Fintype.card ι : ℝ) / δ := by
      have hgt1 : 1 < (Fintype.card ι : ℝ) / δ := (Real.log_pos_iff hratio.le).mp hlog
      linarith [show 2 * (Fintype.card ι : ℝ) / δ = 2 * ((Fintype.card ι : ℝ) / δ) by ring]
    exact Real.log_nonneg h1
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr hab))
      fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), by
        have hle : max b 0 ^ 2 ≤ ((Nat.ceil (max b 0 ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
        calc
          b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt ((Nat.ceil (max b 0 ^ 2) : ℕ) : ℝ) := Real.sqrt_le_sqrt hle⟩
  have hε_tendsto : Tendsto ε_h atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ c_h / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt (c_h / (n : ℝ))) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa only [Real.sqrt_zero] using hcomp
  have hdenom_tendsto : Tendsto (fun n : ℕ ↦ 1 - ε_h n) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hε_tendsto
  have hterm1_tendsto :
      Tendsto (fun n : ℕ ↦ ((2 * L / 3) * u_b) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tendsto
  have hterm2_tendsto :
      Tendsto (fun n : ℕ ↦ Real.sqrt (2 * σ_sq * u_b) * ε_h n) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hε_tendsto
  have hquot_tendsto :
      Tendsto (fun n : ℕ ↦
        (C * (((2 * L / 3) * u_b) / Real.sqrt (n : ℝ) +
          Real.sqrt (2 * σ_sq * u_b) * ε_h n)) / (1 - ε_h n)) atTop (nhds 0) := by
    have hnum : Tendsto (fun n : ℕ ↦
        C * (((2 * L / 3) * u_b) / Real.sqrt (n : ℝ) +
          Real.sqrt (2 * σ_sq * u_b) * ε_h n)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using
        tendsto_const_nhds.mul (hterm1_tendsto.add hterm2_tendsto)
    have hdiv := hnum.div hdenom_tendsto one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact absurd h0 (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'))]
  refine hquot_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hε_tendsto).2 (1 : ℝ) zero_lt_one] with
    n hn hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1ε_ne : 1 - ε_h n ≠ 0 := sub_ne_zero.mpr hε1.ne'
  have hs_rel : Real.sqrt (2 * (n : ℝ) * σ_sq * u_b) / (n : ℝ) =
      Real.sqrt (2 * σ_sq / (n : ℝ) * u_b) := by
    calc
      Real.sqrt (2 * (n : ℝ) * σ_sq * u_b) / (n : ℝ)
        = Real.sqrt (2 * (n : ℝ) * σ_sq * u_b) / Real.sqrt ((n : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hn_pos.le]
      _ = Real.sqrt ((2 * (n : ℝ) * σ_sq * u_b) / (n : ℝ) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (2 * σ_sq / (n : ℝ) * u_b) := by
          congr 1; field_simp [hn_pos.ne']
  have hs_mul : Real.sqrt (2 * σ_sq / (n : ℝ) * u_b) * Real.sqrt (n : ℝ) =
      Real.sqrt (2 * σ_sq * u_b) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hn_pos.ne']
  have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt hn_pos.le).symm
  have htb_div : t_b n / (n : ℝ) =
      ((2 * L / 3) * u_b) / (n : ℝ) + Real.sqrt (2 * σ_sq / (n : ℝ) * u_b) := by
    simp only [t_b, add_div, hs_rel]
  have hinner :
      (((2 * L / 3) * u_b) / Real.sqrt (n : ℝ) +
          Real.sqrt (2 * σ_sq * u_b) * ε_h n) / (1 - ε_h n) =
        (((2 * L / 3) * u_b / (n : ℝ) + Real.sqrt (2 * σ_sq / (n : ℝ) * u_b)) / (1 - ε_h n) -
          Real.sqrt (2 * σ_sq / (n : ℝ) * u_b)) * Real.sqrt (n : ℝ) := by
    calc
      (((2 * L / 3) * u_b) / Real.sqrt (n : ℝ) +
          Real.sqrt (2 * σ_sq * u_b) * ε_h n) / (1 - ε_h n)
        = ((((2 * L / 3) * u_b / (n : ℝ)) * Real.sqrt (n : ℝ)) +
            (Real.sqrt (2 * σ_sq / (n : ℝ) * u_b) * Real.sqrt (n : ℝ)) * ε_h n) / (1 - ε_h n) := by
            rw [hs_mul]
            congr 2
            nth_rw 2 [hn_eq]
            field_simp [hsq_pos.ne']
      _ = (((2 * L / 3) * u_b / (n : ℝ) + Real.sqrt (2 * σ_sq / (n : ℝ) * u_b)) / (1 - ε_h n) -
            Real.sqrt (2 * σ_sq / (n : ℝ) * u_b)) * Real.sqrt (n : ℝ) := by
            field_simp [h1ε_ne]; ring
  dsimp only [C]
  rw [← mul_sub, htb_div, one_div, div_inv_eq_mul, mul_div_assoc, hinner]
  ring

end GOptimalConvergence

/-! ### 3. Refined Intrinsic-Dimension G-Optimal Convergence (`convergence.tex:110-123`) -/

section RefinedIntdimConvergence

/-- **Refined intrinsic-dimension randomized G-optimal design convergence
(`convergence.tex:110-123`, exact spectral-norm exponent)**:
for a G-optimal design `μ_star` with sampling covariance `V = designSampleCov x μ_star`
satisfying `0 < V.lambdaMin < ‖V‖`, replacing the ambient dimension `d` by
`d_tilde_exact = updim V + lowdim V * exp(-n * ‖V‖ * (1 - κ_V⁻¹) / 4)`, with probability at
least `1 - 2 δ`, `S_n ≻ 0` and
`f_G(S_n⁻¹) ≤ (1 + (L / d) ‖M(μ_star)⁻¹‖² (√(4 σ² log(2 d_tilde_exact / δ) / n) / (1 - ε_h)))`
times `f_{G,n}^*`. -/
theorem gOptimal_refined_intdim_convergence {κ ι Ω : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {L δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    (hV_min : 0 < (designSampleCov x μ_star).lambdaMin)
    (hV_gap : (designSampleCov x μ_star).lambdaMin < ‖designSampleCov x μ_star‖)
    (ht_lo :
      let V : Matrix ι ι ℝ := designSampleCov x μ_star
      let κ_V : ℝ := ‖V‖ / V.lambdaMin
      let d_tilde_exact : ℝ :=
        updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ_V⁻¹) / 4)
      Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) <
        Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde_exact / δ)))
    (ht_hi :
      let V : Matrix ι ι ℝ := designSampleCov x μ_star
      let κ_V : ℝ := ‖V‖ / V.lambdaMin
      let d_tilde_exact : ℝ :=
        updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ_V⁻¹) / 4)
      Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde_exact / δ)) ≤
        3 * Real.sqrt n * ‖V‖ / L)
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let S_n : Ω → Matrix ι ι ℝ := fun ω ↦ ∑ i, ProbabilityTheory.elemInfoMatrix (x (I i ω))
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let V : Matrix ι ι ℝ := designSampleCov x μ_star
    let σ_sq : ℝ := L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)
    let κ_V : ℝ := ‖V‖ / V.lambdaMin
    let d_tilde_exact : ℝ :=
      updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ_V⁻¹) / 4)
    let ε_h : ℝ :=
      Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
    1 - 2 * δ ≤ μP.real {ω | (S_n ω).PosDef ∧
      gOptimality x (S_n ω)⁻¹ ≤
        (1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 *
          (Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde_exact / δ) / (n : ℝ)) / (1 - ε_h))) *
          gOptimalSampleValue x M n} := by
  intro S_n M V σ_sq κ_V d_tilde_exact ε_h
  have hM_pos : M.PosDef := ((isGOptimalDesign_def x μ_star).mp hopt).1
  have hL : 0 < L := pos_of_norm_toLp_sq_le x μ_star hM_pos hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨_, hn_nat_pos, _⟩ := chernoff_elemInfoMatrix_bound x hM_pos hx hδ0 hlog hn hI_ind hI_law
    exact Nat.cast_pos.mpr hn_nat_pos
  obtain ⟨hY_ind, hY_meas, hY_symm, hY_mean, hY_bdd, _, hsum_sq⟩ :=
    centered_elemInfoMatrix_props x μ_star hL hx hI_ind hI_law
  have hV_le :
      (n : ℝ)⁻¹ •
        ∑ i : Fin n, ∫ ω, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M) ^ 2 ∂μP ≤ V := by
    rw [hsum_sq, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hd_pos : 0 < d_tilde_exact := by
    have hV_psd := designSampleCov_posSemidef x μ_star
    have h1 : (1 : ℝ) ≤ updim V := one_le_updim hV_psd hV_gap
    have h2 : (1 : ℝ) ≤ lowdim V := one_le_lowdim hV_psd hV_gap
    dsimp only [d_tilde_exact]
    positivity
  have hbern := bernstein_matrix_int_norm hL hY_ind hY_meas hY_symm hY_mean hY_bdd
    (designSampleCov_posSemidef x μ_star) hV_le hV_min hV_gap ht_lo ht_hi
  exact gOptimal_intdim_of_bernstein x hopt hx hδ0 hlog hn hV_min hV_gap hd_pos ht_lo
    hI_ind hI_law hbern

/-- **Refined intrinsic-dimension randomized G-optimal design convergence under `1 / 4 ≤ ‖V‖`
(`convergence.tex:110-123`, `d_tilde` specialization)**:
when `1 / 4 ≤ ‖V‖`, `d_tilde_exact ≤ d_tilde := updim V + lowdim V * exp(-n * (1 - κ_V⁻¹) / 16)`,
yielding the paper's `d_tilde` convergence bound with probability at least `1 - 2 δ`. -/
theorem gOptimal_refined_intdim_convergence_quarter {κ ι Ω : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    (x : κ → ι → ℝ) {μ_star : ProbabilityTheory.DiscreteDesign κ}
    (hopt : IsGOptimalDesign x μ_star) {L δ : ℝ}
    (hx : ∀ k : κ, ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ L)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hlog : 0 < Real.log ((Fintype.card ι : ℝ) / δ))
    {n : ℕ}
    (hn : 2 * L * ‖(designInfoMatrix x μ_star)⁻¹‖ *
      Real.log ((Fintype.card ι : ℝ) / δ) < (n : ℝ))
    (hV_min : 0 < (designSampleCov x μ_star).lambdaMin)
    (hV_gap : (designSampleCov x μ_star).lambdaMin < ‖designSampleCov x μ_star‖)
    (hV_quarter : 1 / 4 ≤ ‖designSampleCov x μ_star‖)
    (ht_lo :
      let V : Matrix ι ι ℝ := designSampleCov x μ_star
      let κ_V : ℝ := ‖V‖ / V.lambdaMin
      let d_tilde : ℝ :=
        updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ_V⁻¹) / 16)
      Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) <
        Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde / δ)))
    (ht_hi :
      let V : Matrix ι ι ℝ := designSampleCov x μ_star
      let κ_V : ℝ := ‖V‖ / V.lambdaMin
      let d_tilde : ℝ :=
        updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ_V⁻¹) / 16)
      Real.sqrt (4 * ‖V‖ * Real.log (2 * d_tilde / δ)) ≤
        3 * Real.sqrt n * ‖V‖ / L)
    {I : Fin n → Ω → κ} (hI_ind : iIndepFun I μP)
    (hI_law : ∀ i : Fin n, ProbabilityTheory.HasLaw (I i) μ_star.toMeasure μP) :
    let S_n : Ω → Matrix ι ι ℝ := fun ω ↦ ∑ i, ProbabilityTheory.elemInfoMatrix (x (I i ω))
    let M : Matrix ι ι ℝ := designInfoMatrix x μ_star
    let V : Matrix ι ι ℝ := designSampleCov x μ_star
    let σ_sq : ℝ := L ^ 2 * ∑ k : κ, μ_star k * (1 - μ_star k)
    let κ_V : ℝ := ‖V‖ / V.lambdaMin
    let d_tilde : ℝ :=
      updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ_V⁻¹) / 16)
    let ε_h : ℝ :=
      Real.sqrt (2 * L * ‖M⁻¹‖ * Real.log ((Fintype.card ι : ℝ) / δ) / (n : ℝ))
    1 - 2 * δ ≤ μP.real {ω | (S_n ω).PosDef ∧
      gOptimality x (S_n ω)⁻¹ ≤
        (1 + (L / (Fintype.card ι : ℝ)) * ‖M⁻¹‖ ^ 2 *
          (Real.sqrt (4 * σ_sq * Real.log (2 * d_tilde / δ) / (n : ℝ)) / (1 - ε_h))) *
          gOptimalSampleValue x M n} := by
  intro S_n M V σ_sq κ_V d_tilde ε_h
  have hM_pos : M.PosDef := ((isGOptimalDesign_def x μ_star).mp hopt).1
  have hL : 0 < L := pos_of_norm_toLp_sq_le x μ_star hM_pos hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨_, hn_nat_pos, _⟩ := chernoff_elemInfoMatrix_bound x hM_pos hx hδ0 hlog hn hI_ind hI_law
    exact Nat.cast_pos.mpr hn_nat_pos
  obtain ⟨hY_ind, hY_meas, hY_symm, hY_mean, hY_bdd, _, hsum_sq⟩ :=
    centered_elemInfoMatrix_props x μ_star hL hx hI_ind hI_law
  have hV_le :
      (n : ℝ)⁻¹ •
        ∑ i : Fin n, ∫ ω, (ProbabilityTheory.elemInfoMatrix (x (I i ω)) - M) ^ 2 ∂μP ≤ V := by
    rw [hsum_sq, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hd_pos : 0 < d_tilde := by
    have hV_psd := designSampleCov_posSemidef x μ_star
    have h1 : (1 : ℝ) ≤ updim V := one_le_updim hV_psd hV_gap
    have h2 : (1 : ℝ) ≤ lowdim V := one_le_lowdim hV_psd hV_gap
    dsimp only [d_tilde]
    positivity
  have hbern := bernstein_matrix_int_norm_quarter hL hY_ind hY_meas hY_symm hY_mean hY_bdd
    (designSampleCov_posSemidef x μ_star) hV_le hV_min hV_gap hV_quarter ht_lo ht_hi
  exact gOptimal_intdim_of_bernstein x hopt hx hδ0 hlog hn hV_min hV_gap hd_pos ht_lo
    hI_ind hI_law hbern

end RefinedIntdimConvergence

/-! ### 4. Non-Degenerate Intended-Domain Witness -/

section SanityWitness

/-- **Non-degenerate two-dimensional scaled-basis design witness (`convergence.tex:71-81`)**:
for `d = Fin 2`, `K = Fin 2`, `x 0 = ![1, 0]`, `x 1 = ![0, 1 / 2]`, and uniform discrete design
`μ_star` (`1 / 2, 1 / 2`), `μ_star` is G-optimal, the sampling covariance
`V = designSampleCov x μ_star = Matrix.diagonal ![1 / 4, 1 / 64]` is positive definite with
`0 < V.lambdaMin < ‖V‖`, and `gOptimalSampleValue x (designInfoMatrix x μ_star) 10 = 2 / 10`. -/
theorem two_dim_scaled_basis_design_witness :
    let x : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1, 0] else ![0, 1 / 2]
    let μ_star : ProbabilityTheory.DiscreteDesign (Fin 2) :=
      ProbabilityTheory.DiscreteDesign.mix
        (ProbabilityTheory.DiscreteDesign.dirac 0)
        (ProbabilityTheory.DiscreteDesign.dirac 1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    IsGOptimalDesign x μ_star ∧
      (designSampleCov x μ_star).PosDef ∧
      0 < (designSampleCov x μ_star).lambdaMin ∧
      (designSampleCov x μ_star).lambdaMin < ‖designSampleCov x μ_star‖ ∧
      gOptimalSampleValue x (designInfoMatrix x μ_star) 10 = 2 / 10 := by
  intro x μ_star
  have hμ0 : μ_star 0 = 1 / 2 := by simp [μ_star]; norm_num
  have hμ1 : μ_star 1 = 1 / 2 := by simp [μ_star]
  have hM_eq : designInfoMatrix x μ_star = Matrix.diagonal ![1 / 2, 1 / 8] := by
    rw [designInfoMatrix_eq_univ_sum, Fin.sum_univ_two, hμ0, hμ1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [x, ProbabilityTheory.elemInfoMatrix_apply]
  have hM_pos : (designInfoMatrix x μ_star).PosDef := by
    rw [hM_eq]
    refine Matrix.PosDef.diagonal fun j ↦ ?_
    fin_cases j <;> norm_num
  have hMinv_eq : (designInfoMatrix x μ_star)⁻¹ = Matrix.diagonal ![2, 8] := by
    rw [hM_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hG_opt : IsGOptimalDesign x μ_star := by
    have hM_info_pos : (ProbabilityTheory.infoMatrix x μ_star).PosDef := by
      rwa [← designInfoMatrix_eq_infoMatrix]
    rw [isGOptimalDesign_iff_isLocallyDOptimal x hM_pos,
      PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card x hM_info_pos]
    intro k
    rw [designInfoMatrix_eq_infoMatrix] at hMinv_eq
    rw [hMinv_eq]
    fin_cases k <;>
      norm_num [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.card_fin]
  have hV_eq : designSampleCov x μ_star = Matrix.diagonal ![1 / 4, 1 / 64] := by
    rw [designSampleCov_def, Fin.sum_univ_two, hμ0, hμ1, hM_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [x, sq, Matrix.mul_apply, Fin.sum_univ_two, ProbabilityTheory.elemInfoMatrix_apply]
  have hV_pos : (designSampleCov x μ_star).PosDef := by
    rw [hV_eq]
    refine Matrix.PosDef.diagonal fun j ↦ ?_
    fin_cases j <;> norm_num
  have hV_min : (designSampleCov x μ_star).lambdaMin = 1 / 64 := by
    rw [hV_eq]
    have hH := hV_pos.isHermitian
    rw [hV_eq] at hH
    refine le_antisymm ?_ ?_
    · have hle : (Matrix.diagonal ![(1 / 4 : ℝ), 1 / 64]).lambdaMin •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![(1 / 4 : ℝ), 1 / 64] :=
        (hH.le_lambdaMin_iff_smul_one_le _).mp le_rfl
      have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![0, 1]
      simp only [RCLike.re_to_real, star_trivial, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply_eq] at hq
      norm_num at hq
      exact hq
    · rw [hH.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
      have hsub : Matrix.diagonal ![(1 / 4 : ℝ), 1 / 64] -
          (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![(15 / 64 : ℝ), 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun j ↦ ?_
      fin_cases j <;> norm_num
  have hV_norm : ‖designSampleCov x μ_star‖ = 1 / 4 := by
    rw [hV_eq, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      intro j
      fin_cases j <;> norm_num
    · calc
        (1 / 4 : ℝ) = ‖(![(1 / 4 : ℝ), 1 / 64]) 0‖ := by norm_num
        _ ≤ ‖![(1 / 4 : ℝ), 1 / 64]‖ := norm_le_pi_norm _ 0
  have hval : gOptimalSampleValue x (designInfoMatrix x μ_star) 10 = 2 / 10 := by
    rw [gOptimalSampleValue_eq_card_div x hG_opt (by norm_num)]
    norm_num [Fintype.card_fin]
  exact ⟨hG_opt, hV_pos, by rw [hV_min]; norm_num, by rw [hV_min, hV_norm]; norm_num, hval⟩

end SanityWitness

end Papers.arxiv_2012_15726
