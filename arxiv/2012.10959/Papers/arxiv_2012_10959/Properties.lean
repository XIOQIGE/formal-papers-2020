module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2012_10959.StrongDuality

/-!
# Structural Properties and Trace-Norm Bounds of Physical Implementability

Section 3.3 (Lemma 5, Theorems 6–7, Corollary 8, Theorem 9, Figure 1) and Section 3.4 (Theorem 10)
of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`).

## Main declarations

- **Lemma 5 (Faithfulness)**: `gamma_eq_one_iff_isCPTP`, `nu_eq_zero_iff_isCPTP`.
- **Theorem 6 (Additivity under tensor product)**: `gamma_tensorMap`, `nu_tensorMap`.
- **Theorem 7 (Subadditivity under composition)**: `gamma_comp_le`, `nu_comp_le`.
- **Corollary 8 (Unitary channel invariance)**: `gamma_unitary_comp_comp_unitary`,
  `nu_unitary_comp_comp_unitary`, `gamma_unitary_comp`, `gamma_comp_unitary`, `nu_unitary_comp`,
  `nu_comp_unitary`.
- **Theorem 9 (Monotonicity under quantum superchannels)**: `supermapBlockSlice`,
  `tensorSupermapId`, `IsSuperchannel`, `IsSuperchannel.maps_isCPTP`, `IsSuperchannel.maps_isHPTP`,
  `superchannelOfPrePost`, `isSuperchannel_superchannelOfPrePost`, `gamma_superchannel_le`,
  `nu_superchannel_le`, `gamma_superchannelOfPrePost_le`, `nu_superchannelOfPrePost_le`.
- **Theorem 10 (Choi trace-norm bounds)**: `posSemidef_le_re_trace_smul_one`,
  `traceNorm_choiOp_div_card_le_gamma`, `gamma_le_traceNorm_choiOp`, `bound_traceNorm`.

## Source correspondence

-  (Section 3.3, Lemma 5): `gamma_eq_one_iff_isCPTP`,
  `nu_eq_zero_iff_isCPTP`.
- ,  (Section 3.3, Theorem 6):
  `gamma_tensorMap`, `nu_tensorMap`.
- ,
  (Section 3.3, Theorem 7): `gamma_comp_le`, `nu_comp_le`.
-  (Section 3.3, Corollary 8):
  `gamma_unitary_comp_comp_unitary`, `nu_unitary_comp_comp_unitary`.
- , ,
  (Section 3.3, Theorem 9 and Fig. 1): `tensorSupermapId`, `IsSuperchannel`,
  `superchannelOfPrePost`, `isSuperchannel_superchannelOfPrePost`, `gamma_superchannel_le`,
  `nu_superchannel_le`, `nu_superchannelOfPrePost_le`.
- ,  (Section 3.4, Theorem 10):
  `traceNorm_choiOp_div_card_le_gamma`, `gamma_le_traceNorm_choiOp`, `bound_traceNorm`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Lemma 5: Faithfulness -/

section Faithfulness

variable {A B : Type*} [Fintype A] [Fintype B]

private lemma coeff_sub_eq_one_of_isTP [Nonempty A]
    {Φ O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {η₁ η₂ : ℝ}
    (hΦ : IsTP Φ) (hO₁ : IsTP O₁) (hO₂ : IsTP O₂)
    (hdecomp : Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂) : η₁ - η₂ = 1 := by
  classical
  let a₀ : A := Classical.arbitrary A
  let E : Matrix A A ℂ := Matrix.single a₀ a₀ 1
  have hE : E.trace = 1 := Matrix.trace_single_eq_same a₀ (1 : ℂ)
  have htr := congrArg Matrix.trace (congrArg (fun L ↦ L E) hdecomp)
  rw [hΦ.apply E, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    hO₁.apply E, hO₂.apply E, hE, mul_one, mul_one] at htr
  exact Complex.ofReal_injective (by simpa using htr.symm)

/-- **Lemma 5** (`lemma:faithfulness`, exponentiated form): For any HPTP map `Φ` on a nonempty
input system, `γ(Φ) = 1` if and only if `Φ` is CPTP. -/
theorem gamma_eq_one_iff_isCPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = 1 ↔ IsCPTP Φ := by
  refine ⟨fun hγ ↦ ?_, gamma_eq_one_of_isCPTP⟩
  obtain ⟨η₁, η₂, O₁, O₂, _, _, hO₁, hO₂, hdecomp, hsum⟩ :=
    exists_optimal_two_cptp_decomp hΦ
  have hdiff : η₁ - η₂ = 1 :=
    coeff_sub_eq_one_of_isTP hΦ.isTP hO₁.isTP hO₂.isTP hdecomp
  have hη₁ : η₁ = 1 := by linarith
  have hη₂ : η₂ = 0 := by linarith
  have hΦeq : Φ = O₁ := by simp [hdecomp, hη₁, hη₂]
  exact hΦeq ▸ hO₁

/-- **Lemma 5** (`lemma:faithfulness`): For any HPTP map `Φ` on a nonempty input system,
`ν(Φ) = 0` if and only if `Φ` is CPTP. -/
theorem nu_eq_zero_iff_isCPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    nu Φ = 0 ↔ IsCPTP Φ := by
  refine ⟨fun hν ↦ ?_, nu_eq_zero_of_isCPTP⟩
  have hγ : gamma Φ = 1 := by
    rw [← two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hΦ), hν, Real.rpow_zero]
  exact (gamma_eq_one_iff_isCPTP hΦ).mp hγ

end Faithfulness

/-! ### Theorem 6: Additivity with respect to tensor product -/

section Additivity

private lemma partialTraceRight_kronecker_submatrix_prodSwap₂₃ {A₁ B₁ A₂ B₂ : Type*}
    [Fintype B₁] [Fintype B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix.partialTraceRight ((X ⊗ₖ Y).submatrix prodSwap₂₃ prodSwap₂₃) =
      Matrix.partialTraceRight X ⊗ₖ Matrix.partialTraceRight Y := by
  ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, prodSwap₂₃_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma isHermitian_kronecker_one_local {α β : Type*} [DecidableEq β]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    (H ⊗ₖ (1 : Matrix β β ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]

variable {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
  [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]

private lemma gamma_tensorMap_le [Nonempty A₁] [Nonempty A₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : IsHPTP Φ₁) (hΦ₂ : IsHPTP Φ₂) :
    gamma (tensorMap Φ₁ Φ₂) ≤ gamma Φ₁ * gamma Φ₂ := by
  have : Nonempty B₁ := nonempty_codomain_of_isTP hΦ₁.isTP
  have : Nonempty B₂ := nonempty_codomain_of_isTP hΦ₂.isTP
  obtain ⟨p₁, p₂, P₁, P₂, hP, hp_sum⟩ := exists_primal_sdp_optimal hΦ₁
  obtain ⟨q₁, q₂, Q₁, Q₂, hQ, hq_sum⟩ := exists_primal_sdp_optimal hΦ₂
  obtain ⟨hP_diff, hP_pt₁, hP_pt₂, hP₁_psd, hP₂_psd⟩ := isPrimalSDPFeasible_iff.mp hP
  obtain ⟨hQ_diff, hQ_pt₁, hQ_pt₂, hQ₁_psd, hQ₂_psd⟩ := isPrimalSDPFeasible_iff.mp hQ
  let R₁ := (P₁ ⊗ₖ Q₁ + P₂ ⊗ₖ Q₂).submatrix prodSwap₂₃ prodSwap₂₃
  let R₂ := (P₁ ⊗ₖ Q₂ + P₂ ⊗ₖ Q₁).submatrix prodSwap₂₃ prodSwap₂₃
  have hfeas : IsPrimalSDPFeasible (tensorMap Φ₁ Φ₂)
      (p₁ * q₁ + p₂ * q₂) (p₁ * q₂ + p₂ * q₁) R₁ R₂ := by
    rw [isPrimalSDPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [choiOp_tensorMap, hP_diff, hQ_diff]
      ext p q
      simp only [R₁, R₂, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply]
      ring
    · have hadd : R₁ = (P₁ ⊗ₖ Q₁).submatrix prodSwap₂₃ prodSwap₂₃ +
          (P₂ ⊗ₖ Q₂).submatrix prodSwap₂₃ prodSwap₂₃ := by ext; rfl
      rw [hadd, Matrix.partialTraceRight_add, partialTraceRight_kronecker_submatrix_prodSwap₂₃,
        partialTraceRight_kronecker_submatrix_prodSwap₂₃, hP_pt₁, hQ_pt₁, hP_pt₂, hQ_pt₂]
      ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      by_cases ha1 : a₁ = a₁' <;> by_cases ha2 : a₂ = a₂' <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, ha1, ha2]
    · have hadd : R₂ = (P₁ ⊗ₖ Q₂).submatrix prodSwap₂₃ prodSwap₂₃ +
          (P₂ ⊗ₖ Q₁).submatrix prodSwap₂₃ prodSwap₂₃ := by ext; rfl
      rw [hadd, Matrix.partialTraceRight_add, partialTraceRight_kronecker_submatrix_prodSwap₂₃,
        partialTraceRight_kronecker_submatrix_prodSwap₂₃, hP_pt₁, hQ_pt₂, hP_pt₂, hQ_pt₁]
      ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      by_cases ha1 : a₁ = a₁' <;> by_cases ha2 : a₂ = a₂' <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, ha1, ha2]
    · exact ((hP₁_psd.kronecker hQ₁_psd).add (hP₂_psd.kronecker hQ₂_psd)).submatrix prodSwap₂₃
    · exact ((hP₁_psd.kronecker hQ₂_psd).add (hP₂_psd.kronecker hQ₁_psd)).submatrix prodSwap₂₃
  calc gamma (tensorMap Φ₁ Φ₂)
      ≤ (p₁ * q₁ + p₂ * q₂) + (p₁ * q₂ + p₂ * q₁) := gamma_le_of_isPrimalSDPFeasible hfeas
    _ = (p₁ + p₂) * (q₁ + q₂) := by ring
    _ = gamma Φ₁ * gamma Φ₂ := by rw [hp_sum, hq_sum]

private lemma gamma_mul_le_gamma_tensorMap [Nonempty A₁] [Nonempty A₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : IsHPTP Φ₁) (hΦ₂ : IsHPTP Φ₂) :
    gamma Φ₁ * gamma Φ₂ ≤ gamma (tensorMap Φ₁ Φ₂) := by
  obtain ⟨M₁, N₁, K₁, hD₁, hM₁_opt⟩ := exists_dual_sdp_optimal hΦ₁
  obtain ⟨M₂, N₂, K₂, hD₂, hM₂_opt⟩ := exists_dual_sdp_optimal hΦ₂
  obtain ⟨hM₁_H, hN₁_H, hK₁_H, hN₁_tr, hK₁_tr, hMN₁, hMK₁⟩ := isDualSDPFeasible_iff.mp hD₁
  obtain ⟨hM₂_H, hN₂_H, hK₂_H, hN₂_tr, hK₂_tr, hMN₂, hMK₂⟩ := isDualSDPFeasible_iff.mp hD₂
  let M₀ : Matrix ((A₁ × B₁) × (A₂ × B₂)) ((A₁ × B₁) × (A₂ × B₂)) ℂ :=
    M₁ ⊗ₖ M₂ + (1 / 2 : ℂ) •
      (M₁ ⊗ₖ ((N₂ - K₂) ⊗ₖ (1 : Matrix B₂ B₂ ℂ)) +
        ((N₁ - K₁) ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) ⊗ₖ M₂)
  let M_t := M₀.submatrix prodSwap₂₃ prodSwap₂₃
  let N_t : Matrix (A₁ × A₂) (A₁ × A₂) ℂ := (1 / 2 : ℂ) • (N₁ ⊗ₖ N₂ + K₁ ⊗ₖ K₂)
  let K_t : Matrix (A₁ × A₂) (A₁ × A₂) ℂ := (1 / 2 : ℂ) • (N₁ ⊗ₖ K₂ + K₁ ⊗ₖ N₂)
  have hkr_herm : ∀ {X : Matrix A₁ A₁ ℂ} {Y : Matrix A₂ A₂ ℂ},
      X.IsHermitian → Y.IsHermitian → (X ⊗ₖ Y).IsHermitian := fun hX hY ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  have hN_t_H : N_t.IsHermitian := by
    have hs : N_t = ((1 / 2 : ℝ) : ℂ) • (N₁ ⊗ₖ N₂ + K₁ ⊗ₖ K₂) := by norm_num [N_t]
    rw [hs, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      ((hkr_herm hN₁_H hN₂_H).add (hkr_herm hK₁_H hK₂_H)).eq]
  have hK_t_H : K_t.IsHermitian := by
    have hs : K_t = ((1 / 2 : ℝ) : ℂ) • (N₁ ⊗ₖ K₂ + K₁ ⊗ₖ N₂) := by norm_num [K_t]
    rw [hs, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      ((hkr_herm hN₁_H hK₂_H).add (hkr_herm hK₁_H hN₂_H)).eq]
  have htr_kr : ∀ (X : Matrix A₁ A₁ ℂ) (Y : Matrix A₂ A₂ ℂ),
      (X ⊗ₖ Y).trace = X.trace * Y.trace := fun X Y ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hN_t_tr : N_t.trace = 1 := by
    simp only [N_t, Matrix.trace_smul, Matrix.trace_add, htr_kr, hN₁_tr, hN₂_tr, hK₁_tr, hK₂_tr,
      smul_eq_mul]
    norm_num
  have hK_t_tr : K_t.trace = 1 := by
    simp only [K_t, Matrix.trace_smul, Matrix.trace_add, htr_kr, hN₁_tr, hN₂_tr, hK₁_tr, hK₂_tr,
      smul_eq_mul]
    norm_num
  have h1_prod : ∀ (b₁ b₁' : B₁) (b₂ b₂' : B₂),
      (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) (b₁, b₂) (b₁', b₂') =
        (1 : Matrix B₁ B₁ ℂ) b₁ b₁' * (1 : Matrix B₂ B₂ ℂ) b₂ b₂' := fun b₁ b₁' b₂ b₂' ↦ by
    rw [← Matrix.one_kronecker_one, Matrix.kroneckerMap_apply]
  have hMN_t : (M_t + N_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ)).PosSemidef := by
    have heq : M_t + N_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) =
        (1 / 2 : ℝ) • (((M₁ + N₁ ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) ⊗ₖ
            (M₂ + N₂ ⊗ₖ (1 : Matrix B₂ B₂ ℂ)) +
          (-M₁ + K₁ ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) ⊗ₖ
            (-M₂ + K₂ ⊗ₖ (1 : Matrix B₂ B₂ ℂ))).submatrix prodSwap₂₃ prodSwap₂₃) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
      simp only [M_t, M₀, N_t, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.submatrix_apply, prodSwap₂₃_apply, Matrix.kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, h1_prod]
      push_cast
      ring
    rw [heq]
    exact (((hMN₁.kronecker hMN₂).add (hMK₁.kronecker hMK₂)).submatrix prodSwap₂₃).smul
      (by norm_num)
  have hMK_t : (-M_t + K_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ)).PosSemidef := by
    have heq : -M_t + K_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) =
        (1 / 2 : ℝ) • (((M₁ + N₁ ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) ⊗ₖ
            (-M₂ + K₂ ⊗ₖ (1 : Matrix B₂ B₂ ℂ)) +
          (-M₁ + K₁ ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) ⊗ₖ
            (M₂ + N₂ ⊗ₖ (1 : Matrix B₂ B₂ ℂ))).submatrix prodSwap₂₃ prodSwap₂₃) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
      simp only [M_t, M₀, K_t, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.submatrix_apply, prodSwap₂₃_apply, Matrix.kroneckerMap_apply,
        Complex.real_smul, smul_eq_mul, h1_prod]
      push_cast
      ring
    rw [heq]
    exact (((hMN₁.kronecker hMK₂).add (hMK₁.kronecker hMN₂)).submatrix prodSwap₂₃).smul
      (by norm_num)
  have hM_t_H : M_t.IsHermitian := by
    have hsub : M_t = (M_t + N_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ)) -
        N_t ⊗ₖ (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) := (add_sub_cancel_right _ _).symm
    rw [hsub]
    exact hMN_t.isHermitian.sub (isHermitian_kronecker_one_local hN_t_H)
  have hD_t : IsDualSDPFeasible M_t N_t K_t :=
    isDualSDPFeasible_iff.mpr ⟨hM_t_H, hN_t_H, hK_t_H, hN_t_tr, hK_t_tr, hMN_t, hMK_t⟩
  have htr_diff₁ : (((N₁ - K₁) ⊗ₖ (1 : Matrix B₁ B₁ ℂ)) * choiOp Φ₁).trace = 0 := by
    rw [trace_kronecker_one_mul_choiOp, hΦ₁.isTP.apply, Matrix.trace_transpose,
      Matrix.trace_sub, hN₁_tr, hK₁_tr, sub_self]
  have htr_diff₂ : (((N₂ - K₂) ⊗ₖ (1 : Matrix B₂ B₂ ℂ)) * choiOp Φ₂).trace = 0 := by
    rw [trace_kronecker_one_mul_choiOp, hΦ₂.isTP.apply, Matrix.trace_transpose,
      Matrix.trace_sub, hN₂_tr, hK₂_tr, sub_self]
  have htr_kr_big : ∀ (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ),
      (X ⊗ₖ Y).trace = X.trace * Y.trace := fun X Y ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hobj_c : (M_t * choiOp (tensorMap Φ₁ Φ₂)).trace =
      (M₁ * choiOp Φ₁).trace * (M₂ * choiOp Φ₂).trace := by
    rw [choiOp_tensorMap]
    have hmul : M_t * (choiOp Φ₁ ⊗ₖ choiOp Φ₂).submatrix prodSwap₂₃ prodSwap₂₃ =
        (M₀ * (choiOp Φ₁ ⊗ₖ choiOp Φ₂)).submatrix prodSwap₂₃ prodSwap₂₃ := by
      dsimp only [M_t]
      rw [← Matrix.submatrix_mul_equiv _ _ _ prodSwap₂₃]
    have htr_sub : ((M₀ * (choiOp Φ₁ ⊗ₖ choiOp Φ₂)).submatrix prodSwap₂₃ prodSwap₂₃).trace =
        (M₀ * (choiOp Φ₁ ⊗ₖ choiOp Φ₂)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp prodSwap₂₃ fun i ↦ (M₀ * (choiOp Φ₁ ⊗ₖ choiOp Φ₂)) i i
    rw [hmul, htr_sub]
    dsimp only [M₀]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_add, htr_kr_big, htr_kr_big, htr_kr_big, htr_diff₁, htr_diff₂]
    simp
  have hJ₁_H : (choiOp Φ₁).IsHermitian := (isHP_iff_choiOp_isHermitian Φ₁).mp hΦ₁.isHP
  have hJ₂_H : (choiOp Φ₂).IsHermitian := (isHP_iff_choiOp_isHermitian Φ₂).mp hΦ₂.isHP
  have hobj : (M_t * choiOp (tensorMap Φ₁ Φ₂)).trace.re = gamma Φ₁ * gamma Φ₂ := by
    have hc := hobj_c
    rw [trace_mul_eq_ofReal_re_of_isHermitian hM₁_H hJ₁_H,
      trace_mul_eq_ofReal_re_of_isHermitian hM₂_H hJ₂_H, ← Complex.ofReal_mul] at hc
    rw [hc, Complex.ofReal_re, hM₁_opt, hM₂_opt]
  rw [← hobj]
  exact dual_le_gamma (hΦ₁.tensorMap hΦ₂) hD_t

/-- **Theorem 6** (`thm:additivity`, `eq:multiplicativity`): Exponentiated physical
implementability is multiplicative under tensor products of HPTP maps:
`γ(Φ₁ ⊗ Φ₂) = γ(Φ₁) * γ(Φ₂)`. -/
theorem gamma_tensorMap [Nonempty A₁] [Nonempty A₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : IsHPTP Φ₁) (hΦ₂ : IsHPTP Φ₂) :
    gamma (tensorMap Φ₁ Φ₂) = gamma Φ₁ * gamma Φ₂ :=
  le_antisymm (gamma_tensorMap_le hΦ₁ hΦ₂) (gamma_mul_le_gamma_tensorMap hΦ₁ hΦ₂)

/-- **Theorem 6** (`thm:additivity`): Physical implementability is additive under tensor products
of HPTP maps: `ν(Φ₁ ⊗ Φ₂) = ν(Φ₁) + ν(Φ₂)`. -/
theorem nu_tensorMap [Nonempty A₁] [Nonempty A₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : IsHPTP Φ₁) (hΦ₂ : IsHPTP Φ₂) :
    nu (tensorMap Φ₁ Φ₂) = nu Φ₁ + nu Φ₂ := by
  rw [nu_def, nu_def, nu_def, gamma_tensorMap hΦ₁ hΦ₂,
    Real.logb_mul (gamma_pos_of_isHPTP hΦ₁).ne' (gamma_pos_of_isHPTP hΦ₂).ne']

end Additivity

/-! ### Theorem 7: Subadditivity with respect to composition -/

section Subadditivity

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- **Theorem 7** (`thm:composition-subadditivity`, `eq:composition-submultiplicativity-2`):
Exponentiated physical implementability is submultiplicative under composition of HPTP maps:
`γ(Φ₂ ∘ Φ₁) ≤ γ(Φ₂) * γ(Φ₁)`. -/
theorem gamma_comp_le [Nonempty A]
    {Φ₂ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ₁ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ₂ : IsHPTP Φ₂) (hΦ₁ : IsHPTP Φ₁) :
    gamma (Φ₂.comp Φ₁) ≤ gamma Φ₂ * gamma Φ₁ := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ₁.isTP
  have : Nonempty C := nonempty_codomain_of_isTP hΦ₂.isTP
  obtain ⟨p₁, p₂, P₁, P₂, hp₁, hp₂, hP₁, hP₂, hΦ₂_eq, hp_sum⟩ :=
    exists_optimal_two_cptp_decomp hΦ₂
  obtain ⟨q₁, q₂, Q₁, Q₂, hq₁, hq₂, hQ₁, hQ₂, hΦ₁_eq, hq_sum⟩ :=
    exists_optimal_two_cptp_decomp hΦ₁
  have hp_diff : p₁ - p₂ = 1 :=
    coeff_sub_eq_one_of_isTP hΦ₂.isTP hP₁.isTP hP₂.isTP hΦ₂_eq
  have hq_diff : q₁ - q₂ = 1 :=
    coeff_sub_eq_one_of_isTP hΦ₁.isTP hQ₁.isTP hQ₂.isTP hΦ₁_eq
  have hp₁_ge : 1 ≤ p₁ := by linarith
  have hq₁_ge : 1 ≤ q₁ := by linarith
  let r₁ : ℝ := p₁ * q₁ + p₂ * q₂
  let r₂ : ℝ := p₁ * q₂ + p₂ * q₁
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; nlinarith
  have hr₂_nonneg : 0 ≤ r₂ := by dsimp [r₂]; positivity
  let O₁ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
    ((p₁ * q₁ / r₁ : ℝ) : ℂ) • (P₁.comp Q₁) + ((p₂ * q₂ / r₁ : ℝ) : ℂ) • (P₂.comp Q₂)
  let O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
    if r₂ = 0 then completelyDepolarizingChannel
    else ((p₁ * q₂ / r₂ : ℝ) : ℂ) • (P₁.comp Q₂) + ((p₂ * q₁ / r₂ : ℝ) : ℂ) • (P₂.comp Q₁)
  have hO₁ : IsCPTP O₁ := by
    refine IsCPTP.convex_add (hP₁.comp hQ₁) (hP₂.comp hQ₂)
      (div_nonneg (mul_nonneg hp₁ hq₁) hr₁_pos.le)
      (div_nonneg (mul_nonneg hp₂ hq₂) hr₁_pos.le) ?_
    rw [← add_div, div_self hr₁_pos.ne']
  have hO₂ : IsCPTP O₂ := by
    by_cases hr₂0 : r₂ = 0
    · simp only [O₂, hr₂0, ↓reduceIte]
      exact isCPTP_completelyDepolarizingChannel
    · simp only [O₂, hr₂0, ↓reduceIte]
      have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nonneg (Ne.symm hr₂0)
      refine IsCPTP.convex_add (hP₁.comp hQ₂) (hP₂.comp hQ₁)
        (div_nonneg (mul_nonneg hp₁ hq₂) hr₂_pos.le)
        (div_nonneg (mul_nonneg hp₂ hq₁) hr₂_pos.le) ?_
      rw [← add_div, div_self hr₂0]
  have hr₁O₁ : (r₁ : ℂ) • O₁ =
      ((p₁ * q₁ : ℝ) : ℂ) • (P₁.comp Q₁) + ((p₂ * q₂ : ℝ) : ℂ) • (P₂.comp Q₂) := by
    dsimp only [O₁]
    rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hr₁_pos.ne', mul_div_cancel₀ _ hr₁_pos.ne']
  have hr₂O₂ : (r₂ : ℂ) • O₂ =
      ((p₁ * q₂ : ℝ) : ℂ) • (P₁.comp Q₂) + ((p₂ * q₁ : ℝ) : ℂ) • (P₂.comp Q₁) := by
    by_cases hr₂0 : r₂ = 0
    · have hpq1 : p₁ * q₂ = 0 := by nlinarith [mul_nonneg hp₁ hq₂, mul_nonneg hp₂ hq₁]
      have hpq2 : p₂ * q₁ = 0 := by nlinarith [mul_nonneg hp₁ hq₂, mul_nonneg hp₂ hq₁]
      simp [hr₂0, hpq1, hpq2]
    · simp only [O₂, hr₂0, ↓reduceIte, smul_add, smul_smul, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hr₂0]
  have hdecomp : Φ₂.comp Φ₁ = (r₁ : ℂ) • O₁ - (r₂ : ℂ) • O₂ := by
    rw [hr₁O₁, hr₂O₂, hΦ₂_eq, hΦ₁_eq]
    ext X i j
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hmem : r₁ + r₂ ∈ quasiprobCostSet (Φ₂.comp Φ₁) :=
    twoChannelCostSet_subset_quasiprobCostSet _
      (mem_twoChannelCostSet_iff.mpr ⟨r₁, r₂, O₁, O₂, hr₁_pos.le, hr₂_nonneg, hO₁, hO₂,
        hdecomp, rfl⟩)
  calc gamma (Φ₂.comp Φ₁) ≤ r₁ + r₂ := gamma_le_of_mem hmem
    _ = (p₁ + p₂) * (q₁ + q₂) := by dsimp [r₁, r₂]; ring
    _ = gamma Φ₂ * gamma Φ₁ := by rw [hp_sum, hq_sum]

/-- **Theorem 7** (`thm:composition-subadditivity`, `eq:composition-submultiplicativity`):
Physical implementability is subadditive under composition of HPTP maps:
`ν(Φ₂ ∘ Φ₁) ≤ ν(Φ₂) + ν(Φ₁)`. -/
theorem nu_comp_le [Nonempty A]
    {Φ₂ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ₁ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ₂ : IsHPTP Φ₂) (hΦ₁ : IsHPTP Φ₁) :
    nu (Φ₂.comp Φ₁) ≤ nu Φ₂ + nu Φ₁ := by
  have : Nonempty B := nonempty_codomain_of_isTP hΦ₁.isTP
  rw [nu_def, nu_def, nu_def,
    ← Real.logb_mul (gamma_pos_of_isHPTP hΦ₂).ne' (gamma_pos_of_isHPTP hΦ₁).ne']
  exact Real.logb_le_logb_of_le one_lt_two
    (gamma_pos_of_isHPTP (hΦ₂.comp hΦ₁)) (gamma_comp_le hΦ₂ hΦ₁)

end Subadditivity

/-! ### Corollary 8: Unitary channel invariance -/

section UnitaryInvariance

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private lemma nu_unitary_comp_comp_unitary_le [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (U : Matrix.unitaryGroup B ℂ) (V : Matrix.unitaryGroup A ℂ) :
    nu ((unitaryChannel U).comp (Φ.comp (unitaryChannel V))) ≤ nu Φ := by
  have hU : IsCPTP (unitaryChannel U) := isCPTP_unitaryChannel U
  have hV : IsCPTP (unitaryChannel V) := isCPTP_unitaryChannel V
  calc nu ((unitaryChannel U).comp (Φ.comp (unitaryChannel V)))
      ≤ nu (unitaryChannel U) + nu (Φ.comp (unitaryChannel V)) :=
        nu_comp_le hU.isHPTP (hΦ.comp hV.isHPTP)
    _ ≤ nu (unitaryChannel U) + (nu Φ + nu (unitaryChannel V)) := by
        linarith [nu_comp_le hΦ hV.isHPTP]
    _ = nu Φ := by rw [nu_eq_zero_of_isCPTP hU, nu_eq_zero_of_isCPTP hV]; ring

/-- **Corollary 8** (`lemma:unitary invariance`): Physical implementability is invariant under
pre- and post-processing by unitary channels: `ν(U ∘ Φ ∘ V) = ν(Φ)`. -/
theorem nu_unitary_comp_comp_unitary [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (U : Matrix.unitaryGroup B ℂ) (V : Matrix.unitaryGroup A ℂ) :
    nu ((unitaryChannel U).comp (Φ.comp (unitaryChannel V))) = nu Φ := by
  let Ψ := (unitaryChannel U).comp (Φ.comp (unitaryChannel V))
  have hΨ : IsHPTP Ψ :=
    (isCPTP_unitaryChannel U).isHPTP.comp (hΦ.comp (isCPTP_unitaryChannel V).isHPTP)
  have hinv : (unitaryChannel (star U)).comp (Ψ.comp (unitaryChannel (star V))) = Φ := by
    calc (unitaryChannel (star U)).comp (Ψ.comp (unitaryChannel (star V)))
        = ((unitaryChannel (star U)).comp (unitaryChannel U)).comp
            (Φ.comp ((unitaryChannel V).comp (unitaryChannel (star V)))) := by
          dsimp only [Ψ]; ext; rfl
      _ = LinearMap.id.comp (Φ.comp LinearMap.id) := by
          rw [unitaryChannel_star_comp, unitaryChannel_comp_star]
      _ = Φ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  refine le_antisymm (nu_unitary_comp_comp_unitary_le hΦ U V) ?_
  calc nu Φ = nu ((unitaryChannel (star U)).comp (Ψ.comp (unitaryChannel (star V)))) := by
        rw [hinv]
    _ ≤ nu Ψ := nu_unitary_comp_comp_unitary_le hΨ (star U) (star V)

/-- **Corollary 8** (`lemma:unitary invariance`, exponentiated form):
`γ(U ∘ Φ ∘ V) = γ(Φ)` for any unitary channels `U, V` and HPTP map `Φ`. -/
theorem gamma_unitary_comp_comp_unitary [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (U : Matrix.unitaryGroup B ℂ) (V : Matrix.unitaryGroup A ℂ) :
    gamma ((unitaryChannel U).comp (Φ.comp (unitaryChannel V))) = gamma Φ := by
  have hΨ : IsHPTP ((unitaryChannel U).comp (Φ.comp (unitaryChannel V))) :=
    (isCPTP_unitaryChannel U).isHPTP.comp (hΦ.comp (isCPTP_unitaryChannel V).isHPTP)
  rw [← two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hΨ),
    ← two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hΦ),
    nu_unitary_comp_comp_unitary hΦ U V]

end UnitaryInvariance

section OneSidedUnitaryInvariance

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]

/-- Left unitary invariance of `ν`: `ν(U ∘ Φ) = ν(Φ)`. -/
theorem nu_unitary_comp [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (U : Matrix.unitaryGroup B ℂ) :
    nu ((unitaryChannel U).comp Φ) = nu Φ := by
  classical
  simpa using nu_unitary_comp_comp_unitary hΦ U 1

/-- Right unitary invariance of `ν`: `ν(Φ ∘ V) = ν(Φ)`. -/
theorem nu_comp_unitary [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (V : Matrix.unitaryGroup A ℂ) :
    nu (Φ.comp (unitaryChannel V)) = nu Φ := by
  classical
  simpa using nu_unitary_comp_comp_unitary hΦ 1 V

/-- Left unitary invariance of `γ`: `γ(U ∘ Φ) = γ(Φ)`. -/
theorem gamma_unitary_comp [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (U : Matrix.unitaryGroup B ℂ) :
    gamma ((unitaryChannel U).comp Φ) = gamma Φ := by
  classical
  simpa using gamma_unitary_comp_comp_unitary hΦ U 1

/-- Right unitary invariance of `γ`: `γ(Φ ∘ V) = γ(Φ)`. -/
theorem gamma_comp_unitary [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    (V : Matrix.unitaryGroup A ℂ) :
    gamma (Φ.comp (unitaryChannel V)) = gamma Φ := by
  classical
  simpa using gamma_unitary_comp_comp_unitary hΦ 1 V

end OneSidedUnitaryInvariance

/-! ### Theorem 9: Monotonicity under quantum superchannels -/

section SuperchannelDefs

/-- The `(r₁, r₂, s₁, s₂)` block-slice of a bipartite superoperator
`Ψ : M_{A × R}(ℂ) →ₗ[ℂ] M_{B × R}(ℂ)`, mapping `M : M_A(ℂ)` to the `(s₁, s₂)` block of
`Ψ (M ⊗ₖ E_{r₁, r₂})`. -/
def supermapBlockSlice {A B R : Type*} [DecidableEq R]
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ)
    (r₁ r₂ s₁ s₂ : R) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun M := Matrix.of fun b₁ b₂ ↦ Ψ (M ⊗ₖ Matrix.single r₁ r₂ 1) (b₁, s₁) (b₂, s₂)
  map_add' M₁ M₂ := by
    ext b₁ b₂
    simp [Matrix.add_kronecker]
  map_smul' c M := by
    ext b₁ b₂
    simp [Matrix.smul_kronecker]

theorem supermapBlockSlice_def {A B R : Type*} [DecidableEq R]
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ)
    (r₁ r₂ s₁ s₂ : R) :
    ⇑(supermapBlockSlice Ψ r₁ r₂ s₁ s₂) =
      fun M ↦ Matrix.of fun b₁ b₂ ↦ Ψ (M ⊗ₖ Matrix.single r₁ r₂ 1) (b₁, s₁) (b₂, s₂) := by rfl

@[simp, grind =]
theorem supermapBlockSlice_apply {A B R : Type*} [DecidableEq R]
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ)
    (r₁ r₂ s₁ s₂ : R) (M : Matrix A A ℂ) (b₁ b₂ : B) :
    supermapBlockSlice Ψ r₁ r₂ s₁ s₂ M b₁ b₂ =
      Ψ (M ⊗ₖ Matrix.single r₁ r₂ 1) (b₁, s₁) (b₂, s₂) := by rfl

/-- Tensor extension `Θ ⊗ id_R` of a `ℂ`-linear supermap
`Θ : (M_A(ℂ) →ₗ[ℂ] M_B(ℂ)) →ₗ[ℂ] (M_C(ℂ) →ₗ[ℂ] M_D(ℂ))` with the identity supermap on a finite
reference system `R`. -/
def tensorSupermapId {A B C D : Type*}
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ))
    (R : Type*) [Fintype R] [DecidableEq R] :
    (Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ) →ₗ[ℂ]
      (Matrix (C × R) (C × R) ℂ →ₗ[ℂ] Matrix (D × R) (D × R) ℂ) where
  toFun Ψ :=
    { toFun X := Matrix.of fun p q ↦
        ∑ r₁ : R, ∑ r₂ : R,
          Θ (supermapBlockSlice Ψ r₁ r₂ p.2 q.2)
            (X.submatrix (·, r₁) (·, r₂)) p.1 q.1
      map_add' X₁ X₂ := by
        ext p q
        rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        have hblk : (X₁ + X₂).submatrix (·, r₁) (·, r₂) =
            X₁.submatrix (·, r₁) (·, r₂) + X₂.submatrix (·, r₁) (·, r₂) := rfl
        rw [hblk, map_add, Matrix.add_apply]
      map_smul' α X := by
        ext p q
        rw [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        have hblk : (α • X).submatrix (·, r₁) (·, r₂) = α • X.submatrix (·, r₁) (·, r₂) := rfl
        rw [hblk, map_smul, Matrix.smul_apply, smul_eq_mul] }
  map_add' Ψ₁ Ψ₂ := by
    ext X p q
    rw [LinearMap.add_apply, Matrix.add_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hsl : supermapBlockSlice (Ψ₁ + Ψ₂) r₁ r₂ p.2 q.2 =
        supermapBlockSlice Ψ₁ r₁ r₂ p.2 q.2 + supermapBlockSlice Ψ₂ r₁ r₂ p.2 q.2 := by
      ext M b₁ b₂; simp
    rw [hsl, map_add, LinearMap.add_apply, Matrix.add_apply]
  map_smul' α Ψ := by
    ext X p q
    rw [RingHom.id_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hsl : supermapBlockSlice (α • Ψ) r₁ r₂ p.2 q.2 =
        α • supermapBlockSlice Ψ r₁ r₂ p.2 q.2 := by
      ext M b₁ b₂; simp
    rw [hsl, map_smul, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]

theorem tensorSupermapId_def {A B C D : Type*}
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ))
    (R : Type*) [Fintype R] [DecidableEq R]
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ) :
    ⇑(tensorSupermapId Θ R Ψ) =
      fun X ↦ Matrix.of fun p q ↦
        ∑ r₁ : R, ∑ r₂ : R,
          Θ (supermapBlockSlice Ψ r₁ r₂ p.2 q.2)
            (X.submatrix (·, r₁) (·, r₂)) p.1 q.1 := by rfl

@[simp, grind =]
theorem tensorSupermapId_apply {A B C D : Type*}
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ))
    (R : Type*) [Fintype R] [DecidableEq R]
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ)
    (X : Matrix (C × R) (C × R) ℂ) (p q : D × R) :
    tensorSupermapId Θ R Ψ X p q =
      ∑ r₁ : R, ∑ r₂ : R,
        Θ (supermapBlockSlice Ψ r₁ r₂ p.2 q.2)
          (X.submatrix (·, r₁) (·, r₂)) p.1 q.1 := by rfl

/-- Canonical complete-CPTP-preservation predicate for a **quantum superchannel** (`Θ` maps
bipartite CPTP channels `M_{A × R}(ℂ) → M_{B × R}(ℂ)` to CPTP channels
`M_{C × R}(ℂ) → M_{D × R}(ℂ)` for every finite reference dimension `n`). -/
def IsSuperchannel {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)) : Prop :=
  ∀ (n : ℕ) (Ψ : Matrix (A × Fin n) (A × Fin n) ℂ →ₗ[ℂ] Matrix (B × Fin n) (B × Fin n) ℂ),
    IsCPTP Ψ → IsCPTP (tensorSupermapId Θ (Fin n) Ψ)

theorem isSuperchannel_def {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)) :
    IsSuperchannel Θ =
      ∀ (n : ℕ) (Ψ : Matrix (A × Fin n) (A × Fin n) ℂ →ₗ[ℂ] Matrix (B × Fin n) (B × Fin n) ℂ),
        IsCPTP Ψ → IsCPTP (tensorSupermapId Θ (Fin n) Ψ) := by rfl

theorem isSuperchannel_iff {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)} :
    IsSuperchannel Θ ↔
      ∀ (n : ℕ) (Ψ : Matrix (A × Fin n) (A × Fin n) ℂ →ₗ[ℂ] Matrix (B × Fin n) (B × Fin n) ℂ),
        IsCPTP Ψ → IsCPTP (tensorSupermapId Θ (Fin n) Ψ) := by rfl

/-- Pre- and post-processing quantum superchannel `Φ ↦ P_post ∘ (Φ ⊗ id_E) ∘ P_pre` with memory
system `E` (`eq:superchannel`, Figure 1 `superchannel.pdf`). -/
def superchannelOfPrePost {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ)
    (P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ) :
    (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ) where
  toFun Φ := P_post.comp ((tensorMap Φ (LinearMap.id : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)).comp P_pre)
  map_add' Φ₁ Φ₂ := by
    ext X i j
    simp [tensorMap_add_left]
  map_smul' c Φ := by
    ext X i j
    simp [tensorMap_smul_left]

theorem superchannelOfPrePost_def {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ)
    (P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ) :
    ⇑(superchannelOfPrePost P_pre P_post) =
      fun Φ ↦ P_post.comp
        ((tensorMap Φ (LinearMap.id : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)).comp P_pre) := by rfl

@[simp, grind =]
theorem superchannelOfPrePost_apply {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ)
    (P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ)
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    superchannelOfPrePost P_pre P_post Φ =
      P_post.comp
        ((tensorMap Φ (LinearMap.id : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)).comp P_pre) := by rfl

end SuperchannelDefs

section SuperchannelMonotonicity

private lemma matrix_prod_eq_sum_blocks {α R : Type*} [Fintype R] [DecidableEq R]
    (X : Matrix (α × R) (α × R) ℂ) :
    X = ∑ r₁ : R, ∑ r₂ : R,
      X.submatrix (·, r₁) (·, r₂) ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ) := by
  ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.single_apply]
  rw [Fintype.sum_eq_single s₁ fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by simp [hr₁],
    Fintype.sum_eq_single s₂ fun r₂ hr₂ ↦ by simp [hr₂]]
  simp

private lemma tensorSupermapId_tensorMap {A B C D R : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq R]
    (Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ))
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (Φ_R : Matrix R R ℂ →ₗ[ℂ] Matrix R R ℂ) :
    tensorSupermapId Θ R (tensorMap Φ Φ_R) = tensorMap (Θ Φ) Φ_R := by
  ext X ⟨d₁, s₁⟩ ⟨d₂, s₂⟩
  have hX := matrix_prod_eq_sum_blocks X
  conv_rhs => rw [hX]
  simp only [map_sum, tensorMap_kronecker, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    tensorSupermapId_apply]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hsl : supermapBlockSlice (tensorMap Φ Φ_R) r₁ r₂ s₁ s₂ =
      (Φ_R (Matrix.single r₁ r₂ 1) s₁ s₂) • Φ := by
    ext M b₁ b₂
    simp [supermapBlockSlice_apply, tensorMap_kronecker, Matrix.kroneckerMap_apply, mul_comm]
  rw [hsl, map_smul, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma trace_kronecker_one_fin1 {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    (M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- Every quantum superchannel maps CPTP maps to CPTP maps (specializing `n = 1`). -/
theorem IsSuperchannel.maps_isCPTP {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)}
    (hΘ : IsSuperchannel Θ) {O : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hO : IsCPTP O) :
    IsCPTP (Θ O) := by
  classical
  let id₁ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ := LinearMap.id
  have h1 : IsCPTP (tensorMap (Θ O) id₁) := by
    rw [← tensorSupermapId_tensorMap Θ O id₁]
    exact hΘ 1 (tensorMap O id₁) (hO.tensorMap isCPTP_id)
  refine isCPTP_iff.mpr ⟨(isCP_iff_choiOp_posSemidef (Θ O)).mpr ?_, isTP_iff.mpr fun X ↦ ?_⟩
  · have hsub : choiOp (Θ O) = (choiOp (tensorMap (Θ O) id₁)).submatrix
        (fun cd : C × D ↦ ((cd.1, (0 : Fin 1)), (cd.2, (0 : Fin 1))))
        (fun cd : C × D ↦ ((cd.1, (0 : Fin 1)), (cd.2, (0 : Fin 1)))) := by
      ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
      simp [id₁, choiOp_tensorMap, Matrix.kroneckerMap_apply]
    rw [hsub]
    exact ((isCP_iff_choiOp_posSemidef _).mp h1.isCP).submatrix _
  · have htr1 := h1.isTP.apply (X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))
    simpa [id₁, tensorMap_kronecker, trace_kronecker_one_fin1] using htr1

/-- Every quantum superchannel preserves the class of HPTP maps (when `A` is nonempty). -/
theorem IsSuperchannel.maps_isHPTP {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A]
    {Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)}
    (hΘ : IsSuperchannel Θ) {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    IsHPTP (Θ Φ) := by
  obtain ⟨η₁, η₂, O₁, O₂, _, _, hO₁, hO₂, hdecomp⟩ := exists_two_cptp_decomp_of_isHPTP hΦ
  have hdiff : η₁ - η₂ = 1 :=
    coeff_sub_eq_one_of_isTP hΦ.isTP hO₁.isTP hO₂.isTP hdecomp
  have hΘO₁ : IsCPTP (Θ O₁) := hΘ.maps_isCPTP hO₁
  have hΘO₂ : IsCPTP (Θ O₂) := hΘ.maps_isCPTP hO₂
  have hΘ_eq : Θ Φ = (η₁ : ℂ) • Θ O₁ - (η₂ : ℂ) • Θ O₂ := by
    rw [hdecomp, map_sub, map_smul, map_smul]
  rw [hΘ_eq]
  refine isHPTP_iff.mpr
    ⟨(hΘO₁.isHPTP.isHP.smul_real η₁).sub (hΘO₂.isHPTP.isHP.smul_real η₂),
      isTP_iff.mpr fun X ↦ ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hΘO₁.isTP.apply X, hΘO₂.isTP.apply X, ← sub_mul, ← Complex.ofReal_sub, hdiff,
    Complex.ofReal_one, one_mul]

private def reindexLinearMap {X Y : Type*} (σ : X ≃ Y) :
    Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun M := M.submatrix σ.symm σ.symm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma isCPTP_reindexLinearMap {X Y : Type*} [Fintype X] [Fintype Y] (σ : X ≃ Y) :
    IsCPTP (reindexLinearMap σ) := by
  classical
  let P : Matrix Y X ℂ := Matrix.of fun y x ↦ if σ x = y then 1 else 0
  refine isCPTP_iff.mpr ⟨isCP_of_eq_sum_mul_conjTranspose (ι := Unit) (fun _ ↦ P) fun ρ ↦ ?_,
    isTP_iff.mpr fun ρ ↦ ?_⟩
  · ext y₁ y₂
    simp only [reindexLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Fintype.sum_eq_single (σ.symm y₂) fun x₂ hx₂ ↦ by
      have hne : σ x₂ ≠ y₂ := fun h ↦ hx₂ (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]]
    rw [Fintype.sum_eq_single (σ.symm y₁) fun x₁ hx₁ ↦ by
      have hne : σ x₁ ≠ y₁ := fun h ↦ hx₁ (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]]
    simp
  · simp only [reindexLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp σ.symm fun x ↦ ρ x x

private def prodAssocSwapER {α E R : Type*} : (α × E) × R ≃ (α × R) × E where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tensorSupermapId_superchannelOfPrePost
    {A B C D E R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq R]
    (P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ)
    (P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ)
    (Ψ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] Matrix (B × R) (B × R) ℂ) :
    tensorSupermapId (superchannelOfPrePost P_pre P_post) R Ψ =
      (tensorMap P_post (LinearMap.id : Matrix R R ℂ →ₗ[ℂ] Matrix R R ℂ)) ∘ₗ
      (reindexLinearMap prodAssocSwapER.symm) ∘ₗ
      (tensorMap Ψ (LinearMap.id : Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ)) ∘ₗ
      (reindexLinearMap prodAssocSwapER) ∘ₗ
      (tensorMap P_pre (LinearMap.id : Matrix R R ℂ →ₗ[ℂ] Matrix R R ℂ)) := by
  ext X ⟨d₁, s₁⟩ ⟨d₂, s₂⟩
  rw [matrix_prod_eq_sum_blocks X]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  let M_C : Matrix C C ℂ := X.submatrix (·, r₁) (·, r₂)
  change tensorSupermapId (superchannelOfPrePost P_pre P_post) R Ψ
      (M_C ⊗ₖ Matrix.single r₁ r₂ 1) (d₁, s₁) (d₂, s₂) = _
  rw [tensorSupermapId_apply]
  have hlhs : (∑ x₁ : R, ∑ x₂ : R,
      superchannelOfPrePost P_pre P_post (supermapBlockSlice Ψ x₁ x₂ s₁ s₂)
        ((M_C ⊗ₖ Matrix.single r₁ r₂ 1).submatrix (·, x₁) (·, x₂)) d₁ d₂) =
      superchannelOfPrePost P_pre P_post (supermapBlockSlice Ψ r₁ r₂ s₁ s₂) M_C d₁ d₂ := by
    rw [Fintype.sum_eq_single r₁ fun x₁ hx₁ ↦ Finset.sum_eq_zero fun x₂ _ ↦ ?_,
      Fintype.sum_eq_single r₂ fun x₂ hx₂ ↦ ?_]
    · have hsame : (M_C ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)).submatrix (·, r₁) (·, r₂) = M_C := by
        ext c₁ c₂; simp [Matrix.kroneckerMap_apply]
      rw [hsame]
    · have hzero : (M_C ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)).submatrix (·, r₁) (·, x₂) = 0 := by
        ext c₁ c₂; simp [Matrix.kroneckerMap_apply, hx₂.symm]
      rw [hzero]; simp
    · have hzero : (M_C ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)).submatrix (·, x₁) (·, x₂) = 0 := by
        ext c₁ c₂; simp [Matrix.kroneckerMap_apply, hx₁.symm]
      rw [hzero]; simp
  rw [hlhs]
  simp only [LinearMap.comp_apply, tensorMap_kronecker, LinearMap.id_apply]
  have hpre_blocks := matrix_prod_eq_sum_blocks (P_pre M_C)
  have hstep1 : reindexLinearMap prodAssocSwapER (P_pre M_C ⊗ₖ Matrix.single r₁ r₂ 1) =
      ∑ e₁ : E, ∑ e₂ : E,
        ((P_pre M_C).submatrix (·, e₁) (·, e₂) ⊗ₖ Matrix.single r₁ r₂ 1) ⊗ₖ
          Matrix.single e₁ e₂ 1 := by
    conv_lhs => rw [hpre_blocks]
    ext ⟨⟨a₁, x₁⟩, y₁⟩ ⟨⟨a₂, x₂⟩, y₂⟩
    simp only [reindexLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      prodAssocSwapER, Equiv.coe_fn_symm_mk, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ mul_right_comm _ _ _
  rw [hstep1]
  simp only [map_sum, tensorMap_kronecker, LinearMap.id_apply]
  have hstep2 : ∀ (e₁ e₂ : E),
      reindexLinearMap prodAssocSwapER.symm
        (Ψ ((P_pre M_C).submatrix (·, e₁) (·, e₂) ⊗ₖ Matrix.single r₁ r₂ 1) ⊗ₖ
          Matrix.single e₁ e₂ 1) =
      ∑ u₁ : R, ∑ u₂ : R,
        (supermapBlockSlice Ψ r₁ r₂ u₁ u₂
            ((P_pre M_C).submatrix (·, e₁) (·, e₂)) ⊗ₖ Matrix.single e₁ e₂ 1) ⊗ₖ
          Matrix.single u₁ u₂ 1 := fun e₁ e₂ ↦ by
    conv_lhs =>
      rw [matrix_prod_eq_sum_blocks
        (Ψ ((P_pre M_C).submatrix (·, e₁) (·, e₂) ⊗ₖ Matrix.single r₁ r₂ 1))]
    ext ⟨⟨b₁, y₁⟩, x₁⟩ ⟨⟨b₂, y₂⟩, x₂⟩
    simp only [reindexLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      prodAssocSwapER, Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, supermapBlockSlice_apply]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ mul_right_comm _ _ _
  simp_rw [hstep2, map_sum, tensorMap_kronecker, LinearMap.id_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]
  have hcollapse : ∀ (e₁ e₂ : E),
      (∑ u₁ : R, ∑ u₂ : R,
        P_post (supermapBlockSlice Ψ r₁ r₂ u₁ u₂
            ((P_pre M_C).submatrix (·, e₁) (·, e₂)) ⊗ₖ Matrix.single e₁ e₂ 1)
          d₁ d₂ * Matrix.single u₁ u₂ (1 : ℂ) s₁ s₂) =
      P_post (supermapBlockSlice Ψ r₁ r₂ s₁ s₂
          ((P_pre M_C).submatrix (·, e₁) (·, e₂)) ⊗ₖ Matrix.single e₁ e₂ 1)
        d₁ d₂ := fun e₁ e₂ ↦ by
    rw [Fintype.sum_eq_single s₁ fun u₁ hu₁ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by simp [hu₁],
      Fintype.sum_eq_single s₂ fun u₂ hu₂ ↦ by simp [hu₂]]
    simp
  simp_rw [hcollapse]
  simp only [superchannelOfPrePost_apply, LinearMap.comp_apply]
  conv_lhs => rw [hpre_blocks]
  simp [map_sum, tensorMap_kronecker, Matrix.sum_apply]

/-- Pre- and post-processing `Φ ↦ P_post ∘ (Φ ⊗ id_E) ∘ P_pre` with CPTP maps `P_pre` and `P_post`
defines a valid quantum superchannel (`eq:superchannel`, Figure 1). -/
theorem isSuperchannel_superchannelOfPrePost {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ}
    {P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hpre : IsCPTP P_pre) (hpost : IsCPTP P_post) :
    IsSuperchannel (superchannelOfPrePost P_pre P_post) := by
  classical
  intro n Ψ hΨ
  rw [tensorSupermapId_superchannelOfPrePost]
  exact (hpost.tensorMap isCPTP_id).comp
    ((isCPTP_reindexLinearMap _).comp
      ((hΨ.tensorMap isCPTP_id).comp
        ((isCPTP_reindexLinearMap _).comp (hpre.tensorMap isCPTP_id))))

/-- **Theorem 9** (`thm:Monotonicity`, exponentiated form): Every quantum superchannel `Θ`
satisfies `γ(Θ(Φ)) ≤ γ(Φ)` for every HPTP map `Φ`. -/
theorem gamma_superchannel_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)}
    (hΦ : IsHPTP Φ) (hΘ : IsSuperchannel Θ) :
    gamma (Θ Φ) ≤ gamma Φ := by
  obtain ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, hsum⟩ :=
    exists_optimal_two_cptp_decomp hΦ
  have hΘ_eq : Θ Φ = (η₁ : ℂ) • Θ O₁ - (η₂ : ℂ) • Θ O₂ := by
    rw [hdecomp, map_sub, map_smul, map_smul]
  have hmem : η₁ + η₂ ∈ quasiprobCostSet (Θ Φ) :=
    twoChannelCostSet_subset_quasiprobCostSet _
      (mem_twoChannelCostSet_iff.mpr
        ⟨η₁, η₂, Θ O₁, Θ O₂, hη₁, hη₂, hΘ.maps_isCPTP hO₁, hΘ.maps_isCPTP hO₂, hΘ_eq, rfl⟩)
  exact hsum ▸ gamma_le_of_mem hmem

/-- **Theorem 9** (`thm:Monotonicity`): Monotonicity of physical implementability under any
quantum superchannel `Θ`: `ν(Θ(Φ)) ≤ ν(Φ)`. -/
theorem nu_superchannel_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {Θ : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) →ₗ[ℂ] (Matrix C C ℂ →ₗ[ℂ] Matrix D D ℂ)}
    (hΦ : IsHPTP Φ) (hΘ : IsSuperchannel Θ) :
    nu (Θ Φ) ≤ nu Φ := by
  by_cases hC : Nonempty C
  · rw [nu_def, nu_def]
    exact Real.logb_le_logb_of_le one_lt_two
      (gamma_pos_of_isHPTP (hΘ.maps_isHPTP hΦ)) (gamma_superchannel_le hΦ hΘ)
  · have : IsEmpty C := not_nonempty_iff.mp hC
    have h0mem : (0 : ℝ) ∈ quasiprobCostSet (Θ Φ) := by
      refine mem_quasiprobCostSet_iff.mpr ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_,
        by simp⟩
      ext X d₁ d₂
      have hX : X = 0 := by ext c; exact isEmptyElim c
      simp [hX]
    have hγ0 : gamma (Θ Φ) = 0 := le_antisymm (gamma_le_of_mem h0mem) (gamma_nonneg _)
    rw [nu_def, hγ0, Real.logb_zero]
    exact nu_nonneg_of_isHPTP hΦ

/-- Exponentiated monotonicity directly on a pre/post-processing superchannel
`superchannelOfPrePost P_pre P_post` (`eq:superchannel`, Figure 1). -/
theorem gamma_superchannelOfPrePost_le {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ}
    {P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hΦ : IsHPTP Φ) (hpre : IsCPTP P_pre) (hpost : IsCPTP P_post) :
    gamma (superchannelOfPrePost P_pre P_post Φ) ≤ gamma Φ :=
  gamma_superchannel_le hΦ (isSuperchannel_superchannelOfPrePost hpre hpost)

/-- **Theorem 9** (`thm:Monotonicity`, `eq:superchannel`, Figure 1): Monotonicity of `ν` directly
on a pre/post-processing superchannel `superchannelOfPrePost P_pre P_post`. -/
theorem nu_superchannelOfPrePost_le {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {P_pre : Matrix C C ℂ →ₗ[ℂ] Matrix (A × E) (A × E) ℂ}
    {P_post : Matrix (B × E) (B × E) ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hΦ : IsHPTP Φ) (hpre : IsCPTP P_pre) (hpost : IsCPTP P_post) :
    nu (superchannelOfPrePost P_pre P_post Φ) ≤ nu Φ :=
  nu_superchannel_le hΦ (isSuperchannel_superchannelOfPrePost hpre hpost)

end SuperchannelMonotonicity

/-! ### Theorem 10: Trace-norm bounds -/

section TraceNormBounds

/-- Every positive semidefinite complex matrix `X` is bounded above in the Löwner order by
`(Re Tr X) • I`. -/
theorem posSemidef_le_re_trace_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    ((X.trace.re : ℂ) • (1 : Matrix n n ℂ) - X).PosSemidef := by
  let hXH := hX.isHermitian
  let U : Matrix n n ℂ := hXH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hXH.eigenvectorUnitary.2
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hXH.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hXH.spectral_theorem
  let d : n → ℂ := fun i ↦ ((X.trace.re - hXH.eigenvalues i : ℝ) : ℂ)
  have hdiag : (X.trace.re : ℂ) • (1 : Matrix n n ℂ) - X = U * Matrix.diagonal d * Uᴴ := by
    calc (X.trace.re : ℂ) • (1 : Matrix n n ℂ) - X
        = U * ((X.trace.re : ℂ) • (1 : Matrix n n ℂ)) * Uᴴ -
            U * Matrix.diagonal (RCLike.ofReal ∘ hXH.eigenvalues) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU, ← hspec]
      _ = U * (((X.trace.re : ℂ) • (1 : Matrix n n ℂ)) -
            Matrix.diagonal (RCLike.ofReal ∘ hXH.eigenvalues)) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [d]
          · simp [d, hij]
  have htr_sum : X.trace.re = ∑ j : n, hXH.eigenvalues j := by
    rw [hXH.trace_eq_sum_eigenvalues]
    simp
  have hd_nonneg : ∀ i : n, 0 ≤ d i := fun i ↦ by
    have hle : hXH.eigenvalues i ≤ X.trace.re := by
      rw [htr_sum]
      exact Finset.single_le_sum (fun j _ ↦ hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hle)
  rw [hdiag]
  exact (Matrix.PosSemidef.diagonal hd_nonneg).mul_mul_conjTranspose_same U

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [DecidableEq A]

/-- **Theorem 10** (`thm:boundtracenorm`, `eq:boundtracenorm`, lower bound):
`‖J_Φ‖₁ / d_A ≤ γ(Φ)` for every HPTP map `Φ`. -/
theorem traceNorm_choiOp_div_card_le_gamma
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (choiOp Φ).traceNorm / (Fintype.card A : ℝ) ≤ gamma Φ := by
  obtain ⟨p₁, p₂, J₁, J₂, hP, hsum⟩ := exists_primal_sdp_optimal hΦ
  obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hP
  have hd_pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr₁ : J₁.traceNorm = p₁ * (Fintype.card A : ℝ) := by
    rw [hJ₁.traceNorm_eq_re_trace, RCLike.re_eq_complex_re, ← Matrix.trace_partialTraceRight,
      hpt₁, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr₂ : J₂.traceNorm = p₂ * (Fintype.card A : ℝ) := by
    rw [hJ₂.traceNorm_eq_re_trace, RCLike.re_eq_complex_re, ← Matrix.trace_partialTraceRight,
      hpt₂, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have htn : (choiOp Φ).traceNorm ≤ gamma Φ * (Fintype.card A : ℝ) := by
    calc (choiOp Φ).traceNorm = (J₁ + -J₂).traceNorm := by rw [hdiff, sub_eq_add_neg]
      _ ≤ J₁.traceNorm + (-J₂).traceNorm := Matrix.traceNorm_add_le J₁ (-J₂)
      _ = J₁.traceNorm + J₂.traceNorm := by rw [Matrix.traceNorm_neg]
      _ = (p₁ + p₂) * (Fintype.card A : ℝ) := by rw [htr₁, htr₂]; ring
      _ = gamma Φ * (Fintype.card A : ℝ) := by rw [hsum]
  exact (div_le_iff₀ hd_pos).mpr htn

/-- **Theorem 10** (`thm:boundtracenorm`, `eq:boundtracenorm`, upper bound):
`γ(Φ) ≤ ‖J_Φ‖₁` for every HPTP map `Φ`. -/
theorem gamma_le_traceNorm_choiOp
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ ≤ (choiOp Φ).traceNorm := by
  classical
  have hJH : (choiOp Φ).IsHermitian := (isHP_iff_choiOp_isHermitian Φ).mp hΦ.isHP
  let U : Matrix (A × B) (A × B) ℂ := hJH.eigenvectorUnitary
  have hUU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hJH.eigenvectorUnitary.2
  have hspec : choiOp Φ = U * Matrix.diagonal (RCLike.ofReal ∘ hJH.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hJH.spectral_theorem
  let dPos : A × B → ℝ := fun i ↦ max (hJH.eigenvalues i) 0
  let dNeg : A × B → ℝ := fun i ↦ max (-hJH.eigenvalues i) 0
  let JPos : Matrix (A × B) (A × B) ℂ := U * Matrix.diagonal (fun i ↦ (dPos i : ℂ)) * Uᴴ
  let JNeg : Matrix (A × B) (A × B) ℂ := U * Matrix.diagonal (fun i ↦ (dNeg i : ℂ)) * Uᴴ
  have hJPos_psd : JPos.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (le_max_right _ _))
      |>.mul_mul_conjTranspose_same U
  have hJNeg_psd : JNeg.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (le_max_right _ _))
      |>.mul_mul_conjTranspose_same U
  have hdiff : choiOp Φ = JPos - JNeg := by
    rw [hspec]
    dsimp only [JPos, JNeg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.sub_apply]
      change ((hJH.eigenvalues i : ℝ) : ℂ) = ((dPos i : ℝ) : ℂ) - ((dNeg i : ℝ) : ℂ)
      rw [← Complex.ofReal_sub]
      congr 1
      dsimp only [dPos, dNeg]
      rcases le_total 0 (hJH.eigenvalues i) with hle | hle
      · rw [max_eq_left hle, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hle, max_eq_left (by linarith), zero_sub, neg_neg]
    · simp [hij]
  let η₁ : ℝ := JPos.trace.re
  let η₂ : ℝ := JNeg.trace.re
  have hle₁ : ((η₁ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight JPos).PosSemidef := by
    have htr : (Matrix.partialTraceRight JPos).trace.re = η₁ := by
      rw [Matrix.trace_partialTraceRight]
    rw [← htr]
    exact posSemidef_le_re_trace_smul_one hJPos_psd.partialTraceRight
  have hle₂ : ((η₂ : ℂ) • (1 : Matrix A A ℂ) - Matrix.partialTraceRight JNeg).PosSemidef := by
    have htr : (Matrix.partialTraceRight JNeg).trace.re = η₂ := by
      rw [Matrix.trace_partialTraceRight]
    rw [← htr]
    exact posSemidef_le_re_trace_smul_one hJNeg_psd.partialTraceRight
  have hfeas : IsCPTNPrimalSDPFeasible Φ η₁ η₂ JPos JNeg :=
    isCPTNPrimalSDPFeasible_iff.mpr ⟨hdiff, hle₁, hle₂, hJPos_psd, hJNeg_psd⟩
  have htr_diag : ∀ (d : A × B → ℝ),
      (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ).trace.re = ∑ i, d i := fun d ↦ by
    rw [Matrix.trace_mul_cycle, hUU_left, Matrix.one_mul, Matrix.trace_diagonal,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum_tn : η₁ + η₂ = (choiOp Φ).traceNorm := by
    dsimp only [η₁, η₂, JPos, JNeg]
    rw [htr_diag dPos, htr_diag dNeg, ← Finset.sum_add_distrib,
      hJH.traceNorm_eq_sum_abs_eigenvalues]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [dPos, dNeg]
    rcases le_total 0 (hJH.eigenvalues i) with hle | hle
    · rw [max_eq_left hle, max_eq_right (by linarith), add_zero, abs_of_nonneg hle]
    · rw [max_eq_right hle, max_eq_left (by linarith), zero_add, abs_of_nonpos hle]
  exact hsum_tn ▸ gamma_le_of_isCPTNPrimalSDPFeasible hΦ hfeas

/-- **Theorem 10** (`thm:boundtracenorm`, `eq:boundtracenorm`): Lower and upper Choi trace-norm
bounds on physical implementability: `‖J_Φ‖₁ / d_A ≤ 2^{ν(Φ)} ≤ ‖J_Φ‖₁`. -/
theorem bound_traceNorm
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (choiOp Φ).traceNorm / (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ nu Φ ∧
      (2 : ℝ) ^ nu Φ ≤ (choiOp Φ).traceNorm := by
  rw [two_rpow_nu_eq_gamma (gamma_pos_of_isHPTP hΦ)]
  exact ⟨traceNorm_choiOp_div_card_le_gamma hΦ, gamma_le_traceNorm_choiOp hΦ⟩

end TraceNormBounds

end Papers.arxiv_2012_10959
