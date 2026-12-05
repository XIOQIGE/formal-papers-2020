module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.ErrorRepStdSecond
public import Papers.arxiv_2012_13105.ErrorRepGenSecond
public import Papers.arxiv_2012_13105.VectorNormLocalFirst

/-!
# Second-Order and Combined Uniform Local Vector-Norm Error Bounds

Formalization of the second-order and combined parts of Section 5.2
(, `main.tex:813-833`) of Dong An, Di Fang,
and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector norm scaling*
(`arXiv:2012.13105v1`).

By applying the exponential-product exchange bounds (`VectorNormLocalFirst`, `VectorNormBounds`) to
the exact second-order generalized and expanded standard Trotter error kernels
(`ErrorRepGenSecond`, `ErrorRepStdSecond`), we establish uniform local `O(h³)` vector-norm error
bounds whose preconstants depend only on `(M₀, M₁, M₂, C₁, C₂, B₂)`, and bundle all four local
vector-norm estimates into a single master uniform theorem `vector_norm_local_error_uniform`.

## Main declarations

- **Second-order uniform local vector-norm error bounds
  (, Parts 3–4)**:
  `vector_norm_local_error_uniform_gen2`, `vector_norm_local_error_uniform_std2`.
- **Combined master uniform local vector-norm error bound**:
  `vector_norm_local_error_uniform`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 5.2
  (, `main.tex:813-833`):
  - Second-order standard Trotter local bound: `vector_norm_local_error_uniform_std2`.
  - Second-order generalized Trotter local bound: `vector_norm_local_error_uniform_gen2`.
  - Bundled four-scheme uniform local bound: `vector_norm_local_error_uniform`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Kernel Estimates for Second-Order Schemes -/

section SecondOrderKernels

private lemma norm_I_mul_ofReal (r : ℝ) : ‖Complex.I * (r : ℂ)‖ = |r| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma norm_errorKernelGen2_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {M₀ M₁ C₁ C₂ B₂ h s : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (hh_small : h * M₀ * (C₁ + B₂) ≤ 1 / 2)
    (hf₀ : ∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hs : s ∈ Set.Icc 0 h) (v : E) :
    ‖errorKernelGen2 f₁ f₂ H₁ H₂ s
      (expProdOp H₁ H₂ 2 ![false, true]
        ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] 1 v)‖ ≤
      (5 * M₀ * M₁ + 4 * M₀ ^ 3) * vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) * h ^ 2 := by
  set w := expProdOp H₁ H₂ 2 ![false, true]
    ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] 1 v
  set Q := vectorNormExchangeBound C₁ C₂ B₂
  set S := ‖H₁ v‖ + ‖v‖
  have hC₁ := hcomm.hC₁_nonneg
  have hC₂ := hcomm.hC₂_nonneg
  have hB₂ : 0 ≤ B₂ := (norm_nonneg H₂).trans hH₂_le
  have hQ : 0 ≤ Q := (vectorNormExchangeBound_pos hC₁ hC₂ hB₂).le
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hh : 0 ≤ h := hs.1.trans hs.2
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hdf1_c := hf₁.continuous_deriv le_rfl
  have hdf2_c := hf₂.continuous_deriv le_rfl
  have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
    linarith [hf₀ t ht, abs_nonneg (f₂ t)]
  have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
    linarith [hf₀ t ht, abs_nonneg (f₁ t)]
  have hg1_c := continuous_integral_half_to_self hf1_c
  have hg2_c := continuous_integral_zero_to_self hf2_c
  have hst_le : ∀ τ ∈ Set.Icc 0 s, |s - τ| ≤ h := fun τ hτ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1, hs.2]
  have hξ_outer : ∀ k : Fin 2, (C₁ + ‖H₂‖) *
      |(![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] : Fin 2 → ℝ) k| ≤
        1 / 2 := by
    intro k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_neg]
      refine mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (abs_nonneg _) ?_
      have hi := abs_integral_le_mul hs.1 fun u hu ↦ hf2_le u ⟨hu.1, hu.2.trans hs.2⟩
      nlinarith [hs.2]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg]
      refine mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (abs_nonneg _) ?_
      have hi := abs_integral_le_mul (by linarith [hs.1] : (0 : ℝ) ≤ s / 2) fun u hu ↦
        hf1_le u ⟨hu.1, by linarith [hu.2, hs.2]⟩
      nlinarith [hs.1, hs.2]
  have hξ_g1 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |-(∫ u in (τ / 2)..τ, f₁ u)| ≤ 1 / 2 :=
    fun τ hτ ↦ by
      rw [abs_neg]
      refine mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (abs_nonneg _) ?_
      have hi := abs_integral_le_mul (by linarith [hτ.1] : τ / 2 ≤ τ) fun u hu ↦
        hf1_le u ⟨by linarith [hu.1, hτ.1], hu.2.trans (hτ.2.trans hs.2)⟩
      nlinarith [hτ.1, hτ.2, hs.2]
  have hξ_g2 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |∫ u in (0 : ℝ)..τ, f₂ u| ≤ 1 / 2 :=
    fun τ hτ ↦ by
      refine mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (abs_nonneg _) ?_
      have hi := abs_integral_le_mul hτ.1 fun u hu ↦ hf2_le u ⟨hu.1, hu.2.trans (hτ.2.trans hs.2)⟩
      nlinarith [hτ.2, hs.2]
  have hcomm_w : ‖ad H₁ H₂ w‖ ≤ Q * S :=
    norm_comm_expProd_le hcomm hH₂ hB₂ (by decide) _ _ hξ_outer v
  have hcomm_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((-(∫ u in (τ / 2)..τ, f₁ u) : ℝ) : ℂ)) • H₁) w)‖ ≤
        Q * S := fun τ hτ ↦ by
    have heq := expProdOp_cons H₁ H₂ 2 true ![false, true] (-(∫ u in (τ / 2)..τ, f₁ u))
      ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] v
    simp only [↓reduceIte] at heq; rw [heq]
    exact norm_comm_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g1 τ hτ) hξ_outer) v
  have hcomm_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) w)‖ ≤
        Q * S := fun τ hτ ↦ by
    have heq := expProdOp_cons H₁ H₂ 2 false ![false, true] (∫ u in (0 : ℝ)..τ, f₂ u)
      ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] v
    simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
    exact norm_comm_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g2 τ hτ) hξ_outer) v
  have hlap2_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((-(∫ u in (τ / 2)..τ, f₁ u) : ℝ) : ℂ)) • H₁) w)‖ ≤
        Q * S := fun τ hτ ↦ by
    have heq := expProdOp_cons H₁ H₂ 2 true ![false, true] (-(∫ u in (τ / 2)..τ, f₁ u))
      ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] v
    simp only [↓reduceIte] at heq; rw [heq]
    exact norm_comm2_lap_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g1 τ hτ) hξ_outer) v
  have hpot2_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₂ (ad H₂ H₁)
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) w)‖ ≤
        Q * S := fun τ hτ ↦ by
    have heq := expProdOp_cons H₁ H₂ 2 false ![false, true] (∫ u in (0 : ℝ)..τ, f₂ u)
      ![-(∫ u in (0 : ℝ)..s, f₂ u), -(∫ u in (0 : ℝ)..(s / 2), f₁ u)] v
    simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
    exact norm_comm2_pot_expProd_le hcomm hH₂ hH₂_le le_rfl _ _ (Fin.cases (hξ_g2 τ hτ) hξ_outer) v
  have hf1_half : |(1 / 2 : ℝ) * f₁ (s / 2)| ≤ M₀ := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [hf1_le (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hT1 : ‖(-(((s / 2) * f₁ 0 * (∫ τ in (0 : ℝ)..s, deriv f₂ τ) : ℝ) : ℂ) • ad H₁ H₂) w‖ ≤
      M₀ * M₁ * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_neg, norm_ofReal_eq_abs, abs_mul, abs_mul]
    have h1 : |s / 2| ≤ h := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1, hs.2]
    have h3 : |∫ τ in (0 : ℝ)..s, deriv f₂ τ| ≤ M₁ * h := by
      have hi := abs_integral_le_mul hs.1 fun τ hτ ↦ (hf₁' τ ⟨hτ.1, hτ.2.trans hs.2⟩).2
      nlinarith [hs.2]
    have hsc := mul_le_mul (mul_le_mul h1 (hf1_le 0 ⟨le_rfl, hh⟩) (abs_nonneg _) hh) h3
      (abs_nonneg _) (by positivity)
    exact (mul_le_mul hsc hcomm_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT2 : ‖((((s / 4) * f₂ 0 * (∫ τ in (0 : ℝ)..s, deriv f₁ (τ / 2)) : ℝ) : ℂ) • ad H₁ H₂) w‖ ≤
      M₀ * M₁ * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_ofReal_eq_abs, abs_mul, abs_mul]
    have h1 : |s / 4| ≤ h := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1, hs.2]
    have h3 : |∫ τ in (0 : ℝ)..s, deriv f₁ (τ / 2)| ≤ M₁ * h := by
      have hi := abs_integral_le_mul hs.1 fun τ hτ ↦
        (hf₁' (τ / 2) ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩).1
      nlinarith [hs.2]
    have hsc := mul_le_mul (mul_le_mul h1 (hf2_le 0 ⟨le_rfl, hh⟩) (abs_nonneg _) hh) h3
      (abs_nonneg _) (by positivity)
    exact (mul_le_mul hsc hcomm_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT3 : ‖((f₂ s : ℂ) • (∫ τ in (0 : ℝ)..s,
      (((deriv f₁ τ - (1 / 4 : ℝ) * deriv f₁ (τ / 2)) * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁)))) w‖ ≤
      2 * M₀ * M₁ * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_ofReal_eq_abs]
    have hI : ‖(∫ τ in (0 : ℝ)..s,
        (((deriv f₁ τ - (1 / 4 : ℝ) * deriv f₁ (τ / 2)) * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁))) w‖ ≤
        2 * M₁ * Q * S * h ^ 2 := by
      refine norm_integral_expConj_pos_le_sq hcomm.isSelfAdjoint_left (by fun_prop) hg1_c
        hs (by positivity) w (M := 2 * M₁ * Q * S) fun τ hτ ↦ ?_
      rw [norm_ofReal_eq_abs, abs_mul]
      have hd1 := (hf₁' τ ⟨hτ.1, hτ.2.trans hs.2⟩).1
      have hd2 := (hf₁' (τ / 2) ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩).1
      have hdiff : |deriv f₁ τ - (1 / 4 : ℝ) * deriv f₁ (τ / 2)| ≤ 2 * M₁ := by
        have hsub := abs_sub (deriv f₁ τ) ((1 / 4 : ℝ) * deriv f₁ (τ / 2))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hsub; linarith
      have hsc := mul_le_mul hdiff (hst_le τ hτ) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hsc (hcomm_g1 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul (hf2_le s hs) hI (norm_nonneg _) hM₀).trans_eq (by ring)
  have hT4 : ‖((((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ) • (∫ τ in (0 : ℝ)..s,
      ((deriv f₂ τ * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂)))) w‖ ≤
      M₀ * M₁ * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_ofReal_eq_abs]
    have hI : ‖(∫ τ in (0 : ℝ)..s,
        ((deriv f₂ τ * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂))) w‖ ≤
        M₁ * Q * S * h ^ 2 := by
      refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
        (M := M₁ * Q * S) fun τ hτ ↦ ?_
      rw [norm_ofReal_eq_abs, abs_mul]
      have hsc := mul_le_mul (hf₁' τ ⟨hτ.1, hτ.2.trans hs.2⟩).2 (hst_le τ hτ) (abs_nonneg _) hM₁
      exact (mul_le_mul hsc (hcomm_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hf1_half hI (norm_nonneg _) hM₀).trans_eq (by ring)
  have hT5 : ‖((Complex.I * (f₂ s : ℂ)) • (∫ τ in (0 : ℝ)..s,
      (((f₁ τ - (1 / 2 : ℝ) * f₁ (τ / 2)) ^ 2 * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁) *
          ad H₁ (ad H₁ H₂) *
          NormedSpace.exp (-(Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁)))) w‖ ≤
      3 * M₀ ^ 3 * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_I_mul_ofReal]
    have hI : ‖(∫ τ in (0 : ℝ)..s,
        (((f₁ τ - (1 / 2 : ℝ) * f₁ (τ / 2)) ^ 2 * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁) *
            ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((∫ u in (τ / 2)..τ, f₁ u : ℝ) : ℂ)) • H₁))) w‖ ≤
        3 * M₀ ^ 2 * Q * S * h ^ 2 := by
      refine norm_integral_expConj_pos_le_sq hcomm.isSelfAdjoint_left (by fun_prop) hg1_c
        hs (by positivity) w (M := 3 * M₀ ^ 2 * Q * S) fun τ hτ ↦ ?_
      rw [norm_ofReal_eq_abs, abs_mul, abs_pow]
      have ha1 := hf1_le τ ⟨hτ.1, hτ.2.trans hs.2⟩
      have ha2 := hf1_le (τ / 2) ⟨by linarith [hτ.1], by linarith [hτ.2, hs.2]⟩
      have hdiff : |f₁ τ - (1 / 2 : ℝ) * f₁ (τ / 2)| ≤ (3 / 2 : ℝ) * M₀ := by
        have hsub := abs_sub (f₁ τ) ((1 / 2 : ℝ) * f₁ (τ / 2))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsub; linarith
      have hsq : |f₁ τ - (1 / 2 : ℝ) * f₁ (τ / 2)| ^ 2 ≤ 3 * M₀ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2; nlinarith [sq_nonneg M₀]
      have hsc := mul_le_mul hsq (hst_le τ hτ) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hsc (hlap2_g1 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul (hf2_le s hs) hI (norm_nonneg _) hM₀).trans_eq (by ring)
  have hT6 : ‖((Complex.I * (((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ)) • (∫ τ in (0 : ℝ)..s,
      ((f₂ τ ^ 2 * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) *
          ad H₂ (ad H₂ H₁) *
          NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂)))) w‖ ≤
      M₀ ^ 3 * Q * S * h ^ 2 := by
    rw [smul_apply, norm_smul, norm_I_mul_ofReal]
    have hI : ‖(∫ τ in (0 : ℝ)..s,
        ((f₂ τ ^ 2 * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) *
            ad H₂ (ad H₂ H₁) *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂))) w‖ ≤
        M₀ ^ 2 * Q * S * h ^ 2 := by
      refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
        (M := M₀ ^ 2 * Q * S) fun τ hτ ↦ ?_
      rw [norm_ofReal_eq_abs, abs_mul, abs_pow]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) 2
      have hsc := mul_le_mul hsq (hst_le τ hτ) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hsc (hpot2_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hf1_half hI (norm_nonneg _) hM₀).trans_eq (by ring)
  rw [errorKernelGen2_apply]
  simp only [add_apply, sub_apply]
  have htri : ∀ a b c d e f : E,
      ‖a + b - c + d - e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := fun a b c d e f ↦ by
    linarith [norm_add_le (a + b - c + d - e) f, norm_sub_le (a + b - c + d) e,
      norm_add_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]
  refine (htri _ _ _ _ _ _).trans ?_
  linarith [hT1, hT2, hT3, hT4, hT5, hT6]

private lemma norm_std2_main_terms_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E} {M₀ M₁ M₂ Q S h s : ℝ}
    (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) (hM₀ : 0 < M₀) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hQ : 0 ≤ Q) (hS : 0 ≤ S) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (hf₀ : ∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t ∈ Set.Icc 0 h, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    (hs : s ∈ Set.Icc 0 h) (w : E) (hH₁_w : ‖H₁ w‖ ≤ Q * S) (hH₂_w : ‖H₂ w‖ ≤ Q * S)
    (hH₁_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖H₁ (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S)
    (hH₂_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖H₂ (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤ Q * S)
    (hcomm_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S)
    (hcomm_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤
        Q * S)
    (hpot2_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₂ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S)
    (hlap2_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤ Q * S) :
    ‖(∫ τ in (0 : ℝ)..s,
        (Complex.I * ((iteratedDeriv 2 f₁ τ * (s - τ) : ℝ) : ℂ)) • H₁) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 8 * iteratedDeriv 2 f₁ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) • H₁) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 4 * iteratedDeriv 2 f₂ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) • H₂) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 8 * iteratedDeriv 2 f₁ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * H₁ *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w +
      (∫ τ in (0 : ℝ)..s,
        ((1 / 4 * deriv f₁ (τ / 2) * f₂ (τ / 2) * s : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w +
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((iteratedDeriv 2 f₂ τ * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * H₂ *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w +
      (∫ τ in (0 : ℝ)..s,
        ((1 / 2 * (deriv f₁ (τ / 2) * f₂ (τ / 2) + f₁ (τ / 2) * deriv f₂ (τ / 2)) *
            (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w -
      (∫ τ in (0 : ℝ)..s,
        (((deriv f₂ τ * f₁ (τ / 2) + 1 / 2 * f₂ τ * deriv f₁ (τ / 2)) * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 2 * f₁ (τ / 2) * f₂ (τ / 2) ^ 2 * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 4 * f₂ τ * f₁ (τ / 2) ^ 2 * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      (5 * M₂ + 4 * M₀ * M₁ + 2 * M₀ ^ 3) * Q * S * h ^ 2 := by
  have hh : 0 ≤ h := hs.1.trans hs.2
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hdf1_c := (hf₁.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hdf2_c := (hf₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hddf1_c := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hddf2_c := hf₂.continuous_iteratedDeriv (m := 2) le_rfl
  have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₂ t)]
  have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₁ t)]
  have hg2_c : Continuous fun τ : ℝ ↦ τ * f₂ (τ / 2) := by fun_prop
  have hg1_c : Continuous fun τ : ℝ ↦ τ / 2 * f₁ (τ / 2) := by fun_prop
  have hst_le : ∀ τ ∈ Set.Icc 0 s, |s - τ| ≤ h := fun τ hτ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith only [hτ.1, hs.2]
  have h2st_le : ∀ τ ∈ Set.Icc 0 s, |2 * s - τ| ≤ 2 * h := fun τ hτ ↦ by
    rw [abs_of_nonneg (by linarith only [hτ.1, hτ.2])]; linarith only [hτ.1, hs.2]
  have hm_mem : ∀ τ ∈ Set.Icc 0 s, τ / 2 ∈ Set.Icc 0 h := fun τ hτ ↦
    ⟨by linarith only [hτ.1], by linarith only [hτ.1, hτ.2, hs.2]⟩
  have hT1 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((iteratedDeriv 2 f₁ τ * (s - τ) : ℝ) : ℂ)) • H₁) w‖ ≤ M₂ * Q * S * h ^ 2 := by
    refine norm_integral_smul_const_le_sq H₁ (by fun_prop) hs (by positivity) w fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul]
    have hsc := mul_le_mul (hf₂'' τ ⟨hτ.1, hτ.2.trans hs.2⟩).1 (hst_le τ hτ) (abs_nonneg _) hM₂
    exact (mul_le_mul hsc hH₁_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT2 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 8 * iteratedDeriv 2 f₁ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) • H₁) w‖ ≤
      M₂ * Q * S * h ^ 2 := by
    refine norm_integral_smul_const_le_sq H₁ (by fun_prop) hs (by positivity) w fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hsc : 1 / 8 * |iteratedDeriv 2 f₁ (τ / 2)| * |2 * s - τ| ≤ M₂ * h := by
      have hb := mul_le_mul (hf₂'' _ (hm_mem τ hτ)).1 (h2st_le τ hτ) (abs_nonneg _) hM₂
      have h0 : 0 ≤ M₂ * h := by positivity
      linarith only [hb, h0]
    exact (mul_le_mul hsc hH₁_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT3 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 4 * iteratedDeriv 2 f₂ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) • H₂) w‖ ≤
      M₂ * Q * S * h ^ 2 := by
    refine norm_integral_smul_const_le_sq H₂ (by fun_prop) hs (by positivity) w fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsc : 1 / 4 * |iteratedDeriv 2 f₂ (τ / 2)| * |2 * s - τ| ≤ M₂ * h := by
      have hb := mul_le_mul (hf₂'' _ (hm_mem τ hτ)).2 (h2st_le τ hτ) (abs_nonneg _) hM₂
      have h0 : 0 ≤ M₂ * h := by positivity
      linarith only [hb, h0]
    exact (mul_le_mul hsc hH₂_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT4 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 8 * iteratedDeriv 2 f₁ (τ / 2) * (2 * s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₂ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hsc : 1 / 8 * |iteratedDeriv 2 f₁ (τ / 2)| * |2 * s - τ| ≤ M₂ * h := by
      have hb := mul_le_mul (hf₂'' _ (hm_mem τ hτ)).1 (h2st_le τ hτ) (abs_nonneg _) hM₂
      have h0 : 0 ≤ M₂ * h := by positivity
      linarith only [hb, h0]
    exact (mul_le_mul hsc (hH₁_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT5 : ‖(∫ τ in (0 : ℝ)..s,
      ((1 / 4 * deriv f₁ (τ / 2) * f₂ (τ / 2) * s : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₀ * M₁ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hs.1]
    have hm := hm_mem τ hτ
    have hsc : 1 / 4 * |deriv f₁ (τ / 2)| * |f₂ (τ / 2)| * s ≤ M₀ * M₁ * h := by
      have h1 := mul_le_mul (mul_le_mul (hf₁' _ hm).1 (hf2_le _ hm) (abs_nonneg _) hM₁) hs.2 hs.1
        (by positivity)
      have h0 : 0 ≤ M₀ * M₁ * h := by positivity
      linarith only [h1, h0]
    exact (mul_le_mul hsc (hcomm_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT6 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((iteratedDeriv 2 f₂ τ * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      M₂ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul]
    have hsc := mul_le_mul (hf₂'' τ ⟨hτ.1, hτ.2.trans hs.2⟩).2 (hst_le τ hτ) (abs_nonneg _) hM₂
    exact (mul_le_mul hsc (hH₂_g1 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT7 : ‖(∫ τ in (0 : ℝ)..s,
      ((1 / 2 * (deriv f₁ (τ / 2) * f₂ (τ / 2) + f₁ (τ / 2) * deriv f₂ (τ / 2)) *
          (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₀ * M₁ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm := hm_mem τ hτ
    have hsum : 1 / 2 * |deriv f₁ (τ / 2) * f₂ (τ / 2) + f₁ (τ / 2) * deriv f₂ (τ / 2)| ≤
        M₀ * M₁ := by
      have ha := abs_add_le (deriv f₁ (τ / 2) * f₂ (τ / 2)) (f₁ (τ / 2) * deriv f₂ (τ / 2))
      rw [abs_mul, abs_mul] at ha
      have h1 := mul_le_mul (hf₁' _ hm).1 (hf2_le _ hm) (abs_nonneg _) hM₁
      have h2 := mul_le_mul (hf1_le _ hm) (hf₁' _ hm).2 (abs_nonneg _) hM₀.le
      linarith only [ha, h1, h2]
    have hsc := mul_le_mul hsum (hst_le τ hτ) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hsc (hcomm_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT8 : ‖(∫ τ in (0 : ℝ)..s,
      (((deriv f₂ τ * f₁ (τ / 2) + 1 / 2 * f₂ τ * deriv f₁ (τ / 2)) * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      2 * M₀ * M₁ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul]
    have hm := hm_mem τ hτ
    have hτh : τ ∈ Set.Icc 0 h := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hsum : |deriv f₂ τ * f₁ (τ / 2) + 1 / 2 * f₂ τ * deriv f₁ (τ / 2)| ≤ 2 * M₀ * M₁ := by
      have ha := abs_add_le (deriv f₂ τ * f₁ (τ / 2)) (1 / 2 * f₂ τ * deriv f₁ (τ / 2))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
      have h1 := mul_le_mul (hf₁' τ hτh).2 (hf1_le _ hm) (abs_nonneg _) hM₁
      have h2 := mul_le_mul (hf2_le τ hτh) (hf₁' _ hm).1 (abs_nonneg _) hM₀.le
      have h0 : 0 ≤ M₀ * M₁ := by positivity
      linarith only [ha, h1, h2, h0]
    have hsc := mul_le_mul hsum (hst_le τ hτ) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hsc (hcomm_g1 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT9 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 2 * f₁ (τ / 2) * f₂ (τ / 2) ^ 2 * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₀ ^ 3 * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm := hm_mem τ hτ
    have h1 := mul_le_mul (hf1_le _ hm) (pow_le_pow_left₀ (abs_nonneg _) (hf2_le _ hm) 2)
      (by positivity) hM₀.le
    have hsc : 1 / 2 * |f₁ (τ / 2)| * |f₂ (τ / 2)| ^ 2 * |s - τ| ≤ M₀ ^ 3 * h := by
      have hb := mul_le_mul h1 (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have heq : M₀ * M₀ ^ 2 * h = M₀ ^ 3 * h := by ring
      have h0 : 0 ≤ M₀ ^ 3 * h := by positivity
      linarith only [hb, heq, h0]
    exact (mul_le_mul hsc (hpot2_g2 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT10 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 4 * f₂ τ * f₁ (τ / 2) ^ 2 * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      M₀ ^ 3 * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hm := hm_mem τ hτ
    have h1 := mul_le_mul (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩)
      (pow_le_pow_left₀ (abs_nonneg _) (hf1_le _ hm) 2) (by positivity) hM₀.le
    have hsc : 1 / 4 * |f₂ τ| * |f₁ (τ / 2)| ^ 2 * |s - τ| ≤ M₀ ^ 3 * h := by
      have hb := mul_le_mul h1 (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have heq : M₀ * M₀ ^ 2 * h = M₀ ^ 3 * h := by ring
      have h0 : 0 ≤ M₀ ^ 3 * h := by positivity
      linarith only [hb, heq, h0]
    exact (mul_le_mul hsc (hlap2_g1 τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htri : ∀ (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : E),
      ‖t₁ - t₂ - t₃ - t₄ + t₅ + t₆ + t₇ - t₈ - t₉ - t₁₀‖ ≤
      ‖t₁‖ + ‖t₂‖ + ‖t₃‖ + ‖t₄‖ + ‖t₅‖ + ‖t₆‖ + ‖t₇‖ + ‖t₈‖ + ‖t₉‖ + ‖t₁₀‖ := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀
    linarith only [
      norm_sub_le (t₁ - t₂ - t₃ - t₄ + t₅ + t₆ + t₇ - t₈ - t₉) t₁₀,
      norm_sub_le (t₁ - t₂ - t₃ - t₄ + t₅ + t₆ + t₇ - t₈) t₉,
      norm_sub_le (t₁ - t₂ - t₃ - t₄ + t₅ + t₆ + t₇) t₈,
      norm_add_le (t₁ - t₂ - t₃ - t₄ + t₅ + t₆) t₇,
      norm_add_le (t₁ - t₂ - t₃ - t₄ + t₅) t₆,
      norm_add_le (t₁ - t₂ - t₃ - t₄) t₅,
      norm_sub_le (t₁ - t₂ - t₃) t₄, norm_sub_le (t₁ - t₂) t₃, norm_sub_le t₁ t₂]
  refine (htri _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith only [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10]

private lemma norm_std2_kappa_terms_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E} {M₀ M₁ M₂ κ Q S h s : ℝ}
    (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) (hM₀ : 0 < M₀) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hS : 0 ≤ S) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hf₀ : ∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t ∈ Set.Icc 0 h, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    (hs : s ∈ Set.Icc 0 h) (w : E)
    (hcomm_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S)
    (hcomm_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤
        Q * S)
    (hpot2_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₂ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S)
    (hlap2_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤ Q * S)
    (hpow_le : ∀ {X : E →L[ℂ] E}, (H₂ = 0 → X = 0) → ∀ {u : E}, ‖X u‖ ≤ Q * S →
      ∀ {τ : ℝ}, τ ∈ Set.Icc 0 s → ∀ k : ℕ, τ ^ k * ‖X u‖ ≤ κ ^ k * (Q * S)) :
    ‖(∫ τ in (0 : ℝ)..s,
        ((1 / 8 * deriv f₁ (τ / 2) * deriv f₂ (τ / 2) * τ * s : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w +
      (∫ τ in (0 : ℝ)..s,
        ((1 / 4 * (deriv f₁ (τ / 2) * deriv f₂ (τ / 2) +
            1 / 2 * f₁ (τ / 2) * iteratedDeriv 2 f₂ (τ / 2)) * τ * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w -
      (∫ τ in (0 : ℝ)..s,
        (((1 / 2 * deriv f₂ τ * deriv f₁ (τ / 2) +
            1 / 8 * f₂ τ * iteratedDeriv 2 f₁ (τ / 2)) * τ * (s - τ) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 2 * f₁ (τ / 2) * f₂ (τ / 2) * deriv f₂ (τ / 2) *
            τ * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 4 * f₂ τ * f₁ (τ / 2) * deriv f₁ (τ / 2) * τ * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 8 * f₁ (τ / 2) * deriv f₂ (τ / 2) ^ 2 * τ ^ 2 * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w -
      (∫ τ in (0 : ℝ)..s,
        (Complex.I * ((1 / 16 * f₂ τ * deriv f₁ (τ / 2) ^ 2 * τ ^ 2 * (s - τ) : ℝ) : ℂ)) •
          (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      ((3 * M₁ ^ 2 + 2 * M₀ * M₂ + 2 * M₀ ^ 2 * M₁) * κ + 2 * M₀ * M₁ ^ 2 * κ ^ 2) *
        Q * S * h ^ 2 := by
  have hh : 0 ≤ h := hs.1.trans hs.2
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hdf1_c := (hf₁.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hdf2_c := (hf₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  have hddf1_c := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hddf2_c := hf₂.continuous_iteratedDeriv (m := 2) le_rfl
  have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₂ t)]
  have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₁ t)]
  have hg2_c : Continuous fun τ : ℝ ↦ τ * f₂ (τ / 2) := by fun_prop
  have hg1_c : Continuous fun τ : ℝ ↦ τ / 2 * f₁ (τ / 2) := by fun_prop
  have hst_le : ∀ τ ∈ Set.Icc 0 s, |s - τ| ≤ h := fun τ hτ ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith only [hτ.1, hs.2]
  have hm_mem : ∀ τ ∈ Set.Icc 0 s, τ / 2 ∈ Set.Icc 0 h := fun τ hτ ↦
    ⟨by linarith only [hτ.1], by linarith only [hτ.1, hτ.2, hs.2]⟩
  have hz1 : H₂ = 0 → ad H₁ H₂ = 0 := fun h0 ↦ by simp [h0, ad_apply]
  have hz2 : H₂ = 0 → ad H₂ (ad H₁ H₂) = 0 := fun h0 ↦ by simp [h0, ad_apply]
  have hz3 : H₂ = 0 → ad H₁ (ad H₁ H₂) = 0 := fun h0 ↦ by simp [h0, ad_apply]
  have hT11 : ‖(∫ τ in (0 : ℝ)..s,
      ((1 / 8 * deriv f₁ (τ / 2) * deriv f₂ (τ / 2) * τ * s : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₁ ^ 2 * κ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_nonneg hτ.1, abs_of_nonneg hs.1]
    have hm := hm_mem τ hτ
    have h1 : 1 / 8 * |deriv f₁ (τ / 2)| * |deriv f₂ (τ / 2)| * s ≤ M₁ ^ 2 * h := by
      have hb := mul_le_mul (mul_le_mul (hf₁' _ hm).1 (hf₁' _ hm).2 (abs_nonneg _) hM₁) hs.2 hs.1
        (by positivity)
      have heq : M₁ * M₁ * h = M₁ ^ 2 * h := by ring
      have h0 : 0 ≤ M₁ ^ 2 * h := by positivity
      linarith only [hb, heq, h0]
    have h2 := hpow_le hz1 (hcomm_g2 τ hτ) hτ 1; simp only [pow_one] at h2
    calc _ = (1 / 8 * |deriv f₁ (τ / 2)| * |deriv f₂ (τ / 2)| * s) * (τ * ‖ad H₁ H₂ _‖) := by ring
      _ ≤ (M₁ ^ 2 * h) * (κ * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT12 : ‖(∫ τ in (0 : ℝ)..s,
      ((1 / 4 * (deriv f₁ (τ / 2) * deriv f₂ (τ / 2) +
          1 / 2 * f₁ (τ / 2) * iteratedDeriv 2 f₂ (τ / 2)) * τ * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      (M₁ ^ 2 + M₀ * M₂) * κ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have hsum : 1 / 4 * |deriv f₁ (τ / 2) * deriv f₂ (τ / 2) +
        1 / 2 * f₁ (τ / 2) * iteratedDeriv 2 f₂ (τ / 2)| ≤ M₁ ^ 2 + M₀ * M₂ := by
      have ha := abs_add_le (deriv f₁ (τ / 2) * deriv f₂ (τ / 2))
        (1 / 2 * f₁ (τ / 2) * iteratedDeriv 2 f₂ (τ / 2))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
      have h1 := mul_le_mul (hf₁' _ hm).1 (hf₁' _ hm).2 (abs_nonneg _) hM₁
      have h2 := mul_le_mul (hf1_le _ hm) (hf₂'' _ hm).2 (abs_nonneg _) hM₀.le
      have heq : M₁ * M₁ = M₁ ^ 2 := by ring
      have h0 : 0 ≤ M₁ ^ 2 := by positivity
      have h0' : 0 ≤ M₀ * M₂ := by positivity
      linarith only [ha, h1, h2, heq, h0, h0']
    have h1 := mul_le_mul hsum (hst_le τ hτ) (abs_nonneg _) (by positivity)
    have h2 := hpow_le hz1 (hcomm_g2 τ hτ) hτ 1; simp only [pow_one] at h2
    calc _ = (1 / 4 * |_| * |s - τ|) * (τ * ‖ad H₁ H₂ _‖) := by ring
      _ ≤ ((M₁ ^ 2 + M₀ * M₂) * h) * (κ * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT13 : ‖(∫ τ in (0 : ℝ)..s,
      (((1 / 2 * deriv f₂ τ * deriv f₁ (τ / 2) +
          1 / 8 * f₂ τ * iteratedDeriv 2 f₁ (τ / 2)) * τ * (s - τ) : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      (M₁ ^ 2 + M₀ * M₂) * κ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have hτh : τ ∈ Set.Icc 0 h := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hsum : |1 / 2 * deriv f₂ τ * deriv f₁ (τ / 2) +
        1 / 8 * f₂ τ * iteratedDeriv 2 f₁ (τ / 2)| ≤ M₁ ^ 2 + M₀ * M₂ := by
      have ha := abs_add_le (1 / 2 * deriv f₂ τ * deriv f₁ (τ / 2))
        (1 / 8 * f₂ τ * iteratedDeriv 2 f₁ (τ / 2))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at ha
      have h1 := mul_le_mul (hf₁' τ hτh).2 (hf₁' _ hm).1 (abs_nonneg _) hM₁
      have h2 := mul_le_mul (hf2_le τ hτh) (hf₂'' _ hm).1 (abs_nonneg _) hM₀.le
      have heq : M₁ * M₁ = M₁ ^ 2 := by ring
      have h0 : 0 ≤ M₁ ^ 2 := by positivity
      have h0' : 0 ≤ M₀ * M₂ := by positivity
      linarith only [ha, h1, h2, heq, h0, h0']
    have h1 := mul_le_mul hsum (hst_le τ hτ) (abs_nonneg _) (by positivity)
    have h2 := hpow_le hz1 (hcomm_g1 τ hτ) hτ 1; simp only [pow_one] at h2
    calc _ = (|_| * |s - τ|) * (τ * ‖ad H₁ H₂ _‖) := by ring
      _ ≤ ((M₁ ^ 2 + M₀ * M₂) * h) * (κ * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT14 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 2 * f₁ (τ / 2) * f₂ (τ / 2) * deriv f₂ (τ / 2) *
          τ * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₀ ^ 2 * M₁ * κ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have h1 : 1 / 2 * |f₁ (τ / 2)| * |f₂ (τ / 2)| * |deriv f₂ (τ / 2)| * |s - τ| ≤
        M₀ ^ 2 * M₁ * h := by
      have ha := mul_le_mul (mul_le_mul (hf1_le _ hm) (hf2_le _ hm) (abs_nonneg _) hM₀.le)
        (hf₁' _ hm).2 (abs_nonneg _) (by positivity)
      have hb := mul_le_mul ha (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have heq : M₀ * M₀ * M₁ * h = M₀ ^ 2 * M₁ * h := by ring
      have h0 : 0 ≤ M₀ ^ 2 * M₁ * h := by positivity
      linarith only [hb, heq, h0]
    have h2 := hpow_le hz2 (hpot2_g2 τ hτ) hτ 1; simp only [pow_one] at h2
    calc _ = (1 / 2 * |f₁ (τ / 2)| * |f₂ (τ / 2)| * |deriv f₂ (τ / 2)| * |s - τ|) *
          (τ * ‖ad H₂ (ad H₁ H₂) _‖) := by ring
      _ ≤ (M₀ ^ 2 * M₁ * h) * (κ * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT15 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 4 * f₂ τ * f₁ (τ / 2) * deriv f₁ (τ / 2) * τ * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      M₀ ^ 2 * M₁ * κ * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have h1 : 1 / 4 * |f₂ τ| * |f₁ (τ / 2)| * |deriv f₁ (τ / 2)| * |s - τ| ≤ M₀ ^ 2 * M₁ * h := by
      have ha := mul_le_mul (mul_le_mul (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (hf1_le _ hm)
        (abs_nonneg _) hM₀.le) (hf₁' _ hm).1 (abs_nonneg _) (by positivity)
      have hb := mul_le_mul ha (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have heq : M₀ * M₀ * M₁ * h = M₀ ^ 2 * M₁ * h := by ring
      have h0 : 0 ≤ M₀ ^ 2 * M₁ * h := by positivity
      linarith only [hb, heq, h0]
    have h2 := hpow_le hz3 (hlap2_g1 τ hτ) hτ 1; simp only [pow_one] at h2
    calc _ = (1 / 4 * |f₂ τ| * |f₁ (τ / 2)| * |deriv f₁ (τ / 2)| * |s - τ|) *
          (τ * ‖ad H₁ (ad H₁ H₂) _‖) := by ring
      _ ≤ (M₀ ^ 2 * M₁ * h) * (κ * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT16 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 8 * f₁ (τ / 2) * deriv f₂ (τ / 2) ^ 2 * τ ^ 2 * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂))) w‖ ≤
      M₀ * M₁ ^ 2 * κ ^ 2 * Q * S * h ^ 2 := by
    refine norm_integral_expConj_neg_le_sq hH₂ (by fun_prop) hg2_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have h1 : 1 / 8 * |f₁ (τ / 2)| * |deriv f₂ (τ / 2)| ^ 2 * |s - τ| ≤ M₀ * M₁ ^ 2 * h := by
      have ha := mul_le_mul (hf1_le _ hm)
        (pow_le_pow_left₀ (abs_nonneg _) (hf₁' _ hm).2 2) (by positivity) hM₀.le
      have hb := mul_le_mul ha (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have h0 : 0 ≤ M₀ * M₁ ^ 2 * h := by positivity
      linarith only [hb, h0]
    have h2 := hpow_le hz2 (hpot2_g2 τ hτ) hτ 2
    calc _ = (1 / 8 * |f₁ (τ / 2)| * |deriv f₂ (τ / 2)| ^ 2 * |s - τ|) *
          (τ ^ 2 * ‖ad H₂ (ad H₁ H₂) _‖) := by ring
      _ ≤ (M₀ * M₁ ^ 2 * h) * (κ ^ 2 * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg (sq_nonneg τ) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hT17 : ‖(∫ τ in (0 : ℝ)..s,
      (Complex.I * ((1 / 16 * f₂ τ * deriv f₁ (τ / 2) ^ 2 * τ ^ 2 * (s - τ) : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          NormedSpace.exp (-(Complex.I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁))) w‖ ≤
      M₀ * M₁ ^ 2 * κ ^ 2 * Q * S * h ^ 2 := by
    refine norm_integral_expConj_pos_le_sq hH₁ (by fun_prop) hg1_c hs (by positivity) w
      fun τ hτ ↦ ?_
    rw [norm_I_mul_ofReal, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_nonneg hτ.1]
    have hm := hm_mem τ hτ
    have h1 : 1 / 16 * |f₂ τ| * |deriv f₁ (τ / 2)| ^ 2 * |s - τ| ≤ M₀ * M₁ ^ 2 * h := by
      have ha := mul_le_mul (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩)
        (pow_le_pow_left₀ (abs_nonneg _) (hf₁' _ hm).1 2) (by positivity) hM₀.le
      have hb := mul_le_mul ha (hst_le τ hτ) (abs_nonneg _) (by positivity)
      have h0 : 0 ≤ M₀ * M₁ ^ 2 * h := by positivity
      linarith only [hb, h0]
    have h2 := hpow_le hz3 (hlap2_g1 τ hτ) hτ 2
    calc _ = (1 / 16 * |f₂ τ| * |deriv f₁ (τ / 2)| ^ 2 * |s - τ|) *
          (τ ^ 2 * ‖ad H₁ (ad H₁ H₂) _‖) := by ring
      _ ≤ (M₀ * M₁ ^ 2 * h) * (κ ^ 2 * (Q * S)) :=
          mul_le_mul h1 h2 (mul_nonneg (sq_nonneg τ) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have htri : ∀ (t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ t₁₆ t₁₇ : E),
      ‖t₁₁ + t₁₂ - t₁₃ - t₁₄ - t₁₅ - t₁₆ - t₁₇‖ ≤
      ‖t₁₁‖ + ‖t₁₂‖ + ‖t₁₃‖ + ‖t₁₄‖ + ‖t₁₅‖ + ‖t₁₆‖ + ‖t₁₇‖ := by
    intro t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ t₁₆ t₁₇
    linarith only [
      norm_sub_le (t₁₁ + t₁₂ - t₁₃ - t₁₄ - t₁₅ - t₁₆) t₁₇,
      norm_sub_le (t₁₁ + t₁₂ - t₁₃ - t₁₄ - t₁₅) t₁₆,
      norm_sub_le (t₁₁ + t₁₂ - t₁₃ - t₁₄) t₁₅,
      norm_sub_le (t₁₁ + t₁₂ - t₁₃) t₁₄,
      norm_sub_le (t₁₁ + t₁₂) t₁₃, norm_add_le t₁₁ t₁₂]
  refine (htri _ _ _ _ _ _ _).trans ?_
  linarith only [hT11, hT12, hT13, hT14, hT15, hT16, hT17]

private lemma norm_errorKernelStd2Expanded_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {M₀ M₁ M₂ C₁ C₂ B₂ h s : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    (hM₀ : 0 < M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (hh_small : h * M₀ * (C₁ + B₂) ≤ 1 / 2)
    (hf₀ : ∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t ∈ Set.Icc 0 h, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    (hs : s ∈ Set.Icc 0 h) (v : E) :
    ‖errorKernelStd2Expanded f₁ f₂ H₁ H₂ s
      (expProdOp H₁ H₂ 2 ![false, true] ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] 1 v)‖ ≤
      (5 * M₂ + 4 * M₀ * M₁ + 2 * M₀ ^ 3 +
        (3 * M₁ ^ 2 + 2 * M₀ * M₂ + 2 * M₀ ^ 2 * M₁) * vectorNormStepCap M₀ C₁ B₂ +
        2 * M₀ * M₁ ^ 2 * vectorNormStepCap M₀ C₁ B₂ ^ 2) *
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) * h ^ 2 := by
  set w := expProdOp H₁ H₂ 2 ![false, true] ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] 1 v
  set κ := vectorNormStepCap M₀ C₁ B₂
  set Q := vectorNormExchangeBound C₁ C₂ B₂
  set S := ‖H₁ v‖ + ‖v‖
  have hC₁ := hcomm.hC₁_nonneg
  have hC₂ := hcomm.hC₂_nonneg
  have hB₂ : 0 ≤ B₂ := (norm_nonneg H₂).trans hH₂_le
  have hκ : 0 ≤ κ := vectorNormStepCap_nonneg hM₀.le hC₁ hB₂
  have hQ : 0 ≤ Q := (vectorNormExchangeBound_pos hC₁ hC₂ hB₂).le
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQS : 0 ≤ Q * S := mul_nonneg hQ hS
  have hh : 0 ≤ h := hs.1.trans hs.2
  have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₂ t)]
  have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
    linarith only [hf₀ t ht, abs_nonneg (f₁ t)]
  have hξ_outer : ∀ k : Fin 2, (C₁ + ‖H₂‖) *
      |(![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] : Fin 2 → ℝ) k| ≤ 1 / 2 := by
    intro k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_neg, abs_mul,
        abs_of_nonneg hs.1]
      exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (mul_nonneg hs.1 (abs_nonneg _))
        (mul_le_mul hs.2 (hf2_le (s / 2) ⟨by linarith only [hs.1], by linarith only [hs.1, hs.2]⟩)
          (abs_nonneg _) hh)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_neg, abs_mul, abs_of_nonneg (by linarith only [hs.1] : 0 ≤ s / 2)]
      exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small
        (mul_nonneg (by linarith only [hs.1]) (abs_nonneg _))
        (mul_le_mul (by linarith only [hs.1, hs.2])
          (hf1_le (s / 2) ⟨by linarith only [hs.1], by linarith only [hs.1, hs.2]⟩)
          (abs_nonneg _) hh)
  have hξ_g2 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |τ * f₂ (τ / 2)| ≤ 1 / 2 := fun τ hτ ↦ by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (mul_nonneg hτ.1 (abs_nonneg _))
      (mul_le_mul (hτ.2.trans hs.2)
        (hf2_le (τ / 2) ⟨by linarith only [hτ.1], by linarith only [hτ.1, hτ.2, hs.2]⟩)
        (abs_nonneg _) hh)
  have hξ_g1 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |-(τ / 2 * f₁ (τ / 2))| ≤ 1 / 2 := fun τ hτ ↦ by
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith only [hτ.1] : 0 ≤ τ / 2)]
    exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small
      (mul_nonneg (by linarith only [hτ.1]) (abs_nonneg _))
      (mul_le_mul (by linarith only [hτ.1, hτ.2, hs.2])
        (hf1_le (τ / 2) ⟨by linarith only [hτ.1], by linarith only [hτ.1, hτ.2, hs.2]⟩)
        (abs_nonneg _) hh)
  have hH₁_w : ‖H₁ w‖ ≤ Q * S := norm_H₁_expProd_le hcomm hH₂ hB₂ (by decide) _ _ hξ_outer v
  have hH₂_w : ‖H₂ w‖ ≤ Q * S := norm_H₂_expProd_le hcomm hH₂ hH₂_le 2 _ _ v
  have hH₁_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖H₁ (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S :=
    fun τ hτ ↦ by
      have heq := expProdOp_cons H₁ H₂ 2 false ![false, true] (τ * f₂ (τ / 2))
        ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
      simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
      exact norm_H₁_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g2 τ hτ) hξ_outer) v
  have hH₂_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖H₂ (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤ Q * S :=
    fun τ _ ↦ by
      have heq := expProdOp_cons H₁ H₂ 2 true ![false, true] (-(τ / 2 * f₁ (τ / 2)))
        ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
      simp only [↓reduceIte] at heq; rw [heq]
      exact norm_H₂_expProd_le hcomm hH₂ hH₂_le 3 _ _ v
  have hcomm_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S :=
    fun τ hτ ↦ by
      have heq := expProdOp_cons H₁ H₂ 2 false ![false, true] (τ * f₂ (τ / 2))
        ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
      simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
      exact norm_comm_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g2 τ hτ) hξ_outer) v
  have hcomm_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤
        Q * S := fun τ hτ ↦ by
    have heq := expProdOp_cons H₁ H₂ 2 true ![false, true] (-(τ / 2 * f₁ (τ / 2)))
      ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
    simp only [↓reduceIte] at heq; rw [heq]
    exact norm_comm_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g1 τ hτ) hξ_outer) v
  have hpot2_g2 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₂ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S :=
    fun τ hτ ↦ by
      have heq := expProdOp_cons H₁ H₂ 2 false ![false, true] (τ * f₂ (τ / 2))
        ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
      simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
      exact norm_comm2_pot_alt_expProd_le hcomm hH₂ hH₂_le le_rfl _ _
        (Fin.cases (hξ_g2 τ hτ) hξ_outer) v
  have hlap2_g1 : ∀ τ ∈ Set.Icc 0 s,
      ‖ad H₁ (ad H₁ H₂)
        (NormedSpace.exp ((Complex.I * ((-(τ / 2 * f₁ (τ / 2)) : ℝ) : ℂ)) • H₁) w)‖ ≤ Q * S :=
    fun τ hτ ↦ by
      have heq := expProdOp_cons H₁ H₂ 2 true ![false, true] (-(τ / 2 * f₁ (τ / 2)))
        ![-(s * f₂ (s / 2)), -(s / 2 * f₁ (s / 2))] v
      simp only [↓reduceIte] at heq; rw [heq]
      exact norm_comm2_lap_expProd_le hcomm hH₂ hB₂ le_rfl _ _ (Fin.cases (hξ_g1 τ hτ) hξ_outer) v
  have hpow_le : ∀ {X : E →L[ℂ] E}, (H₂ = 0 → X = 0) → ∀ {u : E}, ‖X u‖ ≤ Q * S →
      ∀ {τ : ℝ}, τ ∈ Set.Icc 0 s → ∀ k : ℕ, τ ^ k * ‖X u‖ ≤ κ ^ k * (Q * S) := by
    intro X hz u hXu τ hτ k
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.1 (hτ.2.trans hs.2) k)
      (norm_nonneg _)).trans
      (pow_h_mul_comm_le_stepCap hM₀ hC₁ hB₂ hH₂_le hh hh_small hQS hz hXu k)
  have hA := norm_std2_main_terms_le hcomm.isSelfAdjoint_left hH₂ hM₀ hM₁ hM₂ hQ hS hf₁ hf₂
    hf₀ hf₁' hf₂'' hs w hH₁_w hH₂_w hH₁_g2 hH₂_g1 hcomm_g2 hcomm_g1 hpot2_g2 hlap2_g1
  have hB := norm_std2_kappa_terms_le hcomm.isSelfAdjoint_left hH₂ hM₀ hM₁ hM₂ hκ hQ hS hf₁ hf₂
    hf₀ hf₁' hf₂'' hs w hcomm_g2 hcomm_g1 hpot2_g2 hlap2_g1 hpow_le
  rw [errorKernelStd2Expanded_apply]
  simp only [add_apply, sub_apply]
  have hsplit : ∀ a t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ t₁₆ t₁₇ : E,
      a + t₁₁ + t₁₂ - t₁₃ - t₁₄ - t₁₅ - t₁₆ - t₁₇ =
      a + (t₁₁ + t₁₂ - t₁₃ - t₁₄ - t₁₅ - t₁₆ - t₁₇) := fun _ _ _ _ _ _ _ _ ↦ by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith only [hA, hB]

end SecondOrderKernels

/-! ### Second-Order and Combined Uniform Local Vector-Norm Error Bounds -/

section SecondOrderLocalBounds

/-- **Uniform local vector-norm error bound for second-order generalized Trotter**
(, Part 4): for `C¹` controls bounded by
`(M₀, M₁)`, the preconstant `C > 0` depends only on `(M₀, M₁, C₁, C₂, B₂)`. -/
theorem vector_norm_local_error_uniform_gen2.{u} (M₀ M₁ C₁ C₂ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 1 f₁ → ContDiff ℝ 1 f₂ →
          ∀ {h : ℝ}, 0 ≤ h → h * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            ∀ v : E,
              ‖genTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 3 * (‖H₁ v‖ + ‖v‖) := by
  let Q := vectorNormExchangeBound C₁ C₂ B₂
  let C := (5 * M₀ * M₁ + 4 * M₀ ^ 3 + 1) * Q
  have hQ : 0 < Q := vectorNormExchangeBound_pos hC₁ hC₂ hB₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {h} hh hh_small
    hf₀ hf₁' v ↦ ?_⟩
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  set S := ‖H₁ v‖ + ‖v‖
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hg1_c := continuous_integral_half_to_self hf1_c
  have hg2_c := continuous_integral_zero_to_self hf2_c
  have hg3_c : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s / 2), f₁ u :=
    (continuous_integral_zero_to_self hf1_c).comp (continuous_id.div_const 2)
  have hrep := error_rep_gen2 hf₁ hf₂ H₁ H₂ hh
  change ‖(genTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0) v‖ ≤ _
  rw [hrep]
  have hK_cont : Continuous fun s ↦ errorKernelGen2 f₁ f₂ H₁ H₂ s := by
    simp_rw [errorKernelGen2_eq_conj hf₁ hf₂ H₁ H₂, ← expConj_neg, ← expConj_def]
    exact ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₂ s : ℂ)).smul
      ((continuous_expConj hg1_c H₁ H₂).sub continuous_const)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.I * (((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ)).smul
        ((continuous_expConj hg2_c.neg H₂ H₁).sub continuous_const))
  have hA_cont : Continuous fun s ↦
      exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
        errorKernelGen2 f₁ f₂ H₁ H₂ s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..(s / 2), f₁ u : ℝ) : ℂ)) • H₁) :=
    ((((continuous_exactPropagator_right hf1_c hf2_c H₁ H₂ h).mul
      (continuous_exp_neg_I_smul hg1_c H₁)).mul hK_cont).mul
      (continuous_exp_neg_I_smul hg2_c H₂)).mul
      (continuous_exp_neg_I_smul hg3_c H₁)
  have hbound := norm_integral_apply_le_const hh hA_cont v (C := C * h ^ 2 * S) fun s hs ↦ by
    have hU_left : exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) ∈
        unitary (E →L[ℂ] E) :=
      (unitary (E →L[ℂ] E)).mul_mem
        (exactPropagator_mem_unitary hf1_c hf2_c hcomm.isSelfAdjoint_left hH₂ h s)
        (exp_neg_I_real_smul_mem_unitary hcomm.isSelfAdjoint_left _)
    rw [mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _),
      mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _),
      norm_unitary_mul_apply hU_left, mul_apply_eq_comp, mul_apply_eq_comp,
      expProdOp_two_H₂_H₁ H₁ H₂ _ _ v]
    have hk := norm_errorKernelGen2_apply_le hcomm hH₂ hH₂_le hM₀ hM₁ hf₁ hf₂ hh_small
      hf₀ hf₁' hs v
    have hC_eq : C * h ^ 2 * S = (5 * M₀ * M₁ + 4 * M₀ ^ 3 + 1) * Q * S * h ^ 2 := by
      dsimp [C]; ring
    rw [hC_eq]
    exact hk.trans (by
      change (5 * M₀ * M₁ + 4 * M₀ ^ 3) * Q * S * h ^ 2 ≤ _
      have hQSh2 : 0 ≤ Q * S * h ^ 2 := by positivity
      linarith)
  exact hbound.trans_eq (by ring)

/-- **Uniform local vector-norm error bound for second-order standard Trotter**
(, Part 3): for `C²` controls bounded by
`(M₀, M₁, M₂)`, the preconstant `C > 0` depends only on `(M₀, M₁, M₂, C₁, C₂, B₂)`. -/
theorem vector_norm_local_error_uniform_std2.{u} (M₀ M₁ M₂ C₁ C₂ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
          ∀ {h : ℝ}, 0 ≤ h → h * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            (∀ t ∈ Set.Icc 0 h, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂) →
            ∀ v : E,
              ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 3 * (‖H₁ v‖ + ‖v‖) := by
  let κ := vectorNormStepCap M₀ C₁ B₂
  let Q := vectorNormExchangeBound C₁ C₂ B₂
  let C := (5 * M₂ + 4 * M₀ * M₁ + 2 * M₀ ^ 3 +
      (3 * M₁ ^ 2 + 2 * M₀ * M₂ + 2 * M₀ ^ 2 * M₁) * κ +
      2 * M₀ * M₁ ^ 2 * κ ^ 2 + 1) * Q
  have hκ : 0 ≤ κ := vectorNormStepCap_nonneg hM₀ hC₁ hB₂
  have hQ : 0 < Q := vectorNormExchangeBound_pos hC₁ hC₂ hB₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {h} hh hh_small
    hf₀ hf₁' hf₂'' v ↦ ?_⟩
  set S := ‖H₁ v‖ + ‖v‖
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hM₀.eq_or_lt with rfl | hM₀_pos
  · have hzero : ∀ t ∈ Set.Icc 0 h, f₁ t = 0 ∧ f₂ t = 0 := fun t ht ↦ by
      have hle := hf₀ t ht
      exact ⟨abs_nonpos_iff.mp (by linarith [abs_nonneg (f₂ t)]),
        abs_nonpos_iff.mp (by linarith [abs_nonneg (f₁ t)])⟩
    have heq := schemes_eq_exact_of_zero_controls hf₁.continuous hf₂.continuous H₁ H₂ hh hzero
    rw [heq.2.2.2.1, heq.1, sub_self, norm_zero]
    positivity
  · let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
    have hf1_c := hf₁.continuous
    have hf2_c := hf₂.continuous
    have hdf1_c := (hf₁.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
    have hdf2_c := (hf₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
    have hrep := error_rep_std2_expanded hf₁ hf₂ H₁ H₂ hh
    change ‖(stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0) v‖ ≤ _
    rw [hrep]
    have hK_cont : Continuous fun s ↦ errorKernelStd2Expanded f₁ f₂ H₁ H₂ s := by
      simp_rw [← errorKernelStd2_eq_expanded hf₁ hf₂ H₁ H₂, errorKernelStd2_apply,
        ← expConj_neg, ← expConj_def]
      have hconj2 : Continuous fun s ↦ expConj H₂ (-(s * f₂ (s / 2))) H₁ :=
        continuous_expConj (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))).neg H₂ H₁
      have hconj1 : Continuous fun s ↦ expConj H₁ (s / 2 * f₁ (s / 2)) H₂ :=
        continuous_expConj
          ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁ H₂
      exact ((((((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₁ s : ℂ)).smul
        continuous_const).sub
        ((by fun_prop : Continuous fun s : ℝ ↦
          Complex.I * ((1 / 2 * f₁ (s / 2) : ℝ) : ℂ)).smul continuous_const)).sub
        ((by fun_prop : Continuous fun s : ℝ ↦
          Complex.I * ((s / 4 * deriv f₁ (s / 2) : ℝ) : ℂ)).smul continuous_const)).sub
        ((by fun_prop : Continuous fun s : ℝ ↦
          Complex.I * ((1 / 2 * f₁ (s / 2) + s / 4 * deriv f₁ (s / 2) : ℝ) : ℂ)).smul
          hconj2)).add
        ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₂ s : ℂ)).smul hconj1)).sub
        ((by fun_prop : Continuous fun s : ℝ ↦
          Complex.I * ((f₂ (s / 2) + s / 2 * deriv f₂ (s / 2) : ℝ) : ℂ)).smul continuous_const)
    have hA_cont : Continuous fun s ↦
        exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) *
          errorKernelStd2Expanded f₁ f₂ H₁ H₂ s *
          NormedSpace.exp (-(Complex.I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) *
          NormedSpace.exp (-(Complex.I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) :=
      ((((continuous_exactPropagator_right hf1_c hf2_c H₁ H₂ h).mul
        (continuous_exp_neg_I_smul
          ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁)).mul
        hK_cont).mul
        (continuous_exp_neg_I_smul
          (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))) H₂)).mul
        (continuous_exp_neg_I_smul
          ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁)
    have hbound := norm_integral_apply_le_const hh hA_cont v (C := C * h ^ 2 * S) fun s hs ↦ by
      have hU_left : exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) ∈
          unitary (E →L[ℂ] E) :=
        (unitary (E →L[ℂ] E)).mul_mem
          (exactPropagator_mem_unitary hf1_c hf2_c hcomm.isSelfAdjoint_left hH₂ h s)
          (exp_neg_I_real_smul_mem_unitary hcomm.isSelfAdjoint_left _)
      rw [mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _),
        mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _),
        norm_unitary_mul_apply hU_left, mul_apply_eq_comp, mul_apply_eq_comp,
        expProdOp_two_H₂_H₁ H₁ H₂ _ _ v]
      have hk := norm_errorKernelStd2Expanded_apply_le hcomm hH₂ hH₂_le hM₀_pos hM₁ hM₂
        hf₁ hf₂ hh_small hf₀ hf₁' hf₂'' hs v
      have hC_eq : C * h ^ 2 * S =
          (5 * M₂ + 4 * M₀ * M₁ + 2 * M₀ ^ 3 +
            (3 * M₁ ^ 2 + 2 * M₀ * M₂ + 2 * M₀ ^ 2 * M₁) * κ +
            2 * M₀ * M₁ ^ 2 * κ ^ 2 + 1) * Q * S * h ^ 2 := by dsimp [C]; ring
      rw [hC_eq]
      exact hk.trans (by
        change (5 * M₂ + 4 * M₀ * M₁ + 2 * M₀ ^ 3 +
            (3 * M₁ ^ 2 + 2 * M₀ * M₂ + 2 * M₀ ^ 2 * M₁) * κ +
            2 * M₀ * M₁ ^ 2 * κ ^ 2) * Q * S * h ^ 2 ≤ _
        have hQSh2 : 0 ≤ Q * S * h ^ 2 := by positivity
        linarith)
    exact hbound.trans_eq (by ring)

/-- **Master uniform local vector-norm error bounds**: for nonnegative scalar bounds
`(M₀, M₁, M₂)` and commutator/potential bounds `(C₁, C₂, B₂)`, there exists a single constant
`C > 0` independent of the Hilbert space `E`, the operators `H₁, H₂, D₁`, the `C²` controls
`f₁, f₂`, the step size `h`, and the vector `v`, such that all four local vector-norm error bounds
hold simultaneously. -/
theorem vector_norm_local_error_uniform.{u} (M₀ M₁ M₂ C₁ C₂ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
          ∀ {h : ℝ}, 0 ≤ h → h * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            (∀ t ∈ Set.Icc 0 h, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂) →
            ∀ v : E,
              ‖stdTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 2 * (‖H₁ v‖ + ‖v‖) ∧
              ‖genTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 2 * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) ∧
              ‖stdTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 3 * (‖H₁ v‖ + ‖v‖) ∧
              ‖genTrotter2 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 3 * (‖H₁ v‖ + ‖v‖) := by
  obtain ⟨Cs1, hCs1, hs1⟩ := vector_norm_local_error_uniform_std1.{u} M₀ M₁ C₁ B₂ hM₀ hM₁ hC₁ hB₂
  obtain ⟨Cg1, _, hg1⟩ := vector_norm_local_error_uniform_gen1.{u} M₀ C₁ hM₀ hC₁
  obtain ⟨Cs2, _, hs2⟩ :=
    vector_norm_local_error_uniform_std2.{u} M₀ M₁ M₂ C₁ C₂ B₂ hM₀ hM₁ hM₂ hC₁ hC₂ hB₂
  obtain ⟨Cg2, _, hg2⟩ :=
    vector_norm_local_error_uniform_gen2.{u} M₀ M₁ C₁ C₂ B₂ hM₀ hM₁ hC₁ hC₂ hB₂
  let C := max (max Cs1 Cg1) (max Cs2 Cg2)
  have hC_pos : 0 < C := lt_of_lt_of_le hCs1 ((le_max_left Cs1 Cg1).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {h} hh hh_small
    hf₀ hf₁' hf₂'' v ↦ ?_⟩
  have hf1_1 : ContDiff ℝ 1 f₁ := hf₁.of_le (by decide)
  have hf2_1 : ContDiff ℝ 1 f₂ := hf₂.of_le (by decide)
  have hsmall_norm : h * M₀ * (C₁ + ‖H₂‖) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : C₁ + ‖H₂‖ ≤ C₁ + B₂) (mul_nonneg hh hM₀)
    linarith
  have hS : 0 ≤ ‖H₁ v‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSg : 0 ≤ Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖ := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hs1 hcomm hH₂ hH₂_le hf1_1 hf2_1 hh hh_small hf₀ hf₁' v).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left Cs1 Cg1).trans (le_max_left _ _)) (sq_nonneg h))
        hS
  · exact (hg1 hcomm hH₂ hf₁.continuous hf₂.continuous hh hsmall_norm hf₀ v).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right Cs1 Cg1).trans (le_max_left _ _)) (sq_nonneg h))
        hSg
  · exact (hs2 hcomm hH₂ hH₂_le hf₁ hf₂ hh hh_small hf₀ hf₁' hf₂'' v).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left Cs2 Cg2).trans (le_max_right _ _))
          (pow_nonneg hh 3)) hS
  · exact (hg2 hcomm hH₂ hH₂_le hf1_1 hf2_1 hh hh_small hf₀ hf₁' v).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right Cs2 Cg2).trans (le_max_right _ _))
          (pow_nonneg hh 3)) hS

end SecondOrderLocalBounds

end Papers.arxiv_2012_13105
