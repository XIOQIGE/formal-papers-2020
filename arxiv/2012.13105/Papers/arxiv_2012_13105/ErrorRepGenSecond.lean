module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.ErrorRepFirstOrder

/-!
# Second-Order Generalized Trotter Exact Error Representation

Formalization of Section 3.2 and Appendix B ( and )
for Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector
norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Second-order generalized Trotter error kernel**:
  `errorKernelGen2`, `errorKernelGen2_def`, `errorKernelGen2_apply`, `errorKernelGen2_eq_conj`.
- **Second-order generalized Trotter error representation**:
  `error_rep_gen2`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 3.2 and Appendix B:
  -  (`main.tex:468-477`, `1681-1753`): `error_rep_gen2`.
  -  (`main.tex:1566-1579`, `1699-1748`): `errorKernelGen2`,
    `errorKernelGen2_def`, `errorKernelGen2_apply`, `errorKernelGen2_eq_conj`.

## Formalization Notes

None. Both  and  hold verbatim as printed for `C¹`
scalar controls `f₁, f₂`.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Private Calculus and Algebraic Helpers -/

section Helpers

private lemma ad_comm_neg {B : Type*} [Ring B] (A₁ A₂ : B) : ad A₂ A₁ = -ad A₁ A₂ := by
  simp only [ad_apply]
  abel

private lemma hasDerivAt_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma hasDerivAt_comp_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u / 2)) ((1 / 2 : ℝ) * deriv f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_of_contDiff_one hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_integral_zero_to_self {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private lemma hasDerivAt_integral_zero_to_half {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..(τ / 2), f u) ((1 / 2 : ℝ) * f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_integral_zero_to_self hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_integral_half_to_self {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun τ ↦ ∫ u in (τ / 2)..τ, f u) (f s - (1 / 2 : ℝ) * f (s / 2)) s := by
  have hsplit : (fun τ ↦ ∫ u in (τ / 2)..τ, f u) =
      fun τ ↦ (∫ u in (0 : ℝ)..τ, f u) - (∫ u in (0 : ℝ)..(τ / 2), f u) := by
    ext τ
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable 0 (τ / 2)) (hf.intervalIntegrable (τ / 2) τ)
    linarith
  rw [hsplit]
  exact (hasDerivAt_integral_zero_to_self hf s).sub (hasDerivAt_integral_zero_to_half hf s)

private lemma integral_deriv_eq_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h : ℝ) :
    (∫ s in (0 : ℝ)..h, deriv f s) = f h - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_of_contDiff_one hf s)
    ((hf.continuous_deriv le_rfl).intervalIntegrable 0 h)

private lemma integral_deriv_div_two_eq_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h : ℝ) :
    (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..h, deriv f (s / 2)) = f (h / 2) - f 0 := by
  have hcont : Continuous fun s : ℝ ↦ (1 / 2 : ℝ) * deriv f (s / 2) :=
    continuous_const.mul ((hf.continuous_deriv le_rfl).comp (continuous_id.div_const 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_comp_div_two hf s) (hcont.intervalIntegrable 0 h)
  rw [intervalIntegral.integral_const_mul, zero_div] at hftc
  exact hftc

private lemma mul_smul_conj_sub_left {B : Type*} [Ring B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    {E Ep H : B} (hE : E * Ep = 1) (c : ℂ) :
    E * (c • (Ep * H * E - H)) = (c • H) * E - E * (c • H) := by
  rw [smul_sub, mul_sub, mul_smul_comm, ← mul_assoc E (Ep * H) E,
    ← mul_assoc E Ep H, hE, one_mul, smul_mul_assoc]

private lemma smul_conj_sub_mul_right {B : Type*} [Ring B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    {E Ep H : B} (hE : Ep * E = 1) (c : ℂ) :
    (c • (E * H * Ep - H)) * E = E * (c • H) - (c • H) * E := by
  rw [smul_sub, sub_mul, smul_mul_assoc, mul_assoc (E * H) Ep E, hE, mul_one,
    mul_smul_comm, smul_mul_assoc]

end Helpers

/-! ### Second-Order Generalized Trotter Error Representation -/

section ErrorGen2

/-- Exact error kernel `E_{g,2}(h)` for the second-order generalized Trotter formula. -/
noncomputable def errorKernelGen2 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  -(((h / 2) * f₁ 0 * (∫ s in (0 : ℝ)..h, deriv f₂ s) : ℝ) : ℂ) • ad H₁ H₂ +
  (((h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) : ℝ) : ℂ) • ad H₁ H₂ -
  (f₂ h : ℂ) • (∫ s in (0 : ℝ)..h,
    (((deriv f₁ s - (1 / 4 : ℝ) * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
      (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
        ad H₁ H₂ *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
  (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) • (∫ s in (0 : ℝ)..h,
    ((deriv f₂ s * (h - s) : ℝ) : ℂ) •
      (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        ad H₁ H₂ *
        NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))) -
  (Complex.I * (f₂ h : ℂ)) • (∫ s in (0 : ℝ)..h,
    (((f₁ s - (1 / 2 : ℝ) * f₁ (s / 2)) ^ 2 * (h - s) : ℝ) : ℂ) •
      (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
        ad H₁ (ad H₁ H₂) *
        NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
  (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) • (∫ s in (0 : ℝ)..h,
    ((f₂ s ^ 2 * (h - s) : ℝ) : ℂ) •
      (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        ad H₂ (ad H₂ H₁) *
        NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂)))

/-- Function-level unfolding of `errorKernelGen2`. -/
theorem errorKernelGen2_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelGen2 f₁ f₂ H₁ H₂ = fun h ↦
      -(((h / 2) * f₁ 0 * (∫ s in (0 : ℝ)..h, deriv f₂ s) : ℝ) : ℂ) • ad H₁ H₂ +
      (((h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) : ℝ) : ℂ) • ad H₁ H₂ -
      (f₂ h : ℂ) • (∫ s in (0 : ℝ)..h,
        (((deriv f₁ s - (1 / 4 : ℝ) * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
            ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
      (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) • (∫ s in (0 : ℝ)..h,
        ((deriv f₂ s * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
            ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))) -
      (Complex.I * (f₂ h : ℂ)) • (∫ s in (0 : ℝ)..h,
        (((f₁ s - (1 / 2 : ℝ) * f₁ (s / 2)) ^ 2 * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
            ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
      (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) • (∫ s in (0 : ℝ)..h,
        ((f₂ s ^ 2 * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
            ad H₂ (ad H₂ H₁) *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))) := by
  rfl

/-- Pointwise evaluation of `errorKernelGen2`. -/
@[simp, grind =]
theorem errorKernelGen2_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelGen2 f₁ f₂ H₁ H₂ h =
      -(((h / 2) * f₁ 0 * (∫ s in (0 : ℝ)..h, deriv f₂ s) : ℝ) : ℂ) • ad H₁ H₂ +
      (((h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) : ℝ) : ℂ) • ad H₁ H₂ -
      (f₂ h : ℂ) • (∫ s in (0 : ℝ)..h,
        (((deriv f₁ s - (1 / 4 : ℝ) * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
            ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
      (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) • (∫ s in (0 : ℝ)..h,
        ((deriv f₂ s * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
            ad H₁ H₂ *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))) -
      (Complex.I * (f₂ h : ℂ)) • (∫ s in (0 : ℝ)..h,
        (((f₁ s - (1 / 2 : ℝ) * f₁ (s / 2)) ^ 2 * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
            ad H₁ (ad H₁ H₂) *
            NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁))) +
      (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) • (∫ s in (0 : ℝ)..h,
        ((f₂ s ^ 2 * (h - s) : ℝ) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
            ad H₂ (ad H₂ H₁) *
            NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂))) := by
  rfl

/-- Equivalence between `errorKernelGen2` and its unexpanded
exponential-conjugation form for `C¹` scalar controls `f₁, f₂`. -/
theorem errorKernelGen2_eq_conj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (H₁ H₂ : B) (h : ℝ) :
    errorKernelGen2 f₁ f₂ H₁ H₂ h =
      (Complex.I * (f₂ h : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (h / 2)..h, f₁ u : ℝ) : ℂ)) • H₁) * H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (h / 2)..h, f₁ u : ℝ) : ℂ)) • H₁) - H₂) -
      (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) •
        (NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) * H₁ *
          NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..h, f₂ u : ℝ) : ℂ)) • H₂) - H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf₁_c := hf₁.continuous
  have hf₂_c := hf₂.continuous
  have hdf₁_c := hf₁.continuous_deriv le_rfl
  have hdf₂_c := hf₂.continuous_deriv le_rfl
  let g₁ : ℝ → ℝ := fun s ↦ ∫ u in (s / 2)..s, f₁ u
  let g₁' : ℝ → ℝ := fun s ↦ f₁ s - (1 / 2 : ℝ) * f₁ (s / 2)
  let g₁'' : ℝ → ℝ := fun s ↦ deriv f₁ s - (1 / 4 : ℝ) * deriv f₁ (s / 2)
  have hg₁ : ∀ s, HasDerivAt g₁ (g₁' s) s := hasDerivAt_integral_half_to_self hf₁_c
  have hg₁' : ∀ s, HasDerivAt g₁' (g₁'' s) s := fun s ↦ by
    refine ((hasDerivAt_of_contDiff_one hf₁ s).sub
      ((hasDerivAt_comp_div_two hf₁ s).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    simp only [g₁'']
    ring
  have hg₁''_c : Continuous g₁'' :=
    hdf₁_c.sub (continuous_const.mul (hdf₁_c.comp (continuous_id.div_const 2)))
  have htay₁ := exp_I_smul_conj_taylor_two hg₁ hg₁' hg₁''_c (by simp [g₁]) H₁ H₂ h
  let g₂ : ℝ → ℝ := fun s ↦ -(∫ u in (0 : ℝ)..s, f₂ u)
  let g₂' : ℝ → ℝ := fun s ↦ -f₂ s
  let g₂'' : ℝ → ℝ := fun s ↦ -deriv f₂ s
  have hg₂ : ∀ s, HasDerivAt g₂ (g₂' s) s := fun s ↦ (hasDerivAt_integral_zero_to_self hf₂_c s).neg
  have hg₂' : ∀ s, HasDerivAt g₂' (g₂'' s) s := fun s ↦ (hasDerivAt_of_contDiff_one hf₂ s).neg
  have htay₂ := exp_I_smul_conj_taylor_two hg₂ hg₂' hdf₂_c.neg (by simp [g₂]) H₂ H₁ h
  have hI₁ : (Complex.I * (f₂ h : ℂ)) •
      (∫ s in (0 : ℝ)..h, (Complex.I * ((g₁'' s * (h - s) : ℝ) : ℂ)) •
        expConj H₁ (g₁ s) (ad H₁ H₂)) =
      -((f₂ h : ℂ) • (∫ s in (0 : ℝ)..h,
        ((g₁'' s * (h - s) : ℝ) : ℂ) • expConj H₁ (g₁ s) (ad H₁ H₂))) := by
    have hint : (∫ s in (0 : ℝ)..h, (Complex.I * ((g₁'' s * (h - s) : ℝ) : ℂ)) •
          expConj H₁ (g₁ s) (ad H₁ H₂)) =
        Complex.I • (∫ s in (0 : ℝ)..h,
          ((g₁'' s * (h - s) : ℝ) : ℂ) • expConj H₁ (g₁ s) (ad H₁ H₂)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [mul_smul]
    rw [hint, smul_smul, ← neg_smul]
    congr 1
    calc Complex.I * (f₂ h : ℂ) * Complex.I
        = (Complex.I * Complex.I) * (f₂ h : ℂ) := by ring
      _ = -(f₂ h : ℂ) := by rw [Complex.I_mul_I]; ring
  have hI₂ : (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) •
      (∫ s in (0 : ℝ)..h, (Complex.I * ((g₂'' s * (h - s) : ℝ) : ℂ)) •
        expConj H₂ (g₂ s) (ad H₂ H₁)) =
      -((((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) • (∫ s in (0 : ℝ)..h,
        ((deriv f₂ s * (h - s) : ℝ) : ℂ) • expConj H₂ (g₂ s) (ad H₁ H₂))) := by
    have hint : (∫ s in (0 : ℝ)..h, (Complex.I * ((g₂'' s * (h - s) : ℝ) : ℂ)) •
          expConj H₂ (g₂ s) (ad H₂ H₁)) =
        Complex.I • (∫ s in (0 : ℝ)..h,
          ((deriv f₂ s * (h - s) : ℝ) : ℂ) • expConj H₂ (g₂ s) (ad H₁ H₂)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [g₂'', ad_comm_neg H₁ H₂, expConj_neg_right, neg_mul, Complex.ofReal_neg,
        mul_neg, smul_neg, neg_smul, neg_neg, mul_smul]
    rw [hint, smul_smul, ← neg_smul]
    congr 1
    calc Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) * Complex.I
        = (Complex.I * Complex.I) * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) := by ring
      _ = -(((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  have hI₃ : (∫ s in (0 : ℝ)..h,
        ((g₂' s ^ 2 * (h - s) : ℝ) : ℂ) • expConj H₂ (g₂ s) (ad H₂ (ad H₂ H₁))) =
      ∫ s in (0 : ℝ)..h,
        ((f₂ s ^ 2 * (h - s) : ℝ) : ℂ) • expConj H₂ (g₂ s) (ad H₂ (ad H₂ H₁)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [g₂', neg_sq]
  have hlin : (Complex.I * (f₂ h : ℂ)) • ((Complex.I * ((h * g₁' 0 : ℝ) : ℂ)) • ad H₁ H₂) -
      (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) •
        ((Complex.I * ((h * g₂' 0 : ℝ) : ℂ)) • ad H₂ H₁) =
      -(((h / 2) * f₁ 0 * (∫ s in (0 : ℝ)..h, deriv f₂ s) : ℝ) : ℂ) • ad H₁ H₂ +
      (((h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) : ℝ) : ℂ) • ad H₁ H₂ := by
    have hftc₂ := integral_deriv_eq_sub hf₂ h
    have hftc₁ := integral_deriv_div_two_eq_sub hf₁ h
    have hreal : -((h / 2) * f₁ 0 * f₂ h) + (h / 2) * f₁ (h / 2) * f₂ 0 =
        -((h / 2) * f₁ 0 * (∫ s in (0 : ℝ)..h, deriv f₂ s)) +
        (h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) := by
      rw [hftc₂]
      have h2 : (h / 4) * f₂ 0 * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2)) =
          (h / 2) * f₂ 0 * ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..h, deriv f₁ (s / 2))) := by ring
      rw [h2, hftc₁]
      ring
    rw [ad_comm_neg H₁ H₂, smul_neg, smul_neg, sub_neg_eq_add, smul_smul, smul_smul,
      ← add_smul, ← add_smul]
    congr 1
    simp only [g₁', g₂', zero_div]
    have hc : Complex.I * (f₂ h : ℂ) * (Complex.I * ((h * (f₁ 0 - (1 / 2 : ℝ) * f₁ 0) : ℝ) : ℂ)) +
        Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ) *
          (Complex.I * ((h * -f₂ 0 : ℝ) : ℂ)) =
        ((-(h / 2 * f₁ 0 * f₂ h) + h / 2 * f₁ (h / 2) * f₂ 0 : ℝ) : ℂ) := by
      push_cast
      have hII : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      calc Complex.I * (f₂ h : ℂ) *
              (Complex.I * ((h : ℂ) * ((f₁ 0 : ℂ) - (1 / 2 : ℂ) * (f₁ 0 : ℂ)))) +
            Complex.I * ((1 / 2 : ℂ) * (f₁ (h / 2) : ℂ)) *
              (Complex.I * ((h : ℂ) * -(f₂ 0 : ℂ)))
          = (Complex.I * Complex.I) *
              ((h : ℂ) / 2 * (f₁ 0 : ℂ) * (f₂ h : ℂ) -
                (h : ℂ) / 2 * (f₁ (h / 2) : ℂ) * (f₂ 0 : ℂ)) := by ring
        _ = -((h : ℂ) / 2 * (f₁ 0 : ℂ) * (f₂ h : ℂ)) +
              (h : ℂ) / 2 * (f₁ (h / 2) : ℂ) * (f₂ 0 : ℂ) := by rw [hII]; ring
    rw [hc, hreal]
    push_cast
    ring
  have hRHS : (Complex.I * (f₂ h : ℂ)) • (expConj H₁ (g₁ h) H₂ - H₂) -
      (Complex.I * (((1 / 2 : ℝ) * f₁ (h / 2) : ℝ) : ℂ)) • (expConj H₂ (g₂ h) H₁ - H₁) =
      errorKernelGen2 f₁ f₂ H₁ H₂ h := by
    rw [htay₁, htay₂, smul_sub, smul_add, smul_sub, smul_add, hI₁, hI₂, hI₃]
    have hsplit : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : B,
        a₁ + b₁ - c₁ - (a₂ + b₂ - c₂) = (a₁ - a₂) + b₁ - b₂ - c₁ + c₂ := fun _ _ _ _ _ _ ↦ by abel
    rw [hsplit, hlin]
    simp only [g₂, expConj_neg]
    simp only [errorKernelGen2_apply, g₁, g₁', g₁'', expConj_def]
    abel
  rw [← hRHS]
  simp only [g₂, expConj_neg]
  simp only [g₁, expConj_def]

/-- **Error representation of the second-order generalized Trotter formula**: for `C¹` scalar
controls `f₁, f₂` and `0 ≤ h`,
`genTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
  ∫ s in 0..h, exactPropagator f₁ f₂ H₁ H₂ h s * exp(-I (∫_{s/2}^s f₁) H₁) *
    errorKernelGen2 f₁ f₂ H₁ H₂ s * exp(-I (∫₀ˢ f₂) H₂) * exp(-I (∫₀^{s/2} f₁) H₁)`. -/
theorem error_rep_gen2 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (H₁ H₂ : B)
    {h : ℝ} (hh : 0 ≤ h) :
    genTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      ∫ s in (0 : ℝ)..h,
        exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((∫ u in (s / 2)..s, f₁ u : ℝ) : ℂ)) • H₁) *
          errorKernelGen2 f₁ f₂ H₁ H₂ s *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..(s / 2), f₁ u : ℝ) : ℂ)) • H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf₁_c := hf₁.continuous
  have hf₂_c := hf₂.continuous
  let g₁ : ℝ → ℝ := fun s ↦ ∫ u in (s / 2)..s, f₁ u
  let g₂ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, f₂ u
  let g₃ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..(s / 2), f₁ u
  have hg₁ : ∀ s, HasDerivAt g₁ (f₁ s - (1 / 2 : ℝ) * f₁ (s / 2)) s :=
    hasDerivAt_integral_half_to_self hf₁_c
  have hg₂ : ∀ s, HasDerivAt g₂ (f₂ s) s := hasDerivAt_integral_zero_to_self hf₂_c
  have hg₃ : ∀ s, HasDerivAt g₃ ((1 / 2 : ℝ) * f₁ (s / 2)) s :=
    hasDerivAt_integral_zero_to_half hf₁_c
  have hg₁_c : Continuous g₁ := continuous_iff_continuousAt.mpr fun s ↦ (hg₁ s).continuousAt
  have hg₂_c : Continuous g₂ := continuous_iff_continuousAt.mpr fun s ↦ (hg₂ s).continuousAt
  have hg₃_c : Continuous g₃ := continuous_iff_continuousAt.mpr fun s ↦ (hg₃ s).continuousAt
  let U_tilde : ℝ → B := fun τ ↦ genTrotter2 f₁ f₂ H₁ H₂ τ 0
  let R : ℝ → B := fun s ↦
    NormedSpace.exp (-(Complex.I * ((g₁ s : ℝ) : ℂ)) • H₁) *
      errorKernelGen2 f₁ f₂ H₁ H₂ s *
      NormedSpace.exp (-(Complex.I * ((g₂ s : ℝ) : ℂ)) • H₂) *
      NormedSpace.exp (-(Complex.I * ((g₃ s : ℝ) : ℂ)) • H₁)
  have hK_cont : Continuous (fun s ↦ errorKernelGen2 f₁ f₂ H₁ H₂ s) := by
    simp_rw [errorKernelGen2_eq_conj hf₁ hf₂ H₁ H₂, ← expConj_def, ← expConj_neg]
    have hc₁ : Continuous fun s : ℝ ↦ Complex.I * (f₂ s : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hf₂_c)
    have hc₂ : Continuous fun s : ℝ ↦ Complex.I * (((1 / 2 : ℝ) * f₁ (s / 2) : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hf₁_c.comp (continuous_id.div_const 2))))
    exact (hc₁.smul ((continuous_expConj hg₁_c H₁ H₂).sub continuous_const)).sub
      (hc₂.smul ((continuous_expConj hg₂_c.neg H₂ H₁).sub continuous_const))
  have hR_cont : Continuous R :=
    (((continuous_exp_neg_I_smul hg₁_c H₁).mul hK_cont).mul
      (continuous_exp_neg_I_smul hg₂_c H₂)).mul
      (continuous_exp_neg_I_smul hg₃_c H₁)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt U_tilde (controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ) τ := fun τ _ ↦ by
    have hU_eq : U_tilde =
        ((fun t ↦ NormedSpace.exp (-(Complex.I * ((g₁ t : ℝ) : ℂ)) • H₁)) *
          (fun t ↦ NormedSpace.exp (-(Complex.I * ((g₂ t : ℝ) : ℂ)) • H₂))) *
          (fun t ↦ NormedSpace.exp (-(Complex.I * ((g₃ t : ℝ) : ℂ)) • H₁)) := by
      ext t
      simp [U_tilde, genTrotter2_def, g₁, g₂, g₃]
    rw [hU_eq]
    refine (((hasDerivAt_exp_neg_I_smul (hg₁ τ) H₁).mul
      (hasDerivAt_exp_neg_I_smul (hg₂ τ) H₂)).mul
      (hasDerivAt_exp_neg_I_smul (hg₃ τ) H₁)).congr_deriv ?_
    dsimp only [R]
    simp only [Pi.mul_apply]
    rw [controlGenerator_apply, errorKernelGen2_eq_conj hf₁ hf₂ H₁ H₂ τ]
    set E₁ := NormedSpace.exp (-(Complex.I * ((g₁ τ : ℝ) : ℂ)) • H₁)
    set E₁p := NormedSpace.exp ((Complex.I * ((g₁ τ : ℝ) : ℂ)) • H₁)
    set E₂ := NormedSpace.exp (-(Complex.I * ((g₂ τ : ℝ) : ℂ)) • H₂)
    set E₂p := NormedSpace.exp ((Complex.I * ((g₂ τ : ℝ) : ℂ)) • H₂)
    set E₃ := NormedSpace.exp (-(Complex.I * ((g₃ τ : ℝ) : ℂ)) • H₁)
    have h1 : E₁ * ((Complex.I * (f₂ τ : ℂ)) • (E₁p * H₂ * E₁ - H₂)) =
        (Complex.I * (f₂ τ : ℂ)) • H₂ * E₁ - E₁ * (Complex.I * (f₂ τ : ℂ)) • H₂ :=
      mul_smul_conj_sub_left (H := H₂) (exp_neg_I_smul_mul_pos H₁ (g₁ τ))
        (Complex.I * (f₂ τ : ℂ))
    have h2 : ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • (E₂ * H₁ * E₂p - H₁)) * E₂ =
        E₂ * ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) -
        ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * E₂ :=
      smul_conj_sub_mul_right (H := H₁) (exp_I_smul_mul_neg H₂ (g₂ τ))
        (Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ))
    have h3 : E₁ * H₁ = H₁ * E₁ := exp_neg_I_smul_mul_self H₁ (g₁ τ)
    have h4 : E₁ * (((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • (E₂ * H₁ * E₂p - H₁)) *
          E₂) =
        E₁ * E₂ * ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) -
        ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * E₁ * E₂ := by
      rw [h2, mul_sub, ← mul_assoc E₁ E₂, ← mul_assoc E₁ _ E₂]
      congr 1
      rw [mul_smul_comm, h3, ← smul_mul_assoc]
    have hR_eq : E₁ * ((Complex.I * (f₂ τ : ℂ)) • (E₁p * H₂ * E₁ - H₂) -
          (Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • (E₂ * H₁ * E₂p - H₁)) * E₂ * E₃ =
        ((Complex.I * (f₂ τ : ℂ)) • H₂ * E₁ - E₁ * (Complex.I * (f₂ τ : ℂ)) • H₂) * E₂ * E₃ -
        (E₁ * E₂ * ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) -
          ((Complex.I * (((1 / 2 : ℝ) * f₁ (τ / 2) : ℝ) : ℂ)) • H₁) * E₁ * E₂) * E₃ := by
      rw [mul_sub, sub_mul, sub_mul, h1, mul_assoc E₁ _ E₂, h4]
    rw [hR_eq]
    simp only [Complex.ofReal_sub, mul_sub, neg_sub, sub_smul, sub_mul, add_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    noncomm_ring
    module
  have hsub := exactPropagator_sub_of_hasDerivAt hf₁_c hf₂_c H₁ H₂ hh
    (by simp [U_tilde, genTrotter2_def]) hR_cont.continuousOn hderiv
  simpa only [U_tilde, R, g₁, g₂, g₃, mul_assoc] using hsub

end ErrorGen2

end Papers.arxiv_2012_13105
