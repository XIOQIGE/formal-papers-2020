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
public import Papers.arxiv_2012_13105.VectorNormBounds

/-!
# First-Order Local Vector-Norm Error Bounds and Exchange Helpers

Formalization of the first-order parts of Section 5.2
(, `main.tex:813-833`) of Dong An, Di Fang,
and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector norm scaling*
(`arXiv:2012.13105v1`), together with the shared unitary-integral and exponential-product exchange
estimates reused for the second-order local vector-norm bounds in `VectorNormLocalSecond`.

## Main declarations

- **Step-size cap and uniform exchange constants**:
  `vectorNormStepCap`, `vectorNormExchangeBound₁`, `vectorNormExchangeBound`, together with their
  unfolding, positivity, and monotonicity lemmas.
- **Unitary-integral and exponential-product vector-norm estimates**:
  `norm_integral_apply_le_const`, `norm_integral_smul_const_le_sq`,
  `norm_integral_expConj_pos_le`, `norm_integral_expConj_pos_le_sq`,
  `norm_integral_expConj_neg_le_sq`, `norm_H₁_expProd_le`, `norm_H₂_expProd_le`,
  `norm_comm_expProd_le`, `norm_comm2_lap_expProd_le`, `norm_comm2_pot_expProd_le`,
  `norm_comm2_pot_alt_expProd_le`, `schemes_eq_exact_of_zero_controls`.
- **First-order uniform local vector-norm error bounds
  (, Parts 1–2)**:
  `vector_norm_local_error_uniform_std1`, `vector_norm_local_error_uniform_gen1`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 5.2
  (, `main.tex:813-833`):
  - First-order standard Trotter local bound: `vector_norm_local_error_uniform_std1`.
  - First-order generalized Trotter local bound (with sharper square-root factor):
    `vector_norm_local_error_uniform_gen1`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Unitary, Integral, and Exponential-Product Vector-Norm Helpers -/

section LocalHelpers

/-- Left multiplication by a unitary continuous linear operator preserves vector norms. -/
theorem norm_unitary_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (T : E →L[ℂ] E) (v : E) :
    ‖(U * T) v‖ = ‖T v‖ := by
  rw [mul_apply_eq_comp]
  exact ContinuousLinearMap.norm_map_of_mem_unitary hU (T v)

/-- For a self-adjoint operator `A` and real scalar `r`, `exp ((I * r) • A)` is unitary. -/
theorem exp_I_real_smul_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hA.star_eq, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, mul_comm (r : ℂ), neg_mul, neg_smul]

/-- For a self-adjoint operator `A` and real scalar `r`, `exp (-(I * r) • A)` is unitary. -/
theorem exp_neg_I_real_smul_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) := by
  have heq : -(Complex.I * (r : ℂ)) = Complex.I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [heq]
  exact exp_I_real_smul_mem_unitary hA (-r)

/-- Pointwise norm bound on an operator-valued interval integral applied to a fixed vector `v`. -/
theorem norm_integral_apply_le_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : ℝ → (E →L[ℂ] E)} {a b C : ℝ} (hab : a ≤ b)
    (hA : Continuous A) (v : E) (hbound : ∀ s ∈ Set.Icc a b, ‖A s v‖ ≤ C) :
    ‖(∫ s in a..b, A s) v‖ ≤ C * (b - a) := by
  let : NormedSpace ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  let : NormedSpace ℝ E := .restrictScalars ℝ ℂ E
  let L : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  have happ : (∫ s in a..b, A s) v = ∫ s in a..b, A s v :=
    (L.intervalIntegral_comp_comm (hA.intervalIntegrable a b)).symm
  rw [happ]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := fun s ↦ A s v) fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs
      exact hbound s (Set.Ioc_subset_Icc_self hs)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hle

/-- Quadratic-in-`h` vector-norm bound for a scalar-weighted constant operator integral. -/
theorem norm_integral_smul_const_le_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (X : E →L[ℂ] E) {c : ℝ → ℂ} (hc : Continuous c)
    {h s M : ℝ} (hs : s ∈ Set.Icc 0 h) (hM : 0 ≤ M) (w : E)
    (hbound : ∀ τ ∈ Set.Icc 0 s, ‖c τ‖ * ‖X w‖ ≤ M * h) :
    ‖(∫ τ in (0 : ℝ)..s, c τ • X) w‖ ≤ M * h ^ 2 := by
  let : NormedSpace ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hle := norm_integral_apply_le_const (A := fun τ ↦ c τ • X) hs.1
    (hc.smul continuous_const) w fun τ hτ ↦ by
      rw [smul_apply, norm_smul]
      exact hbound τ hτ
  have hh : 0 ≤ h := hs.1.trans hs.2
  calc ‖(∫ τ in (0 : ℝ)..s, c τ • X) w‖
      ≤ M * h * (s - 0) := hle
    _ ≤ M * h * h := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM hh)
    _ = M * h ^ 2 := by ring

/-- Vector-norm bound for an integral of `exp(I g(τ) A) X exp(-I g(τ) A)` weighted by `c(τ)`. -/
theorem norm_integral_expConj_pos_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A X : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {c : ℝ → ℂ} (hc : Continuous c) {g : ℝ → ℝ} (hg : Continuous g) {s M : ℝ} (hs : 0 ≤ s)
    (w : E)
    (hbound : ∀ τ ∈ Set.Icc 0 s,
      ‖c τ‖ * ‖X (NormedSpace.exp ((Complex.I * ((-g τ : ℝ) : ℂ)) • A) w)‖ ≤ M) :
    ‖(∫ τ in (0 : ℝ)..s, c τ •
      (NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A) * X *
        NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A))) w‖ ≤ M * s := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hcont : Continuous fun τ ↦ c τ •
      (NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A) * X *
        NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A)) := by
    simp_rw [← expConj_def]
    exact hc.smul (continuous_expConj hg A X)
  have hle := norm_integral_apply_le_const hs hcont w fun τ hτ ↦ by
    rw [smul_apply, norm_smul, mul_assoc,
      norm_unitary_mul_apply (exp_I_real_smul_mem_unitary hA (g τ)), mul_apply_eq_comp]
    have hneg : -(Complex.I * (g τ : ℂ)) = Complex.I * ((-g τ : ℝ) : ℂ) := by push_cast; ring
    rw [hneg]
    exact hbound τ hτ
  simpa only [sub_zero] using hle

/-- Quadratic-in-`h` version of `norm_integral_expConj_pos_le` for `s ∈ [0, h]`. -/
theorem norm_integral_expConj_pos_le_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A X : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {c : ℝ → ℂ} (hc : Continuous c) {g : ℝ → ℝ} (hg : Continuous g) {h s M : ℝ}
    (hs : s ∈ Set.Icc 0 h) (hM : 0 ≤ M) (w : E)
    (hbound : ∀ τ ∈ Set.Icc 0 s,
      ‖c τ‖ * ‖X (NormedSpace.exp ((Complex.I * ((-g τ : ℝ) : ℂ)) • A) w)‖ ≤ M * h) :
    ‖(∫ τ in (0 : ℝ)..s, c τ •
      (NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A) * X *
        NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A))) w‖ ≤ M * h ^ 2 := by
  have hh : 0 ≤ h := hs.1.trans hs.2
  calc _ ≤ M * h * s := norm_integral_expConj_pos_le hA hc hg hs.1 w hbound
    _ ≤ M * h * h := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM hh)
    _ = M * h ^ 2 := by ring

/-- Quadratic-in-`h` vector-norm bound for an integral of
`exp(-I g(τ) A) X exp(I g(τ) A)` weighted by `c(τ)`. -/
theorem norm_integral_expConj_neg_le_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A X : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {c : ℝ → ℂ} (hc : Continuous c) {g : ℝ → ℝ} (hg : Continuous g) {h s M : ℝ}
    (hs : s ∈ Set.Icc 0 h) (hM : 0 ≤ M) (w : E)
    (hbound : ∀ τ ∈ Set.Icc 0 s,
      ‖c τ‖ * ‖X (NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A) w)‖ ≤ M * h) :
    ‖(∫ τ in (0 : ℝ)..s, c τ •
      (NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A) * X *
        NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A))) w‖ ≤ M * h ^ 2 := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hcont : Continuous fun τ ↦ c τ •
      (NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A) * X *
        NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A)) := by
    simp_rw [← expConj_neg]
    exact hc.smul (continuous_expConj hg.neg A X)
  have hle := norm_integral_apply_le_const hs.1 hcont w fun τ hτ ↦ by
    rw [smul_apply, norm_smul, mul_assoc,
      norm_unitary_mul_apply (exp_neg_I_real_smul_mem_unitary hA (g τ)), mul_apply_eq_comp]
    exact hbound τ hτ
  have hh : 0 ≤ h := hs.1.trans hs.2
  calc _ ≤ M * h * (s - 0) := hle
    _ ≤ M * h * h := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM hh)
    _ = M * h ^ 2 := by ring

/-- Scalar interval-integral bound from a uniform pointwise bound on `[a, b]`. -/
theorem abs_integral_le_mul {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hbound : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    |∫ t in a..b, f t| ≤ M * (b - a) := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := f) fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using hbound t (Set.Ioc_subset_Icc_self ht)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hle

/-- Continuity of `s ↦ ∫ u in 0..s, f u` for continuous `f : ℝ → ℝ`. -/
theorem continuous_integral_zero_to_self {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u :=
  continuous_iff_continuousAt.mpr fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt

/-- Continuity of `s ↦ ∫ u in (s/2)..s, f u` for continuous `f : ℝ → ℝ`. -/
theorem continuous_integral_half_to_self {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ ↦ ∫ u in (s / 2)..s, f u := by
  have hsplit : (fun s : ℝ ↦ ∫ u in (s / 2)..s, f u) =
      fun s ↦ (∫ u in (0 : ℝ)..s, f u) - (∫ u in (0 : ℝ)..(s / 2), f u) := by
    ext s
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable 0 (s / 2)) (hf.intervalIntegrable (s / 2) s)
    linarith
  rw [hsplit]
  have hc := continuous_integral_zero_to_self hf
  exact hc.sub (hc.comp (continuous_id.div_const 2))

/-- Continuity of `s ↦ exactPropagator f₁ f₂ H₁ H₂ h s` in the right time variable. -/
theorem continuous_exactPropagator_right {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (h : ℝ) : Continuous fun s ↦ exactPropagator f₁ f₂ H₁ H₂ h s :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_exactPropagator_right hf₁ hf₂ H₁ H₂ h s).continuousAt

/-- Continuity of `t ↦ exactPropagator f₁ f₂ H₁ H₂ t s` in the left time variable. -/
theorem continuous_exactPropagator_left {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (s : ℝ) : Continuous fun t ↦ exactPropagator f₁ f₂ H₁ H₂ t s :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exactPropagator_left hf₁ hf₂ H₁ H₂ t s).continuousAt

private lemma norm_I_mul_ofReal (r : ℝ) : ‖Complex.I * (r : ℂ)‖ = |r| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ a + b := by
  have hsq : Real.sqrt (a * b) ^ 2 ≤ (a + b) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg ha hb)).2

/-- Prepending one exponential factor to an `expProdOp` product. -/
theorem expProdOp_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (K : ℕ) (b : Bool) (l : Fin K → Bool) (r : ℝ) (ξ : Fin K → ℝ) (v : E) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • (if b then H₁ else H₂))
      (expProdOp H₁ H₂ K l ξ 1 v) =
      expProdOp H₁ H₂ (K + 1) (Fin.cons b l) (Fin.cons r ξ) 1 v := by
  rw [expProdOp_succ, mul_apply_eq_comp]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul]

/-- Rewriting a single exponential `exp(-(I * r) • H₁) v` as a length-1 `expProdOp`. -/
theorem expProdOp_one_H₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (r : ℝ) (v : E) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • H₁) v =
      expProdOp H₁ H₂ 1 ![true] ![-r] 1 v := by
  rw [expProdOp_one]
  have hneg : -(Complex.I * (r : ℂ)) = Complex.I * ((1 * -r : ℝ) : ℂ) := by push_cast; ring
  simp only [Matrix.cons_val_zero, ↓reduceIte, hneg]

/-- Rewriting a two-factor product `exp(-(I * r₂) • H₂) (exp(-(I * r₁) • H₁) v)` as a
length-2 `expProdOp`. -/
theorem expProdOp_two_H₂_H₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (r₂ r₁ : ℝ) (v : E) :
    NormedSpace.exp (-(Complex.I * (r₂ : ℂ)) • H₂)
      (NormedSpace.exp (-(Complex.I * (r₁ : ℂ)) • H₁) v) =
      expProdOp H₁ H₂ 2 ![false, true] ![-r₂, -r₁] 1 v := by
  rw [expProdOp_two, mul_apply_eq_comp]
  have h1 : -(Complex.I * (r₁ : ℂ)) = Complex.I * ((1 * -r₁ : ℝ) : ℂ) := by push_cast; ring
  have h2 : -(Complex.I * (r₂ : ℂ)) = Complex.I * ((1 * -r₂ : ℝ) : ℂ) := by push_cast; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Bool.false_eq_true, ↓reduceIte, h1, h2]

/-- Explicit upper bound `(2 M₀ (C₁ + B₂))⁻¹` on the step size `h` (defined to be `0` when
`M₀ * (C₁ + B₂) = 0`) used to absorb higher powers of `h` in local vector-norm error estimates. -/
noncomputable def vectorNormStepCap (M₀ C₁ B₂ : ℝ) : ℝ :=
  if M₀ * (C₁ + B₂) = 0 then 0 else (2 * M₀ * (C₁ + B₂))⁻¹

/-- Definition unfolding of `vectorNormStepCap`. -/
theorem vectorNormStepCap_def (M₀ C₁ B₂ : ℝ) :
    vectorNormStepCap M₀ C₁ B₂ =
      if M₀ * (C₁ + B₂) = 0 then 0 else (2 * M₀ * (C₁ + B₂))⁻¹ := by rfl

/-- Nonnegativity of `vectorNormStepCap`. -/
theorem vectorNormStepCap_nonneg {M₀ C₁ B₂ : ℝ} (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) :
    0 ≤ vectorNormStepCap M₀ C₁ B₂ := by
  rw [vectorNormStepCap_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Whenever `M₀ > 0`, `C₁ + B₂ > 0`, and `h * M₀ * (C₁ + B₂) ≤ 1 / 2`, we have
`h ≤ vectorNormStepCap M₀ C₁ B₂`. -/
theorem h_le_vectorNormStepCap {h M₀ C₁ B₂ : ℝ} (hM₀ : 0 < M₀) (hCB : 0 < C₁ + B₂)
    (hh_small : h * M₀ * (C₁ + B₂) ≤ 1 / 2) :
    h ≤ vectorNormStepCap M₀ C₁ B₂ := by
  have hpos : 0 < M₀ * (C₁ + B₂) := mul_pos hM₀ hCB
  have heq : vectorNormStepCap M₀ C₁ B₂ = (2 * M₀ * (C₁ + B₂))⁻¹ := by
    rw [vectorNormStepCap_def]
    simp only [hpos.ne', ↓reduceIte]
  rw [heq, inv_eq_one_div, le_div_iff₀ (by positivity)]
  linarith

/-- If both controls `f₁, f₂` vanish identically on `[0, h]`, then the exact propagator and all
four Trotter schemes equal the identity operator `1`. -/
theorem schemes_eq_exact_of_zero_controls {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : E →L[ℂ] E) {h : ℝ} (hh : 0 ≤ h)
    (h0 : ∀ t ∈ Set.Icc 0 h, f₁ t = 0 ∧ f₂ t = 0) :
    exactPropagator f₁ f₂ H₁ H₂ h 0 = 1 ∧
    stdTrotter1 f₁ f₂ H₁ H₂ h 0 = 1 ∧
    genTrotter1 f₁ f₂ H₁ H₂ h 0 = 1 ∧
    stdTrotter2 f₁ f₂ H₁ H₂ h 0 = 1 ∧
    genTrotter2 f₁ f₂ H₁ H₂ h 0 = 1 := by
  have hexact : exactPropagator f₁ f₂ H₁ H₂ h 0 = 1 := by
    have hsub := exactPropagator_sub_of_hasDerivAt hf₁ hf₂ H₁ H₂ hh
      (U_tilde := fun _ ↦ (1 : E →L[ℂ] E)) (R := fun _ ↦ (0 : E →L[ℂ] E)) rfl continuousOn_const
      fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := h0 τ hτ
        simpa [controlGenerator_apply, h1, h2] using hasDerivAt_const τ (1 : E →L[ℂ] E)
    simp only [mul_zero, intervalIntegral.integral_zero] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hh_mem : h ∈ Set.Icc (0 : ℝ) h := ⟨hh, le_rfl⟩
  have hmid_mem : h / 2 ∈ Set.Icc (0 : ℝ) h := ⟨by linarith, by linarith⟩
  have hint_zero : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ h →
      (∫ s in a..b, f₁ s) = 0 ∧ (∫ s in a..b, f₂ s) = 0 := by
    intro a b ha hab hb
    constructor
    · rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab] at hs
      exact (h0 s ⟨ha.trans hs.1, hs.2.trans hb⟩).1
    · rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab] at hs
      exact (h0 s ⟨ha.trans hs.1, hs.2.trans hb⟩).2
  have hi0h := hint_zero le_rfl hh le_rfl
  have hi0m := hint_zero le_rfl (by linarith : (0 : ℝ) ≤ h / 2) (by linarith)
  have himh := hint_zero (by linarith : (0 : ℝ) ≤ h / 2) (by linarith) le_rfl
  refine ⟨hexact, ?_, ?_, ?_, ?_⟩
  · simp [stdTrotter1_def, (h0 h hh_mem).1, (h0 h hh_mem).2]
  · simp [genTrotter1_def, hi0h.1, hi0h.2]
  · simp [stdTrotter2_def, (h0 _ hmid_mem).1, (h0 _ hmid_mem).2]
  · simp [genTrotter2_def, hi0h.2, hi0m.1, himh.1]

/-- Uniform first-order exchange constant `16 + B₂ + 10 C₁` covering `H₁`, `H₂`, and `[H₁, H₂]`
after at most three unitary exponentials. -/
def vectorNormExchangeBound₁ (C₁ B₂ : ℝ) : ℝ :=
  16 + B₂ + 10 * C₁

/-- Definition unfolding of `vectorNormExchangeBound₁`. -/
theorem vectorNormExchangeBound₁_def (C₁ B₂ : ℝ) :
    vectorNormExchangeBound₁ C₁ B₂ = 16 + B₂ + 10 * C₁ := by rfl

/-- Uniform second-order exchange constant covering `H₁`, `H₂`, `[H₁, H₂]`, `[H₁, [H₁, H₂]]`, and
`[H₂, [H₂, H₁]]` after at most three unitary exponentials. -/
def vectorNormExchangeBound (C₁ C₂ B₂ : ℝ) : ℝ :=
  vectorNormExchangeBound₁ C₁ B₂ + 17 * C₂ + 17 * (4 * C₁ ^ 2 + 6 * C₁ * B₂)

/-- Definition unfolding of `vectorNormExchangeBound`. -/
theorem vectorNormExchangeBound_def (C₁ C₂ B₂ : ℝ) :
    vectorNormExchangeBound C₁ C₂ B₂ =
      vectorNormExchangeBound₁ C₁ B₂ + 17 * C₂ + 17 * (4 * C₁ ^ 2 + 6 * C₁ * B₂) := by rfl

/-- Strict positivity of `vectorNormExchangeBound₁`. -/
theorem vectorNormExchangeBound₁_pos {C₁ B₂ : ℝ} (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) :
    0 < vectorNormExchangeBound₁ C₁ B₂ := by
  rw [vectorNormExchangeBound₁_def]; positivity

/-- Monotonicity `vectorNormExchangeBound₁ C₁ B₂ ≤ vectorNormExchangeBound C₁ C₂ B₂`. -/
theorem vectorNormExchangeBound₁_le_exchangeBound {C₁ C₂ B₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB₂ : 0 ≤ B₂) : vectorNormExchangeBound₁ C₁ B₂ ≤ vectorNormExchangeBound C₁ C₂ B₂ := by
  rw [vectorNormExchangeBound_def]
  have h1 : 0 ≤ 17 * C₂ := by positivity
  have h2 : 0 ≤ 17 * (4 * C₁ ^ 2 + 6 * C₁ * B₂) := by positivity
  linarith

/-- Strict positivity of `vectorNormExchangeBound`. -/
theorem vectorNormExchangeBound_pos {C₁ C₂ B₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 0 ≤ B₂) :
    0 < vectorNormExchangeBound C₁ C₂ B₂ :=
  lt_of_lt_of_le (vectorNormExchangeBound₁_pos hC₁ hB₂)
    (vectorNormExchangeBound₁_le_exchangeBound hC₁ hC₂ hB₂)

private lemma pow_two_le_sixteen {K : ℕ} (hK : K ≤ 3) : (2 : ℝ) ^ (K + 1) ≤ 16 := by
  have hnat : 2 ^ (K + 1) ≤ 16 :=
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hK 1)).trans (by decide)
  exact_mod_cast hnat

private lemma sqrt_pow_two_le_four {K : ℕ} (hK : K ≤ 3) :
    Real.sqrt ((2 : ℝ) ^ (K + 1)) ≤ 4 := by
  have hsq : Real.sqrt ((2 : ℝ) ^ (K + 1)) ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith [pow_two_le_sixteen hK]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- Uniform first-order exchange bound for `H₁` applied to a product of `K ≤ 3` exponentials. -/
theorem norm_H₁_expProd_le₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hB₂ : 0 ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖H₁ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤ vectorNormExchangeBound₁ C₁ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have h1 := norm_laplacian_expProdOp_le hcomm hH₂ zero_le_one K l ξ
    (fun k ↦ by simpa only [mul_one] using hξ k) v
  have hC₁ := hcomm.hC₁_nonneg
  have hcoeff : (2 : ℝ) ^ (K + 1) ≤ vectorNormExchangeBound₁ C₁ B₂ := by
    rw [vectorNormExchangeBound₁_def]; linarith [pow_two_le_sixteen hK]
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Uniform first-order exchange bound for `H₂` applied to a product of exponentials. -/
theorem norm_H₂_expProd_le₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (v : E) :
    ‖H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤ vectorNormExchangeBound₁ C₁ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have h1 := norm_potential_expProdOp_le hcomm.isSelfAdjoint_left hH₂ K l ξ 1 v
  have hC₁ := hcomm.hC₁_nonneg
  have hB₂ : 0 ≤ B₂ := (norm_nonneg H₂).trans hH₂_le
  have hcoeff : ‖H₂‖ ≤ vectorNormExchangeBound₁ C₁ B₂ := by
    rw [vectorNormExchangeBound₁_def]; linarith
  calc ‖H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖
      ≤ ‖H₂‖ * ‖v‖ := h1
    _ ≤ vectorNormExchangeBound₁ C₁ B₂ * ‖v‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)
    _ ≤ vectorNormExchangeBound₁ C₁ B₂ * (‖H₁ v‖ + ‖v‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (vectorNormExchangeBound₁_pos hC₁ hB₂).le

/-- Sharper square-root exchange bound for `[H₁, H₂]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm_expProd_sqrt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      5 * C₁ * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := by
  have h1 := norm_comm_expProdOp_le hcomm hH₂ zero_le_one K l ξ
    (fun k ↦ by simpa only [mul_one] using hξ k) v
  have hC₁ := hcomm.hC₁_nonneg
  have hcoeff : C₁ * (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) ≤ 5 * C₁ := by
    nlinarith [sqrt_pow_two_le_four hK]
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff
    (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Uniform first-order exchange bound for `[H₁, H₂]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm_expProd_le₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hB₂ : 0 ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound₁ C₁ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have h1 := norm_comm_expProd_sqrt_le hcomm hH₂ hK l ξ hξ v
  have hC₁ := hcomm.hC₁_nonneg
  have hsq : Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖ ≤ 2 * (‖H₁ v‖ + ‖v‖) := by
    linarith [sqrt_mul_le_add (norm_nonneg v) (norm_nonneg (H₁ v)), norm_nonneg (H₁ v)]
  have hcoeff : 10 * C₁ ≤ vectorNormExchangeBound₁ C₁ B₂ := by
    rw [vectorNormExchangeBound₁_def]; linarith
  calc ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖
      ≤ 5 * C₁ * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := h1
    _ ≤ 5 * C₁ * (2 * (‖H₁ v‖ + ‖v‖)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 10 * C₁ * (‖H₁ v‖ + ‖v‖) := by ring
    _ ≤ vectorNormExchangeBound₁ C₁ B₂ * (‖H₁ v‖ + ‖v‖) :=
        mul_le_mul_of_nonneg_right hcoeff (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Uniform second-order exchange bound for `H₁` applied to `K ≤ 3` exponentials. -/
theorem norm_H₁_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hB₂ : 0 ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖H₁ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) :=
  (norm_H₁_expProd_le₁ hcomm hH₂ hB₂ hK l ξ hξ v).trans <|
    mul_le_mul_of_nonneg_right
      (vectorNormExchangeBound₁_le_exchangeBound hcomm.hC₁_nonneg hcomm.hC₂_nonneg hB₂)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Uniform second-order exchange bound for `H₂` applied to a product of exponentials. -/
theorem norm_H₂_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (v : E) :
    ‖H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) :=
  (norm_H₂_expProd_le₁ hcomm hH₂ hH₂_le K l ξ v).trans <|
    mul_le_mul_of_nonneg_right
      (vectorNormExchangeBound₁_le_exchangeBound hcomm.hC₁_nonneg hcomm.hC₂_nonneg
        ((norm_nonneg H₂).trans hH₂_le))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Uniform second-order exchange bound for `[H₁, H₂]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hB₂ : 0 ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) :=
  (norm_comm_expProd_le₁ hcomm hH₂ hB₂ hK l ξ hξ v).trans <|
    mul_le_mul_of_nonneg_right
      (vectorNormExchangeBound₁_le_exchangeBound hcomm.hC₁_nonneg hcomm.hC₂_nonneg hB₂)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Uniform second-order exchange bound for `[H₁, [H₁, H₂]]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm2_lap_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hB₂ : 0 ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₁ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have h1 := norm_comm2_lap_expProdOp_le hcomm hH₂ zero_le_one K l ξ
    (fun k ↦ by simpa only [mul_one] using hξ k) v
  have hC₁ := hcomm.hC₁_nonneg
  have hC₂ := hcomm.hC₂_nonneg
  have hcoeff : C₂ * ((2 : ℝ) ^ (K + 1) + 1) ≤ vectorNormExchangeBound C₁ C₂ B₂ := by
    rw [vectorNormExchangeBound_def, vectorNormExchangeBound₁_def]
    have h6 : 0 ≤ 17 * (4 * C₁ ^ 2 + 6 * C₁ * B₂) := by positivity
    nlinarith [pow_two_le_sixteen hK]
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Uniform second-order exchange bound for `[H₂, [H₂, H₁]]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm2_pot_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₂ (ad H₂ H₁) (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have h1 := norm_comm2_pot_expProdOp_le hcomm hH₂ zero_le_one K l ξ
    (fun k ↦ by simpa only [mul_one] using hξ k) v
  have hC₁ := hcomm.hC₁_nonneg
  have hC₂ := hcomm.hC₂_nonneg
  have hB₂ : 0 ≤ B₂ := (norm_nonneg H₂).trans hH₂_le
  have hcoeff : (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * ((2 : ℝ) ^ (K + 1) + 1) ≤
      vectorNormExchangeBound C₁ C₂ B₂ := by
    rw [vectorNormExchangeBound_def, vectorNormExchangeBound₁_def]
    have h2 : 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖ ≤ 4 * C₁ ^ 2 + 6 * C₁ * B₂ := by nlinarith
    have h3 : (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * ((2 : ℝ) ^ (K + 1) + 1) ≤
        (4 * C₁ ^ 2 + 6 * C₁ * B₂) * 17 :=
      mul_le_mul h2 (by linarith [pow_two_le_sixteen hK]) (by positivity) (by positivity)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Uniform second-order exchange bound for `[H₂, [H₁, H₂]]` applied to `K ≤ 3` exponentials. -/
theorem norm_comm2_pot_alt_expProd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ B₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂) (hH₂_le : ‖H₂‖ ≤ B₂)
    {K : ℕ} (hK : K ≤ 3) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| ≤ 1 / 2) (v : E) :
    ‖ad H₂ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ 1 v)‖ ≤
      vectorNormExchangeBound C₁ C₂ B₂ * (‖H₁ v‖ + ‖v‖) := by
  have heq : ad H₂ (ad H₁ H₂) = -ad H₂ (ad H₂ H₁) := by
    have hswap : ad H₁ H₂ = -ad H₂ H₁ := by simp only [ad_apply]; abel
    rw [hswap, ad_neg_right]
  rw [heq, neg_apply, norm_neg]
  exact norm_comm2_pot_expProd_le hcomm hH₂ hH₂_le hK l ξ hξ v

/-- Absorbing extra powers `h ^ k` multiplying a commutator vanishing when `H₂ = 0` into
`vectorNormStepCap M₀ C₁ B₂ ^ k`. -/
theorem pow_h_mul_comm_le_stepCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H₂ : E →L[ℂ] E} {M₀ C₁ B₂ h bound : ℝ} (hM₀ : 0 < M₀)
    (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) (hH₂_le : ‖H₂‖ ≤ B₂) (hh : 0 ≤ h)
    (hh_small : h * M₀ * (C₁ + B₂) ≤ 1 / 2) (hbound_nn : 0 ≤ bound)
    {X : E →L[ℂ] E} (hX_zero : H₂ = 0 → X = 0) {w : E} (hX_le : ‖X w‖ ≤ bound) (k : ℕ) :
    h ^ k * ‖X w‖ ≤ vectorNormStepCap M₀ C₁ B₂ ^ k * bound := by
  by_cases hCB : C₁ + B₂ = 0
  · have hB₂0 : B₂ = 0 := by linarith
    have hH₂0 : H₂ = 0 := norm_le_zero_iff.mp (hB₂0 ▸ hH₂_le)
    rw [hX_zero hH₂0, zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (vectorNormStepCap_nonneg hM₀.le hC₁ hB₂) k) hbound_nn
  · have hCB_pos : 0 < C₁ + B₂ := lt_of_le_of_ne (add_nonneg hC₁ hB₂) (Ne.symm hCB)
    exact mul_le_mul (pow_le_pow_left₀ hh (h_le_vectorNormStepCap hM₀ hCB_pos hh_small) k) hX_le
      (norm_nonneg _) (pow_nonneg (vectorNormStepCap_nonneg hM₀.le hC₁ hB₂) k)

/-- Monotonicity helper transferring `h * M₀ * (C₁ + B₂) ≤ 1 / 2` to `(C₁ + ‖H₂‖) * r ≤ 1 / 2`. -/
theorem mul_le_half_of_le {h M₀ C₁ B₂ H₂n r : ℝ} (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂)
    (hH₂_le : H₂n ≤ B₂) (hh_small : h * M₀ * (C₁ + B₂) ≤ 1 / 2) (hr_nn : 0 ≤ r)
    (hr : r ≤ h * M₀) : (C₁ + H₂n) * r ≤ 1 / 2 := by
  have h1 : (C₁ + H₂n) * r ≤ (C₁ + B₂) * r := mul_le_mul_of_nonneg_right (by linarith) hr_nn
  have h2 : (C₁ + B₂) * r ≤ (C₁ + B₂) * (h * M₀) :=
    mul_le_mul_of_nonneg_left hr (add_nonneg hC₁ hB₂)
  linarith

end LocalHelpers

/-! ### First-Order Uniform Local Vector-Norm Error Bounds -/

section FirstOrderLocalBounds

/-- **Uniform local vector-norm error bound for first-order standard Trotter**
(, Part 1): for `C¹` controls bounded by
`(M₀, M₁)`, the preconstant `C > 0` depends only on `(M₀, M₁, C₁, B₂)` and is independent of the
Hilbert space `E`, the operators `H₁, H₂, D₁`, the specific controls `f₁, f₂`, `h`, and `v`. -/
theorem vector_norm_local_error_uniform_std1.{u} (M₀ M₁ C₁ B₂ : ℝ) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E} {C₂ : ℝ},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ → ‖H₂‖ ≤ B₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, ContDiff ℝ 1 f₁ → ContDiff ℝ 1 f₂ →
          ∀ {h : ℝ}, 0 ≤ h → h * M₀ * (C₁ + B₂) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀) →
            (∀ t ∈ Set.Icc 0 h, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁) →
            ∀ v : E,
              ‖stdTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 2 * (‖H₁ v‖ + ‖v‖) := by
  let κ := vectorNormStepCap M₀ C₁ B₂
  let Q := vectorNormExchangeBound₁ C₁ B₂
  let C := (M₀ ^ 2 + 2 * M₁ + M₀ * M₁ * κ + 1) * Q
  have hκ : 0 ≤ κ := vectorNormStepCap_nonneg hM₀ hC₁ hB₂
  have hQ : 0 < Q := vectorNormExchangeBound₁_pos hC₁ hB₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁ C₂} hcomm hH₂ hH₂_le {f₁ f₂} hf₁ hf₂ {h} hh hh_small
    hf₀ hf₁' v ↦ ?_⟩
  set S := ‖H₁ v‖ + ‖v‖
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQS : 0 ≤ Q * S := mul_nonneg hQ.le hS
  rcases hM₀.eq_or_lt with rfl | hM₀_pos
  · have hzero : ∀ t ∈ Set.Icc 0 h, f₁ t = 0 ∧ f₂ t = 0 := fun t ht ↦ by
      have hle := hf₀ t ht
      exact ⟨abs_nonpos_iff.mp (by linarith [abs_nonneg (f₂ t)]),
        abs_nonpos_iff.mp (by linarith [abs_nonneg (f₁ t)])⟩
    have heq := schemes_eq_exact_of_zero_controls hf₁.continuous hf₂.continuous H₁ H₂ hh hzero
    rw [heq.2.1, heq.1, sub_self, norm_zero]
    positivity
  · let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
    have hf1_c := hf₁.continuous
    have hf2_c := hf₂.continuous
    have hdf1_c := hf₁.continuous_deriv le_rfl
    have hdf2_c := hf₂.continuous_deriv le_rfl
    have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
      linarith [hf₀ t ht, abs_nonneg (f₂ t)]
    have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
      linarith [hf₀ t ht, abs_nonneg (f₁ t)]
    have hrep := error_rep_std1 hf₁ hf₂ H₁ H₂ hh
    change ‖(stdTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0) v‖ ≤ _
    rw [hrep]
    have hK_cont : Continuous fun s ↦ errorKernelStd1 f₁ f₂ H₁ H₂ s := by
      simp_rw [errorKernelStd1_eq_conj f₁ hf₂ H₁ H₂, ← expConj_def]
      exact (((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₁ s : ℂ)).smul
        ((continuous_expConj (continuous_id.mul hf2_c) H₂ H₁).sub continuous_const)).sub
        ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((s * deriv f₁ s : ℝ) : ℂ)).smul
          continuous_const)).sub
        ((by fun_prop : Continuous fun s : ℝ ↦ Complex.I * ((s * deriv f₂ s : ℝ) : ℂ)).smul
          continuous_const)
    have hA_cont : Continuous fun s ↦
        exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) *
          errorKernelStd1 f₁ f₂ H₁ H₂ s *
          NormedSpace.exp (-(Complex.I * ((s * f₁ s : ℝ) : ℂ)) • H₁) :=
      (((continuous_exactPropagator_right hf1_c hf2_c H₁ H₂ h).mul
        (continuous_exp_neg_I_smul (continuous_id.mul hf2_c) H₂)).mul hK_cont).mul
        (continuous_exp_neg_I_smul (continuous_id.mul hf1_c) H₁)
    have hbound := norm_integral_apply_le_const hh hA_cont v (C := C * h * S) fun s hs ↦ by
      have hU_left : exactPropagator f₁ f₂ H₁ H₂ h s *
          NormedSpace.exp (-(Complex.I * ((s * f₂ s : ℝ) : ℂ)) • H₂) ∈ unitary (E →L[ℂ] E) :=
        (unitary (E →L[ℂ] E)).mul_mem
          (exactPropagator_mem_unitary hf1_c hf2_c hcomm.isSelfAdjoint_left hH₂ h s)
          (exp_neg_I_real_smul_mem_unitary hH₂ (s * f₂ s))
      rw [mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _), norm_unitary_mul_apply hU_left,
        mul_apply_eq_comp, expProdOp_one_H₁ H₁ H₂ (s * f₁ s) v]
      set w := expProdOp H₁ H₂ 1 ![true] ![-(s * f₁ s)] 1 v
      have hξ1 : ∀ k : Fin 1, (C₁ + ‖H₂‖) * |(![-(s * f₁ s)] : Fin 1 → ℝ) k| ≤ 1 / 2 := fun k ↦ by
        fin_cases k
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_neg, abs_mul,
          abs_of_nonneg hs.1]
        exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (mul_nonneg hs.1 (abs_nonneg _))
          (mul_le_mul hs.2 (hf1_le s hs) (abs_nonneg _) hh)
      have hξ2 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |-(τ * f₂ τ)| ≤ 1 / 2 := fun τ hτ ↦ by
        rw [abs_neg, abs_mul, abs_of_nonneg hτ.1]
        exact mul_le_half_of_le hC₁ hB₂ hH₂_le hh_small (mul_nonneg hτ.1 (abs_nonneg _))
          (mul_le_mul (hτ.2.trans hs.2) (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (abs_nonneg _) hh)
      have hcomm_w : ∀ τ ∈ Set.Icc 0 s,
          ‖ad H₁ H₂ (NormedSpace.exp ((Complex.I * ((-(τ * f₂ τ) : ℝ) : ℂ)) • H₂) w)‖ ≤ Q * S :=
        fun τ hτ ↦ by
          have heq := expProdOp_cons H₁ H₂ 1 false ![true] (-(τ * f₂ τ)) ![-(s * f₁ s)] v
          simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
          exact norm_comm_expProd_le₁ hcomm hH₂ hB₂ (by decide) _ _ (Fin.cases (hξ2 τ hτ) hξ1) v
      have hT1 : ‖(∫ τ in (0 : ℝ)..s, ((f₁ s * f₂ τ : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂))) w‖ ≤
          M₀ ^ 2 * Q * S * h := by
        refine (norm_integral_expConj_pos_le hH₂ (by fun_prop) (by fun_prop) hs.1 w
          (M := M₀ ^ 2 * Q * S) fun τ hτ ↦ ?_).trans
            (mul_le_mul_of_nonneg_left hs.2 (by positivity))
        rw [norm_ofReal_eq_abs, abs_mul]
        have hsc : |f₁ s| * |f₂ τ| ≤ M₀ ^ 2 := by
          have := mul_le_mul (hf1_le s hs) (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩)
            (abs_nonneg _) hM₀_pos.le
          nlinarith
        exact (mul_le_mul hsc (hcomm_w τ hτ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hT2 : ‖((Complex.I * ((s * deriv f₁ s : ℝ) : ℂ)) • H₁) w‖ ≤ M₁ * Q * S * h := by
        rw [smul_apply, norm_smul, norm_I_mul_ofReal, abs_mul, abs_of_nonneg hs.1]
        have h1 : s * |deriv f₁ s| ≤ M₁ * h := by
          have := mul_le_mul hs.2 (hf₁' s hs).1 (abs_nonneg _) hh; linarith
        have h2 : ‖H₁ w‖ ≤ Q * S := norm_H₁_expProd_le₁ hcomm hH₂ hB₂ (by decide) _ _ hξ1 v
        exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hT3 : ‖((Complex.I * ((s * deriv f₂ s : ℝ) : ℂ)) • H₂) w‖ ≤ M₁ * Q * S * h := by
        rw [smul_apply, norm_smul, norm_I_mul_ofReal, abs_mul, abs_of_nonneg hs.1]
        have h1 : s * |deriv f₂ s| ≤ M₁ * h := by
          have := mul_le_mul hs.2 (hf₁' s hs).2 (abs_nonneg _) hh; linarith
        have h2 : ‖H₂ w‖ ≤ Q * S := norm_H₂_expProd_le₁ hcomm hH₂ hH₂_le 1 _ _ v
        exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hT4 : ‖(∫ τ in (0 : ℝ)..s, ((τ * f₁ s * deriv f₂ τ : ℝ) : ℂ) •
          (NormedSpace.exp ((Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            NormedSpace.exp (-(Complex.I * ((τ * f₂ τ : ℝ) : ℂ)) • H₂))) w‖ ≤
          M₀ * M₁ * κ * Q * S * h := by
        have hz : H₂ = 0 → ad H₁ H₂ = 0 := fun h0 ↦ by simp [h0, ad_apply]
        refine (norm_integral_expConj_pos_le hH₂ (by fun_prop) (by fun_prop) hs.1 w
          (M := M₀ * M₁ * κ * Q * S) fun τ hτ ↦ ?_).trans
            (mul_le_mul_of_nonneg_left hs.2 (by positivity))
        rw [norm_ofReal_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ.1]
        have h1 := mul_le_mul (hf1_le s hs) (hf₁' τ ⟨hτ.1, hτ.2.trans hs.2⟩).2
          (abs_nonneg _) hM₀_pos.le
        have h2 := pow_h_mul_comm_le_stepCap hM₀_pos hC₁ hB₂ hH₂_le hh hh_small hQS hz
          (hcomm_w τ hτ) 1
        simp only [pow_one] at h2
        have hτ_le : τ * ‖ad H₁ H₂ _‖ ≤ κ * (Q * S) :=
          (mul_le_mul_of_nonneg_right (hτ.2.trans hs.2) (norm_nonneg _)).trans h2
        calc _ = (|f₁ s| * |deriv f₂ τ|) * (τ * ‖ad H₁ H₂ _‖) := by ring
          _ ≤ (M₀ * M₁) * (κ * (Q * S)) :=
              mul_le_mul h1 hτ_le (mul_nonneg hτ.1 (norm_nonneg _)) (by positivity)
          _ = _ := by ring
      rw [errorKernelStd1_apply]
      simp only [add_apply, sub_apply]
      have htri : ∀ a b c d : E, ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
        linarith [norm_add_le (a - b - c) d, norm_sub_le (a - b) c, norm_sub_le a b]
      have hC_eq : C * h * S = (M₀ ^ 2 + 2 * M₁ + M₀ * M₁ * κ + 1) * Q * S * h := by
        dsimp [C]; ring
      rw [hC_eq]
      refine (htri _ _ _ _).trans ?_
      have hQSh : 0 ≤ Q * S * h := by positivity
      linarith [hT1, hT2, hT3, hT4]
    exact hbound.trans_eq (by ring)

/-- **Uniform local vector-norm error bound for first-order generalized Trotter**
(, Part 2): for continuous controls bounded by
`M₀`, the preconstant `C > 0` depends only on `(M₀, C₁)` and preserves the sharper square-root
factor `√(‖v‖ * ‖H₁ v‖) + ‖v‖`. -/
theorem vector_norm_local_error_uniform_gen1.{u} (M₀ C₁ : ℝ) (hM₀ : 0 ≤ M₀) (hC₁ : 0 ≤ C₁) :
    ∃ C > 0,
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {H₁ H₂ D₁ : E →L[ℂ] E} {C₂ : ℝ},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ → IsSelfAdjoint H₂ →
        ∀ {f₁ f₂ : ℝ → ℝ}, Continuous f₁ → Continuous f₂ →
          ∀ {h : ℝ}, 0 ≤ h → h * M₀ * (C₁ + ‖H₂‖) ≤ 1 / 2 →
            (∀ t ∈ Set.Icc 0 h, |f₁ t| + |f₂ t| ≤ M₀) →
            ∀ v : E,
              ‖genTrotter1 f₁ f₂ H₁ H₂ h 0 v - exactPropagator f₁ f₂ H₁ H₂ h 0 v‖ ≤
                C * h ^ 2 * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := by
  let C := 5 * M₀ ^ 2 * C₁ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {E} _ _ _ {H₁ H₂ D₁ C₂} hcomm hH₂ {f₁ f₂} hf₁ hf₂ {h} hh hh_small
    hf₀ v ↦ ?_⟩
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  set S := Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖
  have hS : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hf1_le : ∀ t ∈ Set.Icc 0 h, |f₁ t| ≤ M₀ := fun t ht ↦ by
    linarith [hf₀ t ht, abs_nonneg (f₂ t)]
  have hf2_le : ∀ t ∈ Set.Icc 0 h, |f₂ t| ≤ M₀ := fun t ht ↦ by
    linarith [hf₀ t ht, abs_nonneg (f₁ t)]
  have hg1_c := continuous_integral_zero_to_self hf₁
  have hg2_c := continuous_integral_zero_to_self hf₂
  have hrep := error_rep_gen1 hf₁ hf₂ H₁ H₂ hh
  change ‖(genTrotter1 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0) v‖ ≤ _
  rw [hrep]
  have hK_cont : Continuous fun s ↦ errorKernelGen1 f₁ f₂ H₁ H₂ s := by
    simp_rw [errorKernelGen1_eq_conj f₁ hf₂ H₁ H₂, ← expConj_def]
    exact (by fun_prop : Continuous fun s : ℝ ↦ Complex.I * (f₁ s : ℂ)).smul
      ((continuous_expConj hg2_c H₂ H₁).sub continuous_const)
  have hA_cont : Continuous fun s ↦
      exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) *
        errorKernelGen1 f₁ f₂ H₁ H₂ s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₁ u : ℝ) : ℂ)) • H₁) :=
    (((continuous_exactPropagator_right hf₁ hf₂ H₁ H₂ h).mul
      (continuous_exp_neg_I_smul hg2_c H₂)).mul hK_cont).mul
      (continuous_exp_neg_I_smul hg1_c H₁)
  have hbound := norm_integral_apply_le_const hh hA_cont v (C := C * h * S) fun s hs ↦ by
    have hU_left : exactPropagator f₁ f₂ H₁ H₂ h s *
        NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..s, f₂ u : ℝ) : ℂ)) • H₂) ∈
        unitary (E →L[ℂ] E) :=
      (unitary (E →L[ℂ] E)).mul_mem
        (exactPropagator_mem_unitary hf₁ hf₂ hcomm.isSelfAdjoint_left hH₂ h s)
        (exp_neg_I_real_smul_mem_unitary hH₂ _)
    rw [mul_assoc (exactPropagator f₁ f₂ H₁ H₂ h s * _), norm_unitary_mul_apply hU_left,
      mul_apply_eq_comp, expProdOp_one_H₁ H₁ H₂ (∫ u in (0 : ℝ)..s, f₁ u) v]
    set w := expProdOp H₁ H₂ 1 ![true] ![-(∫ u in (0 : ℝ)..s, f₁ u)] 1 v
    have hξ1 : ∀ k : Fin 1, (C₁ + ‖H₂‖) *
        |(![-(∫ u in (0 : ℝ)..s, f₁ u)] : Fin 1 → ℝ) k| ≤ 1 / 2 := fun k ↦ by
      fin_cases k
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_neg]
      refine mul_le_half_of_le hC₁ (norm_nonneg H₂) le_rfl hh_small (abs_nonneg _) ?_
      have hi := abs_integral_le_mul hs.1 fun u hu ↦ hf1_le u ⟨hu.1, hu.2.trans hs.2⟩
      nlinarith [hs.2]
    have hξ2 : ∀ τ ∈ Set.Icc 0 s, (C₁ + ‖H₂‖) * |-(∫ u in (0 : ℝ)..τ, f₂ u)| ≤ 1 / 2 :=
      fun τ hτ ↦ by
        rw [abs_neg]
        refine mul_le_half_of_le hC₁ (norm_nonneg H₂) le_rfl hh_small (abs_nonneg _) ?_
        have hi := abs_integral_le_mul hτ.1 fun u hu ↦
          hf2_le u ⟨hu.1, hu.2.trans (hτ.2.trans hs.2)⟩
        nlinarith [hτ.2, hs.2]
    rw [errorKernelGen1_apply]
    have hi : ‖(∫ τ in (0 : ℝ)..s, ((f₁ s * f₂ τ : ℝ) : ℂ) •
        (NormedSpace.exp ((Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          NormedSpace.exp (-(Complex.I * ((∫ u in (0 : ℝ)..τ, f₂ u : ℝ) : ℂ)) • H₂))) w‖ ≤
        5 * M₀ ^ 2 * C₁ * S * s := by
      refine norm_integral_expConj_pos_le hH₂ (by fun_prop) hg2_c hs.1 w fun τ hτ ↦ ?_
      rw [norm_ofReal_eq_abs, abs_mul]
      have hsc : |f₁ s| * |f₂ τ| ≤ M₀ ^ 2 := by
        have := mul_le_mul (hf1_le s hs) (hf2_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (abs_nonneg _) hM₀
        nlinarith
      have hcomm_w : ‖ad H₁ H₂
          (NormedSpace.exp ((Complex.I * ((-(∫ u in (0 : ℝ)..τ, f₂ u) : ℝ) : ℂ)) • H₂) w)‖ ≤
          5 * C₁ * S := by
        have heq := expProdOp_cons H₁ H₂ 1 false ![true] (-(∫ u in (0 : ℝ)..τ, f₂ u))
          ![-(∫ u in (0 : ℝ)..s, f₁ u)] v
        simp only [Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]
        exact norm_comm_expProd_sqrt_le hcomm hH₂ (by decide) _ _ (Fin.cases (hξ2 τ hτ) hξ1) v
      exact (mul_le_mul hsc hcomm_w (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 : 5 * M₀ ^ 2 * C₁ * S * s ≤ 5 * M₀ ^ 2 * C₁ * S * h :=
      mul_le_mul_of_nonneg_left hs.2 (by positivity)
    exact hi.trans (h1.trans (by dsimp [C]; nlinarith [hS, hh]))
  exact hbound.trans_eq (by ring)

end FirstOrderLocalBounds

end Papers.arxiv_2012_13105
