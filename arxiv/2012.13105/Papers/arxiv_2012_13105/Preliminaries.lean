module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Taylor

/-!
# Preliminaries for Time-Dependent Hamiltonian Simulation

Formalization of Section 2 (`Preliminaries`) of Dong An, Di Fang, and Lin Lin, *Time-dependent
unbounded Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Rescaled 2-norm**: `rescaledNorm`, `rescaledNorm_def`,
  `rescaledNorm_apply`, `rescaledNorm_nonneg`,
  `rescaledNorm_zero`, `rescaledNorm_smul`,
  `rescaledNorm_add_le`, `rescaledNorm_sq_eq`,
  `rescaledNorm_sq_eq_norm_sq`, `rescaledNorm_op_le`,
  `rescaledNorm_op_le_iff`.
- **Adjoint mapping and exponential conjugation**: `ad`,
  `ad_def`, `ad_apply`, `ad_self`,
  `ad_neg_left`, `ad_neg_right`,
  `ad_add_left`, `ad_add_right`,
  `ad_smul_left`, `ad_smul_right`,
  `adCLM`, `adCLM_def`, `adCLM_apply`,
  `exp_adCLM_apply`, `hasDerivAt_exp_smul_conj`,
  `hasDerivAt_exp_smul_conj_second`,
  `hasDerivAt_exp_I_smul_conj`,
  `norm_exp_I_smul_conj`, `norm_exp_I_smul_apply`,
  `rescaledNorm_exp_I_smul_apply`.
- **Time-domain supremum norm**: `supNormIcc`,
  `supNormIcc_def`, `supNormIcc_apply`,
  `abs_le_supNormIcc`, `supNormIcc_nonneg`,
  `supNormIcc_le_of_forall`, `supNormIcc_shift`,
  `supNormIcc_mono`.
- **Taylor's theorem with integral remainder**: `taylor_integral_remainder_Icc`,
  `taylor_order_one_Icc`, `taylor_order_two_Icc`.
- **Variation of parameters**: `variation_of_parameters_algebra_Icc`,
  `variation_of_parameters_vector_Icc`,
  `variation_of_parameters_vector_complex_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 2:
  - Rescaled 2-norm (`main.tex:225-241`): `rescaledNorm` and accompanying API.
  - Adjoint mapping and exponential conjugation (`main.tex:243-254`): `ad`,
    `adCLM`, `exp_adCLM_apply`,
    `hasDerivAt_exp_smul_conj`,
    `hasDerivAt_exp_smul_conj_second`,
    `hasDerivAt_exp_I_smul_conj`,
    `norm_exp_I_smul_conj`.
  - Time-domain supremum norm (`main.tex:255-256`): `supNormIcc` and
    accompanying API.
  -  (`main.tex:263-268`): `taylor_integral_remainder_Icc`,
    `taylor_order_one_Icc`, `taylor_order_two_Icc`.
  -  (`main.tex:271-295`):
    `variation_of_parameters_algebra_Icc`,
    `variation_of_parameters_vector_Icc`,
    `variation_of_parameters_vector_complex_Icc`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Rescaled 2-Norm -/

section RescaledNorm

/-- The rescaled 2-norm `‖ψ‖_⋆ = (√|ι|)⁻¹ ‖ψ‖` on `EuclideanSpace ℂ ι`, motivated by spatial
discretization of the continuous `L²` norm on `|ι|` equidistant nodes. -/
noncomputable def rescaledNorm {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (Real.sqrt (Fintype.card ι))⁻¹ * ‖ψ‖

/-- Function-level unfolding of `rescaledNorm`. -/
theorem rescaledNorm_def {ι : Type*} [Fintype ι] :
    (rescaledNorm : EuclideanSpace ℂ ι → ℝ) = fun ψ ↦ (Real.sqrt (Fintype.card ι))⁻¹ * ‖ψ‖ := by
  rfl

/-- Pointwise evaluation of `rescaledNorm`. -/
@[simp, grind =]
theorem rescaledNorm_apply {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm ψ = (Real.sqrt (Fintype.card ι))⁻¹ * ‖ψ‖ := by rfl

/-- Nonnegativity of `rescaledNorm`. -/
theorem rescaledNorm_nonneg {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    0 ≤ rescaledNorm ψ := by
  rw [rescaledNorm_apply]
  positivity

/-- Vanishing of `rescaledNorm` at zero. -/
theorem rescaledNorm_zero {ι : Type*} [Fintype ι] :
    rescaledNorm (0 : EuclideanSpace ℂ ι) = 0 := by
  simp [rescaledNorm_apply]

/-- Absolute homogeneity of `rescaledNorm`. -/
theorem rescaledNorm_smul {ι : Type*} [Fintype ι] {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 (EuclideanSpace ℂ ι)] (c : 𝕜) (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm (c • ψ) = ‖c‖ * rescaledNorm ψ := by
  simp only [rescaledNorm_apply, norm_smul]
  ring

/-- Triangle inequality for `rescaledNorm`. -/
theorem rescaledNorm_add_le {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    rescaledNorm (ψ + φ) ≤ rescaledNorm ψ + rescaledNorm φ := by
  simp only [rescaledNorm_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ψ φ) (by positivity)

/-- Squared rescaled 2-norm expanded as the average squared coordinate modulus. -/
theorem rescaledNorm_sq_eq {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm ψ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖ψ i‖ ^ 2 := by
  rw [rescaledNorm_apply, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq]

/-- Squared rescaled 2-norm expressed in terms of the standard 2-norm squared. -/
theorem rescaledNorm_sq_eq_norm_sq {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm ψ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ‖ψ‖ ^ 2 := by
  rw [rescaledNorm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- Operator-norm bound with respect to `rescaledNorm`. -/
theorem rescaledNorm_op_le {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm (A ψ) ≤ ‖A‖ * rescaledNorm ψ := by
  simp only [rescaledNorm_apply]
  calc (Real.sqrt (Fintype.card ι))⁻¹ * ‖A ψ‖
      ≤ (Real.sqrt (Fintype.card ι))⁻¹ * (‖A‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm ψ) (by positivity)
    _ = ‖A‖ * ((Real.sqrt (Fintype.card ι))⁻¹ * ‖ψ‖) := by ring

/-- On a nonempty finite index type, operator-norm bounds with respect to `rescaledNorm` coincide
with operator-norm bounds with respect to the standard 2-norm. -/
theorem rescaledNorm_op_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {C : ℝ} :
    (∀ ψ, rescaledNorm (A ψ) ≤ C * rescaledNorm ψ) ↔ ∀ ψ, ‖A ψ‖ ≤ C * ‖ψ‖ := by
  have hs : 0 < (Real.sqrt (Fintype.card ι))⁻¹ := by positivity
  refine forall_congr' fun ψ ↦ ?_
  simp only [rescaledNorm_apply]
  rw [mul_left_comm C, mul_le_mul_iff_right₀ hs]

end RescaledNorm

/-! ### Adjoint Mapping and Exponential Conjugation -/

section AdjointMapping

/-- The commutator (adjoint action) `ad a b = [a, b] = a * b - b * a` in a ring `B`. -/
def ad {B : Type*} [Ring B] (a b : B) : B := a * b - b * a

/-- Function-level unfolding of `ad`. -/
theorem ad_def {B : Type*} [Ring B] (a : B) :
    ad a = fun b ↦ a * b - b * a := by rfl

/-- Pointwise evaluation of `ad`. -/
@[simp, grind =]
theorem ad_apply {B : Type*} [Ring B] (a b : B) :
    ad a b = a * b - b * a := by rfl

/-- Self-commutator vanishes: `ad a a = 0`. -/
theorem ad_self {B : Type*} [Ring B] (a : B) : ad a a = 0 := by
  simp [ad_apply]

/-- Negation in the left argument of `ad`. -/
theorem ad_neg_left {B : Type*} [Ring B] (a b : B) : ad (-a) b = -ad a b := by
  simp only [ad_apply, neg_mul, mul_neg]
  abel

/-- Negation in the right argument of `ad`. -/
theorem ad_neg_right {B : Type*} [Ring B] (a b : B) : ad a (-b) = -ad a b := by
  simp only [ad_apply, mul_neg, neg_mul]
  abel

/-- Additivity in the left argument of `ad`. -/
theorem ad_add_left {B : Type*} [Ring B] (a₁ a₂ b : B) :
    ad (a₁ + a₂) b = ad a₁ b + ad a₂ b := by
  simp only [ad_apply, add_mul, mul_add]
  abel

/-- Additivity in the right argument of `ad`. -/
theorem ad_add_right {B : Type*} [Ring B] (a b₁ b₂ : B) :
    ad a (b₁ + b₂) = ad a b₁ + ad a b₂ := by
  simp only [ad_apply, mul_add, add_mul]
  abel

/-- Scalar homogeneity in the left argument of `ad`. -/
theorem ad_smul_left {B : Type*} [Ring B] {R : Type*} [Monoid R] [DistribMulAction R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (r : R) (a b : B) :
    ad (r • a) b = r • ad a b := by
  simp only [ad_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar homogeneity in the right argument of `ad`. -/
theorem ad_smul_right {B : Type*} [Ring B] {R : Type*} [Monoid R] [DistribMulAction R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (r : R) (a b : B) :
    ad a (r • b) = r • ad a b := by
  simp only [ad_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

end AdjointMapping

section ExponentialConjugation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The bounded `ℝ`-linear adjoint operator `b ↦ [a, b]` on a real normed algebra `B`. -/
noncomputable def adCLM (a : B) : B →L[ℝ] B :=
  ContinuousLinearMap.mul ℝ B a - (ContinuousLinearMap.mul ℝ B).flip a

/-- Definition unfolding for `adCLM`. -/
theorem adCLM_def (a : B) :
    adCLM a = ContinuousLinearMap.mul ℝ B a - (ContinuousLinearMap.mul ℝ B).flip a := by rfl

/-- Pointwise evaluation of `adCLM`. -/
@[simp, grind =]
theorem adCLM_apply (a b : B) : adCLM a b = ad a b := by
  simp [adCLM_def, ad_apply]

variable [CompleteSpace B]

/-- First derivative of exponential conjugation `t ↦ exp (g t • a) * b * exp (-g t • a)`. -/
theorem hasDerivAt_exp_smul_conj {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (a b : B) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (g τ • a) * b * NormedSpace.exp (-g τ • a))
      (g' • (NormedSpace.exp (g t • a) * ad a b * NormedSpace.exp (-g t • a))) t := by
  have h1 : HasDerivAt (fun τ ↦ NormedSpace.exp (g τ • a))
      (g' • (NormedSpace.exp (g t • a) * a)) t :=
    (hasDerivAt_exp_smul_const a (g t)).scomp t hg
  have h2 : HasDerivAt (fun τ ↦ NormedSpace.exp (-g τ • a))
      ((-g') • (NormedSpace.exp (-g t • a) * a)) t := by
    have hcomp := (hasDerivAt_exp_smul_const a (-g t)).scomp t hg.neg
    simpa only [Function.comp_def, Pi.neg_apply, neg_smul] using hcomp
  have hcomm : NormedSpace.exp (-g t • a) * a = a * NormedSpace.exp (-g t • a) :=
    (Commute.smul_left (Commute.refl a) (-g t)).exp_left.eq
  refine ((h1.mul_const b).mul h2).congr_deriv ?_
  rw [hcomm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, neg_smul g', ← sub_eq_add_neg,
    ← smul_sub, ad_apply]
  congr 1
  noncomm_ring

/-- Hadamard's lemma for exponential conjugation in a real Banach algebra:
`exp (adCLM a) b = exp a * b * exp (-a)`. -/
theorem exp_adCLM_apply (a b : B) :
    NormedSpace.exp (adCLM a) b = NormedSpace.exp a * b * NormedSpace.exp (-a) := by
  let φ : ℝ → B := fun t ↦ NormedSpace.exp (t • a) * b * NormedSpace.exp (-t • a)
  have hφ : ∀ t : ℝ, HasDerivAt φ ((fun _ : ℝ ↦ adCLM a) t (φ t)) t := by
    intro t
    have hcomm₁ : NormedSpace.exp (t • a) * a = a * NormedSpace.exp (t • a) :=
      (Commute.smul_left (Commute.refl a) t).exp_left.eq
    have hcomm₂ : NormedSpace.exp (-t • a) * a = a * NormedSpace.exp (-t • a) :=
      (Commute.smul_left (Commute.refl a) (-t)).exp_left.eq
    have h1 : NormedSpace.exp (t • a) * (a * b) * NormedSpace.exp (-t • a) =
        a * (NormedSpace.exp (t • a) * b * NormedSpace.exp (-t • a)) := by
      rw [← mul_assoc (NormedSpace.exp (t • a)) a b, hcomm₁]
      noncomm_ring
    have h2 : NormedSpace.exp (t • a) * (b * a) * NormedSpace.exp (-t • a) =
        NormedSpace.exp (t • a) * b * NormedSpace.exp (-t • a) * a := by
      calc NormedSpace.exp (t • a) * (b * a) * NormedSpace.exp (-t • a)
          = (NormedSpace.exp (t • a) * b) * (a * NormedSpace.exp (-t • a)) := by noncomm_ring
        _ = (NormedSpace.exp (t • a) * b) * (NormedSpace.exp (-t • a) * a) := by rw [hcomm₂]
        _ = NormedSpace.exp (t • a) * b * NormedSpace.exp (-t • a) * a := by noncomm_ring
    refine (hasDerivAt_exp_smul_conj (hasDerivAt_id t) a b).congr_deriv ?_
    simp only [id_eq, one_smul, adCLM_apply, ad_apply, φ]
    rw [mul_sub, sub_mul, h1, h2]
  have heq := TauCeti.eq_linearPropagator_apply (M := fun _ : ℝ ↦ adCLM a) continuous_const hφ 1 0
  have hprop : TauCeti.linearPropagator (fun _ : ℝ ↦ adCLM a) 1 0 = NormedSpace.exp (adCLM a) := by
    rw [TauCeti.linearPropagator_const, sub_zero, one_smul]
  simpa [φ, hprop] using heq.symm

/-- Second derivative of exponential conjugation `t ↦ exp (g t • a) * b * exp (-g t • a)`,
expressed as the derivative of the first-derivative curve. -/
theorem hasDerivAt_exp_smul_conj_second {g : ℝ → ℝ} {g' : ℝ → ℝ} {g'' t : ℝ}
    (hg : HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' t) (a b : B) :
    HasDerivAt
      (fun τ ↦ g' τ • (NormedSpace.exp (g τ • a) * ad a b * NormedSpace.exp (-g τ • a)))
      (g'' • (NormedSpace.exp (g t • a) * ad a b * NormedSpace.exp (-g t • a)) +
        (g' t ^ 2) • (NormedSpace.exp (g t • a) * ad a (ad a b) * NormedSpace.exp (-g t • a)))
      t := by
  convert hg'.smul (hasDerivAt_exp_smul_conj hg a (ad a b)) using 1
  rw [add_comm, smul_smul, sq]

end ExponentialConjugation

section ComplexAndUnitaryConjugation

/-- First derivative of imaginary-scaled exponential conjugation
`t ↦ exp ((I * g t) • A) * B * exp (-(I * g t) • A)` in a complex Banach algebra. -/
theorem hasDerivAt_exp_I_smul_conj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (A B : B) :
    HasDerivAt
      (fun τ ↦ NormedSpace.exp ((Complex.I * g τ) • A) * B *
        NormedSpace.exp (-(Complex.I * g τ) • A))
      ((Complex.I * g') • (NormedSpace.exp ((Complex.I * g t) • A) * ad A B *
        NormedSpace.exp (-(Complex.I * g t) • A))) t := by
  have hsmul (r : ℝ) : (Complex.I * (r : ℂ)) • A = r • (Complex.I • A) := by
    rw [mul_comm, ← smul_smul, Complex.coe_smul]
  have hneg (r : ℝ) : -(Complex.I * (r : ℂ)) • A = -r • (Complex.I • A) := by
    rw [neg_smul, hsmul r, ← neg_smul]
  have hfn : (fun τ ↦ NormedSpace.exp ((Complex.I * (g τ : ℂ)) • A) * B *
      NormedSpace.exp (-(Complex.I * (g τ : ℂ)) • A)) =
      fun τ ↦ NormedSpace.exp (g τ • (Complex.I • A)) * B *
        NormedSpace.exp (-g τ • (Complex.I • A)) := by
    ext τ
    rw [hsmul (g τ), hneg (g τ)]
  rw [hfn]
  refine (hasDerivAt_exp_smul_conj hg (Complex.I • A) B).congr_deriv ?_
  rw [ad_smul_left Complex.I A B, mul_smul_comm Complex.I, smul_mul_assoc Complex.I,
    ← Complex.coe_smul g', smul_smul, mul_comm (g' : ℂ), ← hsmul (g t), ← hneg (g t)]

private lemma smul_I_mem_skewAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    (Complex.I * (r : ℂ)) • A ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, star_smul, hA.star_eq, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, mul_comm (r : ℂ), neg_mul, neg_smul]

/-- Conjugation by `exp ((I * r) • A)` for a self-adjoint bounded operator `A` on a complex
Hilbert space preserves the operator norm. -/
theorem norm_exp_I_smul_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (B : E →L[ℂ] E) (r : ℝ) :
    ‖NormedSpace.exp ((Complex.I * r) • A) * B * NormedSpace.exp (-(Complex.I * r) • A)‖ =
      ‖B‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hskew₁ : (Complex.I * (r : ℂ)) • A ∈ skewAdjoint (E →L[ℂ] E) :=
    smul_I_mem_skewAdjoint hA r
  have hskew₂ : -(Complex.I * (r : ℂ)) • A ∈ skewAdjoint (E →L[ℂ] E) := by
    rw [neg_smul]
    exact (skewAdjoint (E →L[ℂ] E)).neg_mem hskew₁
  have hU₁ : NormedSpace.exp ((Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew₁
  have hU₂ : NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew₂
  rw [CStarRing.norm_mul_mem_unitary _ hU₂, CStarRing.norm_mem_unitary_mul B hU₁]

/-- Action of `exp ((I * r) • A)` for a self-adjoint bounded operator `A` on a complex Hilbert
space preserves the vector 2-norm. -/
theorem norm_exp_I_smul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) (ψ : E) :
    ‖NormedSpace.exp ((Complex.I * r) • A) ψ‖ = ‖ψ‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (smul_I_mem_skewAdjoint hA r)) ψ

/-- Action of `exp ((I * r) • A)` for a self-adjoint operator `A` on `EuclideanSpace ℂ ι`
preserves `rescaledNorm`. -/
theorem rescaledNorm_exp_I_smul_apply {ι : Type*} [Fintype ι]
    {A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hA : IsSelfAdjoint A) (r : ℝ)
    (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm (NormedSpace.exp ((Complex.I * r) • A) ψ) = rescaledNorm ψ := by
  simp only [rescaledNorm_apply, norm_exp_I_smul_apply hA r ψ]

end ComplexAndUnitaryConjugation

/-! ### Time-Domain Supremum Norm -/

section SupNorm

/-- The time-domain supremum norm `‖f‖_∞ = sup_{t ∈ [0, T]} |f t|` of a scalar-valued function
`f : ℝ → ℝ` on `[0, T]`. -/
noncomputable def supNormIcc (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Set.Icc 0 T)

/-- Function-level unfolding of `supNormIcc`. -/
theorem supNormIcc_def (f : ℝ → ℝ) :
    supNormIcc f = fun T ↦ sSup ((fun t ↦ |f t|) '' Set.Icc 0 T) := by rfl

/-- Pointwise evaluation of `supNormIcc`. -/
@[simp, grind =]
theorem supNormIcc_apply (f : ℝ → ℝ) (T : ℝ) :
    supNormIcc f T = sSup ((fun t ↦ |f t|) '' Set.Icc 0 T) := by rfl

/-- Nonnegativity of `supNormIcc`. -/
theorem supNormIcc_nonneg (f : ℝ → ℝ) (T : ℝ) : 0 ≤ supNormIcc f T := by
  rw [supNormIcc_apply]
  exact Real.sSup_nonneg fun y ⟨t, _, hy⟩ ↦ hy ▸ abs_nonneg (f t)

/-- Pointwise bound by `supNormIcc` for a function continuous on `[0, T]`. -/
theorem abs_le_supNormIcc {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |f t| ≤ supNormIcc f T := by
  rw [supNormIcc_apply]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨t, ht, rfl⟩

/-- Uniform bound on `[0, T]` implies an upper bound on `supNormIcc`. -/
theorem supNormIcc_le_of_forall {f : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) : supNormIcc f T ≤ C := by
  rw [supNormIcc_apply]
  exact Real.sSup_le (fun y ⟨t, ht, hy⟩ ↦ hy ▸ hf t ht) hC

/-- Time-shift bound for `supNormIcc`: for `[a, a + h] ⊆ [0, T]`, the supremum
norm of `τ ↦ f (a + τ)` on `[0, h]` is at most `supNormIcc f T`. -/
theorem supNormIcc_shift {f : ℝ → ℝ} {a h T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (ha : 0 ≤ a) (haT : a + h ≤ T) :
    supNormIcc (fun τ ↦ f (a + τ)) h ≤ supNormIcc f T := by
  refine supNormIcc_le_of_forall (supNormIcc_nonneg f T) fun τ hτ ↦ ?_
  exact abs_le_supNormIcc hf ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Monotonicity of `supNormIcc` with respect to the interval endpoint `T`. -/
theorem supNormIcc_mono {f : ℝ → ℝ} {T₁ T₂ : ℝ} (hf : ContinuousOn f (Set.Icc 0 T₂))
    (hT : T₁ ≤ T₂) : supNormIcc f T₁ ≤ supNormIcc f T₂ := by
  simpa using supNormIcc_shift hf le_rfl (by simpa using hT)

end SupNorm

/-! ### Taylor's Theorem with Integral Remainder -/

section TaylorRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Taylor's theorem with integral remainder on `[a, t]` for a `C^k` function `f : ℝ → E`
(`1 ≤ k`, `a ≤ t`). -/
theorem taylor_integral_remainder_Icc {f : ℝ → E} {k : ℕ} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    {a t : ℝ} (hat : a ≤ t) :
    f t = (∑ j ∈ Finset.range k, ((Nat.factorial j : ℝ)⁻¹ * (t - a) ^ j) • iteratedDeriv j f a) +
      ∫ s in a..t, ((t - s) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) • iteratedDeriv k f s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  rcases hat.eq_or_lt with rfl | hlt
  · simp only [Finset.sum_range_succ', sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one, iteratedDeriv_zero, one_smul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, mul_zero, zero_smul, Finset.sum_const_zero,
      add_zero, zero_add, intervalIntegral.integral_same]
  · have hu : uIcc a t = Set.Icc a t := Set.uIcc_of_le hat
    have huniq : UniqueDiffOn ℝ (uIcc a t) := hu ▸ uniqueDiffOn_Icc hlt
    have htay := taylor_integral_remainder (f := f) (x := t) (x₀ := a) (n := n) hf.contDiffOn
    have hpoly : taylorWithinEval f n (uIcc a t) a t =
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.factorial j : ℝ)⁻¹ * (t - a) ^ j) • iteratedDeriv j f a := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (Finset.mem_range.mp hj).le
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hf.of_le hjle).contDiffAt left_mem_uIcc]
    have hint :
        (∫ s in a..t, ((t - s) ^ n / (Nat.factorial n : ℝ)) •
          iteratedDerivWithin (n + 1) f (uIcc a t) s) =
          ∫ s in a..t, ((t - s) ^ n / (Nat.factorial n : ℝ)) • iteratedDeriv (n + 1) f s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hf.contDiffAt hs]
    rw [hpoly, hint] at htay
    exact eq_add_of_sub_eq' htay

/-- First-order fundamental theorem of calculus / Taylor expansion on `[a, t]` for a `C^1` function
`f : ℝ → E`. -/
theorem taylor_order_one_Icc {f : ℝ → E} (hf : ContDiff ℝ 1 f) {a t : ℝ} (hat : a ≤ t) :
    f t = f a + ∫ s in a..t, deriv f s := by
  have h := taylor_integral_remainder_Icc (k := 1) le_rfl hf hat
  simpa using h

/-- Second-order Taylor expansion with integral remainder on `[a, t]` for a `C^2` function
`f : ℝ → E`. -/
theorem taylor_order_two_Icc {f : ℝ → E} (hf : ContDiff ℝ 2 f) {a t : ℝ} (hat : a ≤ t) :
    f t = f a + (t - a) • deriv f a + ∫ s in a..t, (t - s) • iteratedDeriv 2 f s := by
  have h := taylor_integral_remainder_Icc (k := 2) (by decide) hf hat
  simpa [Finset.sum_range_succ, Nat.factorial] using h

end TaylorRemainder

/-! ### Variation of Parameters Formula -/

section VariationOfParameters

private lemma hasDerivAt_linearPropagator_extendIcc_right_mem {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {T : ℝ} (hT : 0 ≤ T) {H : ℝ → B}
    (hH : ContinuousOn H (Set.Icc 0 T)) {t s : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hs : s ∈ uIcc (0 : ℝ) t) :
    s ∈ Set.Icc 0 T ∧
      HasDerivAt (fun σ ↦ TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t σ)
        (-(TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s * H s)) s := by
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hH_ext : Continuous (TauCeti.extendIcc 0 T hT H) :=
    TauCeti.continuous_extendIcc_of_continuousOn hT hH
  refine ⟨hsT, ?_⟩
  simpa only [TauCeti.extendIcc_of_mem hT H hsT] using
    TauCeti.hasDerivAt_linearPropagator_right hH_ext t s

private lemma intervalIntegrable_linearPropagator_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAlgebra ℝ (E →L[𝕜] E)]
    [CompleteSpace (E →L[𝕜] E)] {T : ℝ} (hT : 0 ≤ T) {H : ℝ → E →L[𝕜] E} {r : ℝ → E}
    (hH : ContinuousOn H (Set.Icc 0 T)) (hr : ContinuousOn r (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable
      (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s (r s))
      MeasureTheory.volume 0 t := by
  have hH_ext : Continuous (TauCeti.extendIcc 0 T hT H) :=
    TauCeti.continuous_extendIcc_of_continuousOn hT hH
  have hcont : ContinuousOn
      (fun s ↦ TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s (r s)) (Set.Icc 0 t) :=
    ((TauCeti.continuous_linearPropagator hH_ext).comp
      (continuous_const.prodMk continuous_id)).continuousOn.clm_apply
      (hr.mono (Set.Icc_subset_Icc_right ht.2))
  exact hcont.intervalIntegrable_of_Icc ht.1

/-- Variation of parameters formula on `[0, T]` in a real Banach algebra `B`: if `U_tilde` solves
`U_tilde' t = H t * U_tilde t + R t` on `[0, T]` with `U_tilde 0 = 1`, then
`U_tilde t = U(t, 0) + ∫₀ᵗ U(t, s) * R s ds`, where `U` is the two-parameter linear propagator
of the clamped extension `TauCeti.extendIcc 0 T hT H`. -/
theorem variation_of_parameters_algebra_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {T : ℝ} (hT : 0 ≤ T) {H R : ℝ → B}
    (hH : ContinuousOn H (Set.Icc 0 T)) (hR : ContinuousOn R (Set.Icc 0 T))
    {U_tilde : ℝ → B} (hU₀ : U_tilde 0 = 1)
    (hU : ∀ t ∈ Set.Icc 0 T, HasDerivAt U_tilde (H t * U_tilde t + R t) t) :
    ∀ t ∈ Set.Icc 0 T,
      U_tilde t = TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t 0 +
        ∫ s in (0 : ℝ)..t, TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s * R s := by
  intro t ht
  let H_ext := TauCeti.extendIcc 0 T hT H
  have hH_ext : Continuous H_ext := TauCeti.continuous_extendIcc_of_continuousOn hT hH
  let φ : ℝ → B := fun s ↦ TauCeti.linearPropagator H_ext t s * U_tilde s
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt φ (TauCeti.linearPropagator H_ext t s * R s) s := by
    intro s hs
    obtain ⟨hsT, hprop⟩ := hasDerivAt_linearPropagator_extendIcc_right_mem hT hH ht hs
    refine (hprop.mul (hU s hsT)).congr_deriv ?_
    simp only [neg_mul, mul_add, mul_assoc, neg_add_cancel_left]
    rfl
  have hint : IntervalIntegrable
      (fun s ↦ TauCeti.linearPropagator H_ext t s * R s) MeasureTheory.volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ TauCeti.linearPropagator H_ext t s * R s) (Set.Icc 0 t) :=
      ((TauCeti.continuous_linearPropagator hH_ext).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hR.mono (Set.Icc_subset_Icc_right ht.2))
    exact hcont.intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hφ0 : φ 0 = TauCeti.linearPropagator H_ext t 0 := by simp [φ, hU₀]
  have hφt : φ t = U_tilde t := by simp [φ, TauCeti.linearPropagator_self hH_ext t]
  rw [hφt, hφ0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Variation of parameters formula on `[0, T]` in a real Banach space `E`: if `u_tilde` solves
`u_tilde' t = H t (u_tilde t) + r t` on `[0, T]` with `u_tilde 0 = u₀`, then
`u_tilde t = U(t, 0) u₀ + ∫₀ᵗ U(t, s) (r s) ds`, where `U` is the two-parameter linear propagator
of the clamped extension `TauCeti.extendIcc 0 T hT H`. -/
theorem variation_of_parameters_vector_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {H : ℝ → E →L[ℝ] E} {r : ℝ → E}
    (hH : ContinuousOn H (Set.Icc 0 T)) (hr : ContinuousOn r (Set.Icc 0 T))
    {u_tilde : ℝ → E} {u₀ : E} (hu₀ : u_tilde 0 = u₀)
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u_tilde (H t (u_tilde t) + r t) t) :
    ∀ t ∈ Set.Icc 0 T,
      u_tilde t = TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t 0 u₀ +
        ∫ s in (0 : ℝ)..t, TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s (r s) := by
  intro t ht
  let H_ext := TauCeti.extendIcc 0 T hT H
  have hH_ext : Continuous H_ext := TauCeti.continuous_extendIcc_of_continuousOn hT hH
  let ψ : ℝ → E := fun s ↦ TauCeti.linearPropagator H_ext t s (u_tilde s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt ψ (TauCeti.linearPropagator H_ext t s (r s)) s := by
    intro s hs
    obtain ⟨hsT, hprop⟩ := hasDerivAt_linearPropagator_extendIcc_right_mem hT hH ht hs
    refine (hprop.clm_apply (hu s hsT)).congr_deriv ?_
    simp only [neg_apply, mul_apply_eq_comp, map_add, neg_add_cancel_left]
    rfl
  have hint := intervalIntegrable_linearPropagator_apply hT hH hr ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hψ0 : ψ 0 = TauCeti.linearPropagator H_ext t 0 u₀ := by simp [ψ, hu₀]
  have hψt : ψ t = u_tilde t := by simp [ψ, TauCeti.linearPropagator_self hH_ext t]
  rw [hψt, hψ0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Variation of parameters formula on `[0, T]` in a complex Banach space `E` for a continuous
path of `ℂ`-linear operators `H : ℝ → E →L[ℂ] E`. -/
theorem variation_of_parameters_vector_complex_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {H : ℝ → E →L[ℂ] E} {r : ℝ → E}
    (hH : ContinuousOn H (Set.Icc 0 T)) (hr : ContinuousOn r (Set.Icc 0 T))
    {u_tilde : ℝ → E} {u₀ : E} (hu₀ : u_tilde 0 = u₀)
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u_tilde (H t (u_tilde t) + r t) t) :
    ∀ t ∈ Set.Icc 0 T,
      u_tilde t = TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t 0 u₀ +
        ∫ s in (0 : ℝ)..t, TauCeti.linearPropagator (TauCeti.extendIcc 0 T hT H) t s (r s) := by
  intro t ht
  let H_ext := TauCeti.extendIcc 0 T hT H
  have hH_ext : Continuous H_ext := TauCeti.continuous_extendIcc_of_continuousOn hT hH
  let ψ : ℝ → E := fun s ↦ TauCeti.linearPropagator H_ext t s (u_tilde s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt ψ (TauCeti.linearPropagator H_ext t s (r s)) s := by
    intro s hs
    obtain ⟨hsT, hprop⟩ := hasDerivAt_linearPropagator_extendIcc_right_mem hT hH ht hs
    let toReal : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
    refine ((toReal.hasFDerivAt.comp_hasDerivAt s hprop).clm_apply (hu s hsT)).congr_deriv ?_
    simp only [toReal, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.coe_restrictScalarsIsometry, Function.comp_apply, map_add]
    change (-(TauCeti.linearPropagator H_ext t s * H s)) (u_tilde s) +
        (TauCeti.linearPropagator H_ext t s (H s (u_tilde s)) +
          TauCeti.linearPropagator H_ext t s (r s)) =
      TauCeti.linearPropagator H_ext t s (r s)
    simp only [neg_apply, mul_apply_eq_comp, neg_add_cancel_left]
  have hint := intervalIntegrable_linearPropagator_apply hT hH hr ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hψ0 : ψ 0 = TauCeti.linearPropagator H_ext t 0 u₀ := by simp [ψ, hu₀]
  have hψt : ψ t = u_tilde t := by simp [ψ, TauCeti.linearPropagator_self hH_ext t]
  rw [hψt, hψ0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

end VariationOfParameters

end Papers.arxiv_2012_13105
