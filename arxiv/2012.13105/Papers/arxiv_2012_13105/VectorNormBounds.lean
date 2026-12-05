module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.TrotterSchemes

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Commutator Hypotheses and Vector-Norm Exchange Estimates

Formalization of  (`HasCommutatorBound`) and
 Parts 1–3 (`main.tex:617-780`) of Dong An, Di Fang, and Lin Lin,
*Time-dependent unbounded Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Commutator bound hypothesis**:
  `HasCommutatorBound`, `hasCommutatorBound_iff`,
  `HasCommutatorBound.isSelfAdjoint_left`,
  `HasCommutatorBound.re_inner_nonneg`,
  `hasCommutatorBound_iff_rescaledNorm`,
  `hasCommutatorBound_of_rescaledNorm`.
- **First-order gradient domination ( Part 1)**:
  `vector_norm_diff_sq_le`, `vector_norm_diff_le`,
  `rescaledNorm_diff_sq_le`, `rescaledNorm_diff_le`.
- **Single-exponential exchange bound ( Part 2)**:
  `vector_norm_laplacian_exp_le`,
  `rescaledNorm_laplacian_exp_le`.
- **Product of imaginary-time exponentials and multi-step exchange estimates
  ( Part 3)**:
  `expProdOp`, `expProdOp_def`,
  `expProdOp_zero`, `expProdOp_succ`,
  `expProdOp_one`, `expProdOp_two`,
  `expProdOp_three`, `expProdOp_mem_unitary`,
  `norm_expProdOp_apply`, `rescaledNorm_expProdOp_apply`,
  `norm_laplacian_expProdOp_le`,
  `norm_potential_expProdOp_le`,
  `norm_comm_expProdOp_le`,
  `norm_comm2_lap_expProdOp_le`,
  `norm_comm2_pot_le_of_commutatorBound`,
  `norm_comm2_pot_expProdOp_le`,
  `vector_norm_exchange_prod`,
  `rescaledNorm_exchange_prod`,
  `rescaledNorm_exchange_prod_of_rescaledNorm`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 5:
  -  (`main.tex:617-627`, ,
    ): `HasCommutatorBound` and accompanying API.
  -  Part 1 (`main.tex:658-661`, ,
    ): `vector_norm_diff_sq_le`,
    `vector_norm_diff_le`, `rescaledNorm_diff_sq_le`,
    `rescaledNorm_diff_le`.
  -  Part 2 (`main.tex:662-669`, ):
    `vector_norm_laplacian_exp_le`,
    `rescaledNorm_laplacian_exp_le`.
  -  Part 3 (`main.tex:670-681`, ):
    `expProdOp`, explicit-constant bounds,
    `vector_norm_exchange_prod`,
    `rescaledNorm_exchange_prod`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_2012_13105

/-! ### Commutator Bound Assumption -/

section CommutatorAssumption

/-- Commutator bound assumption on a complex Hilbert space `E`: `H₁ = D₁† * D₁` is positive
semidefinite and the first- and second-order commutators `[H₁, H₂]` and `[H₁, [H₁, H₂]]` satisfy
relative vector-norm bounds with nonnegative constants `C₁, C₂`. -/
structure HasCommutatorBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H₁ H₂ D₁ : E →L[ℂ] E) (C₁ C₂ : ℝ) : Prop where
  /-- Factorization `H₁ = D₁† * D₁` of the principal Hamiltonian. -/
  hH₁_eq : H₁ = ContinuousLinearMap.adjoint D₁ * D₁
  /-- Nonnegativity of the first-order commutator constant `C₁`. -/
  hC₁_nonneg : 0 ≤ C₁
  /-- Nonnegativity of the second-order nested commutator constant `C₂`. -/
  hC₂_nonneg : 0 ≤ C₂
  /-- First-order commutator bound `‖[H₁, H₂] v‖ ≤ C₁ (‖D₁ v‖ + ‖v‖)`. -/
  comm_bound₁ : ∀ v : E, ‖ad H₁ H₂ v‖ ≤ C₁ * (‖D₁ v‖ + ‖v‖)
  /-- Second-order nested commutator bound `‖[H₁, [H₁, H₂]] v‖ ≤ C₂ (‖H₁ v‖ + ‖v‖)`. -/
  comm_bound₂ : ∀ v : E, ‖ad H₁ (ad H₁ H₂) v‖ ≤ C₂ * (‖H₁ v‖ + ‖v‖)

/-- Equivalence unfolding `HasCommutatorBound` into its five fields. -/
@[simp, grind =]
theorem hasCommutatorBound_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H₁ H₂ D₁ : E →L[ℂ] E) (C₁ C₂ : ℝ) :
    HasCommutatorBound H₁ H₂ D₁ C₁ C₂ ↔
      H₁ = ContinuousLinearMap.adjoint D₁ * D₁ ∧
      0 ≤ C₁ ∧
      0 ≤ C₂ ∧
      (∀ v : E, ‖ad H₁ H₂ v‖ ≤ C₁ * (‖D₁ v‖ + ‖v‖)) ∧
      (∀ v : E, ‖ad H₁ (ad H₁ H₂) v‖ ≤ C₂ * (‖H₁ v‖ + ‖v‖)) :=
  ⟨fun h ↦ ⟨h.hH₁_eq, h.hC₁_nonneg, h.hC₂_nonneg, h.comm_bound₁, h.comm_bound₂⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Under `HasCommutatorBound`, the operator `H₁ = D₁† * D₁` is self-adjoint. -/
theorem HasCommutatorBound.isSelfAdjoint_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (h : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) : IsSelfAdjoint H₁ := by
  rw [h.hH₁_eq, ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_iff, star_mul, star_star]

/-- Under `HasCommutatorBound`, the operator `H₁ = D₁† * D₁` has nonnegative
expectation value `0 ≤ RCLike.re ⟪H₁ v, v⟫_ℂ` for every vector `v`. -/
theorem HasCommutatorBound.re_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (h : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (v : E) :
    0 ≤ RCLike.re ⟪H₁ v, v⟫_ℂ := by
  have hin : ⟪H₁ v, v⟫_ℂ = ⟪D₁ v, D₁ v⟫_ℂ := by
    simp only [h.hH₁_eq, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
  simp only [hin, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg ‖D₁ v‖

/-- On `EuclideanSpace ℂ ι` with nonempty finite index type `ι`,
`HasCommutatorBound` is equivalent to the corresponding commutator inequalities in
`rescaledNorm`. -/
theorem hasCommutatorBound_iff_rescaledNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (H₁ H₂ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (C₁ C₂ : ℝ) :
    HasCommutatorBound H₁ H₂ D₁ C₁ C₂ ↔
      H₁ = ContinuousLinearMap.adjoint D₁ * D₁ ∧
      0 ≤ C₁ ∧
      0 ≤ C₂ ∧
      (∀ v, rescaledNorm (ad H₁ H₂ v) ≤ C₁ * (rescaledNorm (D₁ v) + rescaledNorm v)) ∧
      (∀ v, rescaledNorm (ad H₁ (ad H₁ H₂) v) ≤
        C₂ * (rescaledNorm (H₁ v) + rescaledNorm v)) := by
  have hs : 0 < (Real.sqrt (Fintype.card ι))⁻¹ := by positivity
  rw [hasCommutatorBound_iff]
  refine and_congr_right fun _h1 ↦ and_congr_right fun _h2 ↦ and_congr_right fun _h3 ↦
    and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun v ↦ ?_)
  · simp only [rescaledNorm_apply, ← mul_add, mul_left_comm C₁, mul_le_mul_iff_right₀ hs]
  · simp only [rescaledNorm_apply, ← mul_add, mul_left_comm C₂, mul_le_mul_iff_right₀ hs]

/-- Construct `HasCommutatorBound` on `EuclideanSpace ℂ ι` (`[Nonempty ι]`)
from commutator bounds measured in `rescaledNorm`. -/
theorem hasCommutatorBound_of_rescaledNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {H₁ H₂ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {C₁ C₂ : ℝ}
    (hH₁ : H₁ = ContinuousLinearMap.adjoint D₁ * D₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcomm₁ : ∀ v, rescaledNorm (ad H₁ H₂ v) ≤ C₁ * (rescaledNorm (D₁ v) + rescaledNorm v))
    (hcomm₂ : ∀ v, rescaledNorm (ad H₁ (ad H₁ H₂) v) ≤
      C₂ * (rescaledNorm (H₁ v) + rescaledNorm v)) :
    HasCommutatorBound H₁ H₂ D₁ C₁ C₂ :=
  (hasCommutatorBound_iff_rescaledNorm H₁ H₂ D₁ C₁ C₂).mpr
    ⟨hH₁, hC₁, hC₂, hcomm₁, hcomm₂⟩

end CommutatorAssumption

/-! ### Part 1: First-Order Gradient Domination ( Part 1) -/

section GradientDomination

/-- **Gradient-norm squared bound**: if `H₁ = D₁† * D₁` on a complex
Hilbert space `E`, then `‖D₁ v‖² ≤ ‖v‖ ‖H₁ v‖` for every `v : E`. -/
theorem vector_norm_diff_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ D₁ : E →L[ℂ] E} (hH₁ : H₁ = ContinuousLinearMap.adjoint D₁ * D₁)
    (v : E) : ‖D₁ v‖ ^ 2 ≤ ‖v‖ * ‖H₁ v‖ := by
  have hin : (‖D₁ v‖ ^ 2 : ℝ) = RCLike.re ⟪v, H₁ v⟫_ℂ := by
    have hinner : ⟪v, H₁ v⟫_ℂ = ⟪D₁ v, D₁ v⟫_ℂ := by
      simp only [hH₁, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    simp only [hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hin]
  exact (RCLike.re_le_norm ⟪v, H₁ v⟫_ℂ).trans (norm_inner_le_norm v (H₁ v))

/-- **First-order gradient domination**: if `H₁ = D₁† * D₁` on a complex
Hilbert space `E`, then `‖D₁ v‖ ≤ ‖H₁ v‖ + ‖v‖` for every `v : E`. -/
theorem vector_norm_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ D₁ : E →L[ℂ] E} (hH₁ : H₁ = ContinuousLinearMap.adjoint D₁ * D₁)
    (v : E) : ‖D₁ v‖ ≤ ‖H₁ v‖ + ‖v‖ := by
  have hsq : ‖D₁ v‖ ^ 2 ≤ (‖H₁ v‖ + ‖v‖) ^ 2 := by
    have h1 := vector_norm_diff_sq_le hH₁ v
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖H₁ v‖]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))).2

/-- Rescaled 2-norm squared gradient bound on `EuclideanSpace ℂ ι`: if `H₁ = D₁† * D₁`, then
`rescaledNorm (D₁ v) ^ 2 ≤ rescaledNorm v * rescaledNorm (H₁ v)`. -/
theorem rescaledNorm_diff_sq_le {ι : Type*} [Fintype ι]
    {H₁ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH₁ : H₁ = ContinuousLinearMap.adjoint D₁ * D₁) (v : EuclideanSpace ℂ ι) :
    rescaledNorm (D₁ v) ^ 2 ≤ rescaledNorm v * rescaledNorm (H₁ v) := by
  simp only [rescaledNorm_apply]
  have hsq : ‖D₁ v‖ ^ 2 ≤ ‖v‖ * ‖H₁ v‖ := vector_norm_diff_sq_le hH₁ v
  calc ((Real.sqrt (Fintype.card ι))⁻¹ * ‖D₁ v‖) ^ 2
      = ((Real.sqrt (Fintype.card ι))⁻¹) ^ 2 * ‖D₁ v‖ ^ 2 := by ring
    _ ≤ ((Real.sqrt (Fintype.card ι))⁻¹) ^ 2 * (‖v‖ * ‖H₁ v‖) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Real.sqrt (Fintype.card ι))⁻¹ * ‖v‖) *
          ((Real.sqrt (Fintype.card ι))⁻¹ * ‖H₁ v‖) := by ring

/-- First-order gradient domination in `rescaledNorm` on `EuclideanSpace ℂ ι`:
if `H₁ = D₁† * D₁`, then `rescaledNorm (D₁ v) ≤ rescaledNorm (H₁ v) + rescaledNorm v`. -/
theorem rescaledNorm_diff_le {ι : Type*} [Fintype ι]
    {H₁ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH₁ : H₁ = ContinuousLinearMap.adjoint D₁ * D₁) (v : EuclideanSpace ℂ ι) :
    rescaledNorm (D₁ v) ≤ rescaledNorm (H₁ v) + rescaledNorm v := by
  simp only [rescaledNorm_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (vector_norm_diff_le hH₁ v) (by positivity)

end GradientDomination

/-! ### Part 2: Single-Exponential Exchange Bound ( Part 2) -/

section SingleExponentialExchange

/-- **Single-exponential exchange bound**: under
`HasCommutatorBound H₁ H₂ D₁ C₁ C₂` with self-adjoint `H₂` and step condition
`(C₁ + ‖H₂‖) * |ξ| ≤ 1 / 2`, we have `‖H₁ (exp((I * ξ) • H₂) v)‖ ≤ 2 * (‖H₁ v‖ + ‖v‖)`. -/
theorem vector_norm_laplacian_exp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (h : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {ξ : ℝ} (hξ : (C₁ + ‖H₂‖) * |ξ| ≤ 1 / 2) (v : E) :
    ‖H₁ (NormedSpace.exp ((Complex.I * (ξ : ℂ)) • H₂) v)‖ ≤ 2 * (‖H₁ v‖ + ‖v‖) := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  let B : E →L[ℂ] E := (Complex.I * (ξ : ℂ)) • H₂
  let w : ℝ → E := fun τ ↦ NormedSpace.exp (τ • B) v
  let f : ℝ → E := fun τ ↦ H₁ (w τ)
  let L : (E →L[ℂ] E) →L[ℝ] E := (H₁.comp (ContinuousLinearMap.apply ℂ E v)).restrictScalars ℝ
  have hsmul (τ : ℝ) : τ • B = (Complex.I * ((τ * ξ : ℝ) : ℂ)) • H₂ := by
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hexp_deriv (τ : ℝ) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (τ • B)) τ :=
    hasDerivAt_exp_smul_const' B τ
  have hf_deriv (τ : ℝ) :
      HasDerivAt f (H₁ ((B * NormedSpace.exp (τ • B)) v)) τ :=
    L.hasFDerivAt.comp_hasDerivAt τ (hexp_deriv τ)
  have hexp_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • B) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hexp_deriv τ).continuousAt
  have hderiv_eq : deriv f = fun τ : ℝ ↦ H₁ ((B * NormedSpace.exp (τ • B)) v) :=
    funext fun τ ↦ (hf_deriv τ).deriv
  have hderiv_cont : Continuous (deriv f) := by
    rw [hderiv_eq]
    have hmul : Continuous fun τ : ℝ ↦ B * NormedSpace.exp (τ • B) :=
      continuous_const.mul hexp_cont
    exact L.continuous.comp hmul
  have hf_cd : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (hf_deriv τ).differentiableAt, hderiv_cont⟩
  have hw_norm (s : ℝ) : ‖w s‖ = ‖v‖ := by
    dsimp [w]
    rw [hsmul s]
    exact norm_exp_I_smul_apply hH₂ (s * ξ) v
  have hderiv_val (s : ℝ) :
      deriv f s = (Complex.I * (ξ : ℂ)) • (ad H₁ H₂ (w s) + H₂ (f s)) := by
    rw [hderiv_eq]
    change H₁ (B (w s)) = (Complex.I * (ξ : ℂ)) • (ad H₁ H₂ (w s) + H₂ (H₁ (w s)))
    dsimp [B]
    rw [smul_apply, map_smul, ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      sub_add_cancel]
  have hderiv_norm (s : ℝ) :
      ‖deriv f s‖ ≤ 2 * C₁ * |ξ| * ‖v‖ + (C₁ + ‖H₂‖) * |ξ| * ‖f s‖ := by
    rw [hderiv_val s, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul]
    have hcomm : ‖ad H₁ H₂ (w s)‖ ≤ C₁ * (‖f s‖ + 2 * ‖v‖) := by
      calc ‖ad H₁ H₂ (w s)‖
          ≤ C₁ * (‖D₁ (w s)‖ + ‖w s‖) := h.comm_bound₁ (w s)
        _ ≤ C₁ * ((‖H₁ (w s)‖ + ‖w s‖) + ‖w s‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (vector_norm_diff_le h.hH₁_eq (w s)) le_rfl) h.hC₁_nonneg
        _ = C₁ * (‖f s‖ + 2 * ‖v‖) := by rw [hw_norm s]; ring
    have hsum : ‖ad H₁ H₂ (w s) + H₂ (f s)‖ ≤
        2 * C₁ * ‖v‖ + (C₁ + ‖H₂‖) * ‖f s‖ := by
      calc ‖ad H₁ H₂ (w s) + H₂ (f s)‖
          ≤ ‖ad H₁ H₂ (w s)‖ + ‖H₂ (f s)‖ := norm_add_le _ _
        _ ≤ C₁ * (‖f s‖ + 2 * ‖v‖) + ‖H₂‖ * ‖f s‖ :=
            add_le_add hcomm (H₂.le_opNorm (f s))
        _ = 2 * C₁ * ‖v‖ + (C₁ + ‖H₂‖) * ‖f s‖ := by ring
    calc |ξ| * ‖ad H₁ H₂ (w s) + H₂ (f s)‖
        ≤ |ξ| * (2 * C₁ * ‖v‖ + (C₁ + ‖H₂‖) * ‖f s‖) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg ξ)
      _ = 2 * C₁ * |ξ| * ‖v‖ + (C₁ + ‖H₂‖) * |ξ| * ‖f s‖ := by ring
  let M : ℝ → ℝ := fun τ ↦ ‖f τ‖
  let c : ℝ := ‖H₁ v‖ + 2 * C₁ * |ξ| * ‖v‖
  let K : ℝ := (C₁ + ‖H₂‖) * |ξ|
  have hC₁ : 0 ≤ C₁ := h.hC₁_nonneg
  have hK : 0 ≤ K := by positivity
  have hM_cont : ContinuousOn M (Set.Icc 0 1) := (hf_cd.continuous).norm.continuousOn
  have hf0 : f 0 = H₁ v := by
    simp [f, w]
  have hgronwall : ∀ t ∈ Set.Icc (0 : ℝ) 1, M t ≤ c + K * ∫ s in (0 : ℝ)..t, M s := by
    intro t ht
    have hftc : f t = f 0 + ∫ s in (0 : ℝ)..t, deriv f s :=
      taylor_order_one_Icc hf_cd ht.1
    have hint₁ : IntervalIntegrable (fun s ↦ ‖deriv f s‖) MeasureTheory.volume 0 t :=
      hderiv_cont.norm.intervalIntegrable 0 t
    have hint₂ : IntervalIntegrable (fun s ↦ 2 * C₁ * |ξ| * ‖v‖ + K * M s)
        MeasureTheory.volume 0 t :=
      (continuous_const.add (continuous_const.mul (hf_cd.continuous).norm)).intervalIntegrable 0 t
    have hint_mono :
        ∫ s in (0 : ℝ)..t, ‖deriv f s‖ ≤
          ∫ s in (0 : ℝ)..t, (2 * C₁ * |ξ| * ‖v‖ + K * M s) :=
      intervalIntegral.integral_mono_on ht.1 hint₁ hint₂ fun s _hs ↦ hderiv_norm s
    have hint_eval :
        (∫ s in (0 : ℝ)..t, (2 * C₁ * |ξ| * ‖v‖ + K * M s)) =
          2 * C₁ * |ξ| * ‖v‖ * t + K * ∫ s in (0 : ℝ)..t, M s := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hf_cd.continuous).norm.intervalIntegrable 0 t |>.const_mul K),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        sub_zero, smul_eq_mul]
      ring
    have ht_le : 2 * C₁ * |ξ| * ‖v‖ * t ≤ 2 * C₁ * |ξ| * ‖v‖ := by
      calc 2 * C₁ * |ξ| * ‖v‖ * t
          ≤ 2 * C₁ * |ξ| * ‖v‖ * 1 :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = 2 * C₁ * |ξ| * ‖v‖ := mul_one _
    calc M t
        = ‖f 0 + ∫ s in (0 : ℝ)..t, deriv f s‖ := by rw [← hftc]
      _ ≤ ‖f 0‖ + ‖∫ s in (0 : ℝ)..t, deriv f s‖ := norm_add_le _ _
      _ ≤ ‖H₁ v‖ + ∫ s in (0 : ℝ)..t, ‖deriv f s‖ := by
          rw [hf0]
          exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ ‖H₁ v‖ + (2 * C₁ * |ξ| * ‖v‖ * t + K * ∫ s in (0 : ℝ)..t, M s) := by
          linarith [hint_mono, hint_eval]
      _ ≤ c + K * ∫ s in (0 : ℝ)..t, M s := by
          dsimp [c]
          linarith
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral hM_cont hK hgronwall 1
    ⟨zero_le_one, le_rfl⟩
  have hf1 : M 1 = ‖H₁ (NormedSpace.exp ((Complex.I * (ξ : ℂ)) • H₂) v)‖ := by
    simp [M, f, w, B]
  have hexp_bound : Real.exp K ≤ 1 / (1 - K) :=
    Real.exp_bound_div_one_sub_of_interval hK (by linarith [hξ])
  have h1mK_pos : 0 < 1 - K := by linarith [hξ]
  have hexp_le_two : Real.exp K ≤ 2 := by
    have hdiv : 1 / (1 - K) ≤ 2 := by
      rw [div_le_iff₀ h1mK_pos]
      linarith [hξ]
    exact hexp_bound.trans hdiv
  have hcoeff_le_two : 2 * C₁ * |ξ| * Real.exp K ≤ 2 := by
    have hC₁K : 2 * C₁ * |ξ| ≤ 2 * K := by
      dsimp [K]
      have hH₂_nonneg : 0 ≤ ‖H₂‖ := norm_nonneg H₂
      nlinarith [abs_nonneg ξ]
    have hprod : 2 * C₁ * |ξ| * Real.exp K ≤ 2 * K * (1 / (1 - K)) :=
      mul_le_mul hC₁K hexp_bound (Real.exp_pos K).le (by positivity)
    have hrat : 2 * K * (1 / (1 - K)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ h1mK_pos]
      linarith [hξ]
    exact hprod.trans hrat
  rw [← hf1]
  calc M 1
      ≤ c * Real.exp (K * (1 - 0)) := hbound
    _ = ‖H₁ v‖ * Real.exp K + (2 * C₁ * |ξ| * Real.exp K) * ‖v‖ := by
        dsimp [c]
        rw [sub_zero, mul_one]
        ring
    _ ≤ ‖H₁ v‖ * 2 + 2 * ‖v‖ := by
        gcongr
    _ = 2 * (‖H₁ v‖ + ‖v‖) := by ring

/-- Single-exponential exchange bound in `rescaledNorm` on
`EuclideanSpace ℂ ι`. -/
theorem rescaledNorm_laplacian_exp_le {ι : Type*} [Fintype ι]
    {H₁ H₂ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {C₁ C₂ : ℝ}
    (h : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {ξ : ℝ} (hξ : (C₁ + ‖H₂‖) * |ξ| ≤ 1 / 2) (v : EuclideanSpace ℂ ι) :
    rescaledNorm (H₁ (NormedSpace.exp ((Complex.I * (ξ : ℂ)) • H₂) v)) ≤
      2 * (rescaledNorm (H₁ v) + rescaledNorm v) := by
  simp only [rescaledNorm_apply, ← mul_add, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (vector_norm_laplacian_exp_le h hH₂ hξ v) (by positivity)

end SingleExponentialExchange

/-! ### Part 3: Multi-Exponential Exchange Estimates ( Part 3) -/

section ProductExchange

/-- Product of `K` imaginary-time Hamiltonian exponentials
`∏_{k=0}^{K-1} exp((I * (h * ξ k)) • H_{l k})`, right-folded so that factor `0` sits on the
left and factor `K - 1` sits on the right. -/
noncomputable def expProdOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (h : ℝ) : E →L[ℂ] E :=
  (List.finRange K).foldr
    (fun k acc ↦
      NormedSpace.exp ((Complex.I * ((h * ξ k : ℝ) : ℂ)) • (if l k then H₁ else H₂)) * acc)
    1

/-- Definition unfolding of `expProdOp`. -/
theorem expProdOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ K l ξ h =
      (List.finRange K).foldr
        (fun k acc ↦
          NormedSpace.exp ((Complex.I * ((h * ξ k : ℝ) : ℂ)) •
            (if l k then H₁ else H₂)) * acc)
        1 := by rfl

/-- Empty product (`K = 0`) of `expProdOp` equals the identity `1`. -/
@[simp, grind =]
theorem expProdOp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (l : Fin 0 → Bool) (ξ : Fin 0 → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ 0 l ξ h = 1 := by rfl

/-- Step recurrence (`K + 1`) for `expProdOp`, peeling off the leftmost factor
at index `0`. -/
@[simp, grind =]
theorem expProdOp_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (K : ℕ) (l : Fin (K + 1) → Bool) (ξ : Fin (K + 1) → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ (K + 1) l ξ h =
      NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) • (if l 0 then H₁ else H₂)) *
        expProdOp H₁ H₂ K (fun k ↦ l k.succ) (fun k ↦ ξ k.succ) h := by
  simp only [expProdOp_def, List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- Single-factor (`K = 1`) specialization of `expProdOp`. -/
theorem expProdOp_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (l : Fin 1 → Bool) (ξ : Fin 1 → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ 1 l ξ h =
      NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) • (if l 0 then H₁ else H₂)) := by
  simp

/-- Two-factor (`K = 2`) specialization of `expProdOp`. -/
theorem expProdOp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (l : Fin 2 → Bool) (ξ : Fin 2 → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ 2 l ξ h =
      NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) • (if l 0 then H₁ else H₂)) *
        NormedSpace.exp ((Complex.I * ((h * ξ 1 : ℝ) : ℂ)) • (if l 1 then H₁ else H₂)) := by
  simp

/-- Three-factor (`K = 3`) specialization of `expProdOp`. -/
theorem expProdOp_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (l : Fin 3 → Bool) (ξ : Fin 3 → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ 3 l ξ h =
      NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) • (if l 0 then H₁ else H₂)) *
        NormedSpace.exp ((Complex.I * ((h * ξ 1 : ℝ) : ℂ)) • (if l 1 then H₁ else H₂)) *
        NormedSpace.exp ((Complex.I * ((h * ξ 2 : ℝ) : ℂ)) • (if l 2 then H₁ else H₂)) := by
  simp [mul_assoc]

private lemma exp_I_real_smul_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hA.star_eq, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, mul_comm (r : ℂ), neg_mul, neg_smul]

/-- Every operator product `expProdOp` built from self-adjoint operators
`H₁, H₂` is unitary on `E`. -/
theorem expProdOp_mem_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (h : ℝ) :
    expProdOp H₁ H₂ K l ξ h ∈ unitary (E →L[ℂ] E) := by
  induction K with
  | zero =>
      rw [expProdOp_zero]
      exact (unitary (E →L[ℂ] E)).one_mem
  | succ K ih =>
      rw [expProdOp_succ]
      have hself : IsSelfAdjoint (if l 0 then H₁ else H₂) := by
        cases l 0 <;> assumption
      exact (unitary (E →L[ℂ] E)).mul_mem
        (exp_I_real_smul_mem_unitary hself (h * ξ 0)) (ih _ _)

/-- Action of `expProdOp` built from self-adjoint `H₁, H₂` preserves vector
2-norms. -/
theorem norm_expProdOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (h : ℝ) (v : E) :
    ‖expProdOp H₁ H₂ K l ξ h v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (expProdOp_mem_unitary hH₁ hH₂ K l ξ h) v

/-- Action of `expProdOp` built from self-adjoint `H₁, H₂` on
`EuclideanSpace ℂ ι` preserves `rescaledNorm`. -/
theorem rescaledNorm_expProdOp_apply {ι : Type*} [Fintype ι]
    {H₁ H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ) (h : ℝ)
    (v : EuclideanSpace ℂ ι) :
    rescaledNorm (expProdOp H₁ H₂ K l ξ h v) = rescaledNorm v := by
  simp only [rescaledNorm_apply, norm_expProdOp_apply hH₁ hH₂ K l ξ h v]

private lemma norm_laplacian_exp_bool_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (h : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    (b : Bool) {r : ℝ} (hr : b = false → (C₁ + ‖H₂‖) * |r| ≤ 1 / 2) (v : E) :
    ‖H₁ (NormedSpace.exp ((Complex.I * (r : ℂ)) • (if b then H₁ else H₂)) v)‖ ≤
      2 * (‖H₁ v‖ + ‖v‖) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact vector_norm_laplacian_exp_le h hH₂ (hr rfl) v
  · simp only [↓reduceIte]
    have hcomm : Commute H₁ (NormedSpace.exp ((Complex.I * (r : ℂ)) • H₁)) :=
      ((Commute.refl H₁).smul_right (Complex.I * (r : ℂ))).exp_right
    have happ : H₁ (NormedSpace.exp ((Complex.I * (r : ℂ)) • H₁) v) =
        NormedSpace.exp ((Complex.I * (r : ℂ)) • H₁) (H₁ v) := by
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp]
    rw [happ, norm_exp_I_smul_apply h.isSelfAdjoint_left r (H₁ v)]
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    have hHv : 0 ≤ ‖H₁ v‖ := norm_nonneg (H₁ v)
    linarith

private lemma norm_laplacian_expProdOp_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) (v : E) :
    ‖H₁ (expProdOp H₁ H₂ K l ξ h v)‖ ≤
      (2 : ℝ) ^ K * ‖H₁ v‖ + ((2 ^ (K + 1) - 2 : ℕ) : ℝ) * ‖v‖ := by
  induction K generalizing v with
  | zero =>
      simp
  | succ K ih =>
      rw [expProdOp_succ, mul_apply_eq_comp]
      set w' := expProdOp H₁ H₂ K (fun k ↦ l k.succ) (fun k ↦ ξ k.succ) h v
      have hr : l 0 = false → (C₁ + ‖H₂‖) * |h * ξ 0| ≤ 1 / 2 := fun _hl0 ↦ by
        rw [abs_mul, abs_of_nonneg hh]
        linarith [hξ 0]
      have h1 : ‖H₁ (NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) •
          (if l 0 then H₁ else H₂)) w')‖ ≤ 2 * (‖H₁ w'‖ + ‖w'‖) :=
        norm_laplacian_exp_bool_le hcomm hH₂ (l 0) hr w'
      have hw' : ‖w'‖ = ‖v‖ :=
        norm_expProdOp_apply hcomm.isSelfAdjoint_left hH₂ K _ _ h v
      have ih' := ih (fun k ↦ l k.succ) (fun k ↦ ξ k.succ) (fun k ↦ hξ k.succ) v
      have hcast : ((2 ^ (K + 2) - 2 : ℕ) : ℝ) =
          2 * ((2 ^ (K + 1) - 2 : ℕ) : ℝ) + 2 := by
        have hk : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        have hsub : 2 ^ (K + 2) - 2 = 2 * (2 ^ (K + 1) - 2) + 2 := by
          rw [pow_succ']
          omega
        rw [hsub]
        push_cast
        ring
      rw [hw'] at h1
      calc ‖H₁ (NormedSpace.exp ((Complex.I * ((h * ξ 0 : ℝ) : ℂ)) •
              (if l 0 then H₁ else H₂)) w')‖
          ≤ 2 * (‖H₁ w'‖ + ‖v‖) := h1
        _ ≤ 2 * ((2 : ℝ) ^ K * ‖H₁ v‖ + ((2 ^ (K + 1) - 2 : ℕ) : ℝ) * ‖v‖ + ‖v‖) := by
            gcongr
        _ = (2 : ℝ) ^ (K + 1) * ‖H₁ v‖ + ((2 ^ (K + 2) - 2 : ℕ) : ℝ) * ‖v‖ := by
            rw [hcast, pow_succ']
            ring

/-- Explicit-constant bound on `‖H₁ (expProdOp H₁ H₂ K l ξ h v)‖` (,
inequality 1): `‖H₁ w‖ ≤ 2 ^ (K + 1) * (‖H₁ v‖ + ‖v‖)`. -/
theorem norm_laplacian_expProdOp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) (v : E) :
    ‖H₁ (expProdOp H₁ H₂ K l ξ h v)‖ ≤ (2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖) := by
  have hsharp := norm_laplacian_expProdOp_sharp hcomm hH₂ hh K l ξ hξ v
  have h1 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := by
    have : (2 : ℕ) ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
    exact_mod_cast this
  have h2 : ((2 ^ (K + 1) - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
    have : 2 ^ (K + 1) - 2 ≤ 2 ^ (K + 1) := Nat.sub_le _ _
    exact_mod_cast this
  have hHv : 0 ≤ ‖H₁ v‖ := norm_nonneg (H₁ v)
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  calc ‖H₁ (expProdOp H₁ H₂ K l ξ h v)‖
      ≤ (2 : ℝ) ^ K * ‖H₁ v‖ + ((2 ^ (K + 1) - 2 : ℕ) : ℝ) * ‖v‖ := hsharp
    _ ≤ (2 : ℝ) ^ (K + 1) * ‖H₁ v‖ + (2 : ℝ) ^ (K + 1) * ‖v‖ := by gcongr
    _ = (2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖) := by ring

/-- Explicit-constant bound on `‖H₂ (expProdOp H₁ H₂ K l ξ h v)‖` (,
inequality 2): `‖H₂ w‖ ≤ ‖H₂‖ * ‖v‖`. -/
theorem norm_potential_expProdOp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E}
    (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) (K : ℕ) (l : Fin K → Bool)
    (ξ : Fin K → ℝ) (h : ℝ) (v : E) :
    ‖H₂ (expProdOp H₁ H₂ K l ξ h v)‖ ≤ ‖H₂‖ * ‖v‖ := by
  calc ‖H₂ (expProdOp H₁ H₂ K l ξ h v)‖
      ≤ ‖H₂‖ * ‖expProdOp H₁ H₂ K l ξ h v‖ := H₂.le_opNorm _
    _ = ‖H₂‖ * ‖v‖ := by rw [norm_expProdOp_apply hH₁ hH₂ K l ξ h v]

/-- Explicit-constant bound on `‖[H₁, H₂] (expProdOp H₁ H₂ K l ξ h v)‖` (,
inequality 3): `‖ad H₁ H₂ w‖ ≤ C₁ * (√(2 ^ (K + 1)) + 1) * (√(‖v‖ * ‖H₁ v‖) + ‖v‖)`. -/
theorem norm_comm_expProdOp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) (v : E) :
    ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ h v)‖ ≤
      C₁ * (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := by
  set w := expProdOp H₁ H₂ K l ξ h v
  have hw : ‖w‖ = ‖v‖ := norm_expProdOp_apply hcomm.isSelfAdjoint_left hH₂ K l ξ h v
  have hH₁w : ‖H₁ w‖ ≤ (2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖) :=
    norm_laplacian_expProdOp_le hcomm hH₂ hh K l ξ hξ v
  have hD₁sq : ‖D₁ w‖ ^ 2 ≤
      (2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) + (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2 := by
    calc ‖D₁ w‖ ^ 2
        ≤ ‖w‖ * ‖H₁ w‖ := vector_norm_diff_sq_le hcomm.hH₁_eq w
      _ ≤ ‖v‖ * ((2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖)) := by
          rw [hw]
          exact mul_le_mul_of_nonneg_left hH₁w (norm_nonneg v)
      _ = (2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) + (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2 := by ring
  have hsqrt_add :
      Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) + (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) ≤
        Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖)) +
          Real.sqrt ((2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) := by
    have hsq :
        Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) + (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) ^ 2 ≤
          (Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖)) +
            Real.sqrt ((2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have ha : Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖)) ^ 2 =
          (2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) := Real.sq_sqrt (by positivity)
      have hb : Real.sqrt ((2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) ^ 2 =
          (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hab : 0 ≤ Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖)) *
          Real.sqrt ((2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hD₁ : ‖D₁ w‖ ≤
      Real.sqrt ((2 : ℝ) ^ (K + 1)) * Real.sqrt (‖v‖ * ‖H₁ v‖) +
        Real.sqrt ((2 : ℝ) ^ (K + 1)) * ‖v‖ := by
    calc ‖D₁ w‖
        = Real.sqrt (‖D₁ w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (D₁ w))).symm
      _ ≤ Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖) +
            (2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hD₁sq
      _ ≤ Real.sqrt ((2 : ℝ) ^ (K + 1) * (‖v‖ * ‖H₁ v‖)) +
            Real.sqrt ((2 : ℝ) ^ (K + 1) * ‖v‖ ^ 2) := hsqrt_add
      _ = Real.sqrt ((2 : ℝ) ^ (K + 1)) * Real.sqrt (‖v‖ * ‖H₁ v‖) +
            Real.sqrt ((2 : ℝ) ^ (K + 1)) * ‖v‖ := by
          rw [Real.sqrt_mul (by positivity) (‖v‖ * ‖H₁ v‖),
            Real.sqrt_mul (by positivity) (‖v‖ ^ 2), Real.sqrt_sq (norm_nonneg v)]
  have hsum : ‖D₁ w‖ + ‖w‖ ≤
      (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := by
    rw [hw]
    have hr : 0 ≤ Real.sqrt (‖v‖ * ‖H₁ v‖) := Real.sqrt_nonneg _
    nlinarith
  calc ‖ad H₁ H₂ w‖
      ≤ C₁ * (‖D₁ w‖ + ‖w‖) := hcomm.comm_bound₁ w
    _ ≤ C₁ * ((Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) *
          (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsum hcomm.hC₁_nonneg
    _ = C₁ * (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) *
          (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) := by ring

/-- Explicit-constant bound on `‖[H₁, [H₁, H₂]] (expProdOp H₁ H₂ K l ξ h v)‖`
(, inequality 4):
`‖ad H₁ (ad H₁ H₂) w‖ ≤ C₂ * (2 ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖)`. -/
theorem norm_comm2_lap_expProdOp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) (v : E) :
    ‖ad H₁ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ h v)‖ ≤
      C₂ * ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by
  set w := expProdOp H₁ H₂ K l ξ h v
  have hw : ‖w‖ = ‖v‖ := norm_expProdOp_apply hcomm.isSelfAdjoint_left hH₂ K l ξ h v
  have hH₁w : ‖H₁ w‖ ≤ (2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖) :=
    norm_laplacian_expProdOp_le hcomm hH₂ hh K l ξ hξ v
  have hsum : ‖H₁ w‖ + ‖w‖ ≤ ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by
    rw [hw]
    have hHv : 0 ≤ ‖H₁ v‖ := norm_nonneg (H₁ v)
    linarith
  calc ‖ad H₁ (ad H₁ H₂) w‖
      ≤ C₂ * (‖H₁ w‖ + ‖w‖) := hcomm.comm_bound₂ w
    _ ≤ C₂ * (((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsum hcomm.hC₂_nonneg
    _ = C₂ * ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by ring

/-- Pointwise bound on `[H₂, [H₂, H₁]] w` under `HasCommutatorBound`:
`‖ad H₂ (ad H₂ H₁) w‖ ≤ (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖)`. -/
theorem norm_comm2_pot_le_of_commutatorBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (w : E) :
    ‖ad H₂ (ad H₂ H₁) w‖ ≤ (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by
  have hC₁ : 0 ≤ C₁ := hcomm.hC₁_nonneg
  have hH₂ : 0 ≤ ‖H₂‖ := norm_nonneg H₂
  have hHw : 0 ≤ ‖H₁ w‖ := norm_nonneg (H₁ w)
  have hw : 0 ≤ ‖w‖ := norm_nonneg w
  have hswap : ad H₂ (ad H₂ H₁) w = -ad H₂ (ad H₁ H₂) w := by
    have h1 : ad H₂ H₁ = -ad H₁ H₂ := by
      simp only [ad_apply]
      abel
    rw [h1, ad_neg_right, neg_apply]
  have had1 : ∀ u : E, ‖ad H₁ H₂ u‖ ≤ 2 * C₁ * (‖H₁ u‖ + ‖u‖) := fun u ↦ by
    calc ‖ad H₁ H₂ u‖
        ≤ C₁ * (‖D₁ u‖ + ‖u‖) := hcomm.comm_bound₁ u
      _ ≤ C₁ * ((‖H₁ u‖ + ‖u‖) + ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (vector_norm_diff_le hcomm.hH₁_eq u) le_rfl) hC₁
      _ ≤ C₁ * (2 * (‖H₁ u‖ + ‖u‖)) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (H₁ u)]) hC₁
      _ = 2 * C₁ * (‖H₁ u‖ + ‖u‖) := by ring
  have hterm1 : ‖H₂ (ad H₁ H₂ w)‖ ≤ 2 * C₁ * ‖H₂‖ * (‖H₁ w‖ + ‖w‖) := by
    calc ‖H₂ (ad H₁ H₂ w)‖
        ≤ ‖H₂‖ * ‖ad H₁ H₂ w‖ := H₂.le_opNorm _
      _ ≤ ‖H₂‖ * (2 * C₁ * (‖H₁ w‖ + ‖w‖)) :=
          mul_le_mul_of_nonneg_left (had1 w) hH₂
      _ = 2 * C₁ * ‖H₂‖ * (‖H₁ w‖ + ‖w‖) := by ring
  have hH₁H₂w : ‖H₁ (H₂ w)‖ ≤ (2 * C₁ + ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by
    have heq : H₁ (H₂ w) = ad H₁ H₂ w + H₂ (H₁ w) := by
      simp only [ad_apply, sub_apply, mul_apply_eq_comp, sub_add_cancel]
    calc ‖H₁ (H₂ w)‖
        = ‖ad H₁ H₂ w + H₂ (H₁ w)‖ := by rw [heq]
      _ ≤ ‖ad H₁ H₂ w‖ + ‖H₂ (H₁ w)‖ := norm_add_le _ _
      _ ≤ 2 * C₁ * (‖H₁ w‖ + ‖w‖) + ‖H₂‖ * ‖H₁ w‖ :=
          add_le_add (had1 w) (H₂.le_opNorm (H₁ w))
      _ ≤ 2 * C₁ * (‖H₁ w‖ + ‖w‖) + ‖H₂‖ * (‖H₁ w‖ + ‖w‖) := by
          gcongr
          linarith
      _ = (2 * C₁ + ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by ring
  have hterm2 : ‖ad H₁ H₂ (H₂ w)‖ ≤ (4 * C₁ ^ 2 + 4 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by
    calc ‖ad H₁ H₂ (H₂ w)‖
        ≤ 2 * C₁ * (‖H₁ (H₂ w)‖ + ‖H₂ w‖) := had1 (H₂ w)
      _ ≤ 2 * C₁ * ((2 * C₁ + ‖H₂‖) * (‖H₁ w‖ + ‖w‖) + ‖H₂‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hH₁H₂w (H₂.le_opNorm w)) (by positivity)
      _ ≤ 2 * C₁ * ((2 * C₁ + ‖H₂‖) * (‖H₁ w‖ + ‖w‖) + ‖H₂‖ * (‖H₁ w‖ + ‖w‖)) := by
          gcongr
          linarith
      _ = (4 * C₁ ^ 2 + 4 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by ring
  rw [hswap, norm_neg, ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  calc ‖H₂ (ad H₁ H₂ w) - ad H₁ H₂ (H₂ w)‖
      ≤ ‖H₂ (ad H₁ H₂ w)‖ + ‖ad H₁ H₂ (H₂ w)‖ := norm_sub_le _ _
    _ ≤ 2 * C₁ * ‖H₂‖ * (‖H₁ w‖ + ‖w‖) +
          (4 * C₁ ^ 2 + 4 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) :=
        add_le_add hterm1 hterm2
    _ = (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) := by ring

/-- Explicit-constant bound on `‖[H₂, [H₂, H₁]] (expProdOp H₁ H₂ K l ξ h v)‖`
(, inequality 5):
`‖ad H₂ (ad H₂ H₁) w‖ ≤ (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (2 ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖)`. -/
theorem norm_comm2_pot_expProdOp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ D₁ : E →L[ℂ] E} {C₁ C₂ : ℝ}
    (hcomm : HasCommutatorBound H₁ H₂ D₁ C₁ C₂) (hH₂ : IsSelfAdjoint H₂)
    {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (l : Fin K → Bool) (ξ : Fin K → ℝ)
    (hξ : ∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) (v : E) :
    ‖ad H₂ (ad H₂ H₁) (expProdOp H₁ H₂ K l ξ h v)‖ ≤
      (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by
  set w := expProdOp H₁ H₂ K l ξ h v
  have hw : ‖w‖ = ‖v‖ := norm_expProdOp_apply hcomm.isSelfAdjoint_left hH₂ K l ξ h v
  have hH₁w : ‖H₁ w‖ ≤ (2 : ℝ) ^ (K + 1) * (‖H₁ v‖ + ‖v‖) :=
    norm_laplacian_expProdOp_le hcomm hH₂ hh K l ξ hξ v
  have hsum : ‖H₁ w‖ + ‖w‖ ≤ ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by
    rw [hw]
    have hHv : 0 ≤ ‖H₁ v‖ := norm_nonneg (H₁ v)
    linarith
  have hC : 0 ≤ 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖ := by
    have hC₁ := hcomm.hC₁_nonneg
    positivity
  calc ‖ad H₂ (ad H₂ H₁) w‖
      ≤ (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (‖H₁ w‖ + ‖w‖) :=
        norm_comm2_pot_le_of_commutatorBound hcomm w
    _ ≤ (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * (((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsum hC
    _ = (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * ((2 : ℝ) ^ (K + 1) + 1) * (‖H₁ v‖ + ‖v‖) := by
        ring

/-- **Uniform exchange estimates across `K` exponentials ( Part 3,
)**: for self-adjoint `H₂`, constants `C₁, C₂ : ℝ`, and length `K : ℕ`, there
exists `C > 0` independent of `H₁`, `D₁`, `h`, `l`, `ξ`, and `v` such that all five vector-norm
exchange bounds hold simultaneously whenever `HasCommutatorBound H₁ H₂ D₁ C₁ C₂`, `0 ≤ h`, and
`(C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2` for all `k`. -/
theorem vector_norm_exchange_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H₂ : E →L[ℂ] E} (hH₂ : IsSelfAdjoint H₂) (C₁ C₂ : ℝ) (K : ℕ) :
    ∃ C > 0,
      ∀ {H₁ D₁ : E →L[ℂ] E}, HasCommutatorBound H₁ H₂ D₁ C₁ C₂ →
        ∀ {h : ℝ}, 0 ≤ h → ∀ (l : Fin K → Bool) (ξ : Fin K → ℝ),
          (∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) →
          ∀ v : E,
            ‖H₁ (expProdOp H₁ H₂ K l ξ h v)‖ ≤ C * (‖H₁ v‖ + ‖v‖) ∧
            ‖H₂ (expProdOp H₁ H₂ K l ξ h v)‖ ≤ C * ‖v‖ ∧
            ‖ad H₁ H₂ (expProdOp H₁ H₂ K l ξ h v)‖ ≤
              C * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖) ∧
            ‖ad H₁ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ h v)‖ ≤ C * (‖H₁ v‖ + ‖v‖) ∧
            ‖ad H₂ (ad H₂ H₁) (expProdOp H₁ H₂ K l ξ h v)‖ ≤ C * (‖H₁ v‖ + ‖v‖) := by
  let C₁' := max C₁ 0
  let C₂' := max C₂ 0
  let M : ℝ := (2 : ℝ) ^ (K + 1) + 1
  let C : ℝ := (1 + ‖H₂‖ + C₁' + C₂' + 4 * C₁' ^ 2 + 6 * C₁' * ‖H₂‖) * M
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C₁' := le_max_right C₁ 0
    have h2 : 0 ≤ C₂' := le_max_right C₂ 0
    positivity
  refine ⟨C, hC_pos, fun {H₁ D₁} hcomm {h} hh l ξ hξ v ↦ ?_⟩
  have hC₁ : 0 ≤ C₁ := hcomm.hC₁_nonneg
  have hC₂ : 0 ≤ C₂ := hcomm.hC₂_nonneg
  have hC₁_eq : C₁' = C₁ := max_eq_left hC₁
  have hC₂_eq : C₂' = C₂ := max_eq_left hC₂
  have hM_ge_one : 1 ≤ M := by
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by positivity
    dsimp [M]
    linarith
  have hM_nonneg : 0 ≤ M := by linarith
  have hH₂_nonneg : 0 ≤ ‖H₂‖ := norm_nonneg H₂
  have hsum_nonneg : 0 ≤ ‖H₁ v‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hv_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
  have hsqrt_sum_nonneg : 0 ≤ Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖ :=
    add_nonneg (Real.sqrt_nonneg _) hv_nonneg
  have hpre_ge_one : 1 ≤ 1 + ‖H₂‖ + C₁ + C₂ + 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖ := by
    have h6 : 0 ≤ 6 * C₁ * ‖H₂‖ := by positivity
    nlinarith [sq_nonneg C₁]
  have hC_eq : C = (1 + ‖H₂‖ + C₁ + C₂ + 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * M := by
    dsimp [C]
    rw [hC₁_eq, hC₂_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := norm_laplacian_expProdOp_le hcomm hH₂ hh K l ξ hξ v
    have hc1 : (2 : ℝ) ^ (K + 1) ≤ C := by
      rw [hC_eq]
      calc (2 : ℝ) ^ (K + 1)
          ≤ 1 * M := by dsimp [M]; linarith
        _ ≤ (1 + ‖H₂‖ + C₁ + C₂ + 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * M :=
            mul_le_mul_of_nonneg_right hpre_ge_one hM_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right hc1 hsum_nonneg)
  · have h2 := norm_potential_expProdOp_le hcomm.isSelfAdjoint_left hH₂ K l ξ h v
    have hc2 : ‖H₂‖ ≤ C := by
      rw [hC_eq]
      calc ‖H₂‖
          = ‖H₂‖ * 1 := (mul_one _).symm
        _ ≤ ‖H₂‖ * M := mul_le_mul_of_nonneg_left hM_ge_one hH₂_nonneg
        _ ≤ (1 + ‖H₂‖ + C₁ + C₂ + 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
            have h6 : 0 ≤ 6 * C₁ * ‖H₂‖ := by positivity
            nlinarith [sq_nonneg C₁]
    exact h2.trans (mul_le_mul_of_nonneg_right hc2 hv_nonneg)
  · have h3 := norm_comm_expProdOp_le hcomm hH₂ hh K l ξ hξ v
    have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
      have : (1 : ℕ) ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
      exact_mod_cast this
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ (K + 1)) ≤ (2 : ℝ) ^ (K + 1) := by
      have hsq : Real.sqrt ((2 : ℝ) ^ (K + 1)) ^ 2 ≤ ((2 : ℝ) ^ (K + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1 ≤ M := by
      dsimp [M]
      linarith
    have hc3 : C₁ * (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1) ≤ C := by
      rw [hC_eq]
      calc C₁ * (Real.sqrt ((2 : ℝ) ^ (K + 1)) + 1)
          ≤ C₁ * M := mul_le_mul_of_nonneg_left hsqrt_le hC₁
        _ ≤ (1 + ‖H₂‖ + C₁ + C₂ + 4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
            have h6 : 0 ≤ 6 * C₁ * ‖H₂‖ := by positivity
            nlinarith [sq_nonneg C₁]
    exact h3.trans (mul_le_mul_of_nonneg_right hc3 hsqrt_sum_nonneg)
  · have h4 := norm_comm2_lap_expProdOp_le hcomm hH₂ hh K l ξ hξ v
    have hc4 : C₂ * M ≤ C := by
      rw [hC_eq]
      refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
      have h6 : 0 ≤ 6 * C₁ * ‖H₂‖ := by positivity
      nlinarith [sq_nonneg C₁]
    exact h4.trans (mul_le_mul_of_nonneg_right hc4 hsum_nonneg)
  · have h5 := norm_comm2_pot_expProdOp_le hcomm hH₂ hh K l ξ hξ v
    have hc5 : (4 * C₁ ^ 2 + 6 * C₁ * ‖H₂‖) * M ≤ C := by
      rw [hC_eq]
      refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
      linarith
    exact h5.trans (mul_le_mul_of_nonneg_right hc5 hsum_nonneg)

private lemma rescaledNorm_exchange_of_norm {ι : Type*} [Fintype ι]
    {H₁ H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {C : ℝ}
    (v w : EuclideanSpace ℂ ι)
    (h1 : ‖H₁ w‖ ≤ C * (‖H₁ v‖ + ‖v‖))
    (h2 : ‖H₂ w‖ ≤ C * ‖v‖)
    (h3 : ‖ad H₁ H₂ w‖ ≤ C * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖))
    (h4 : ‖ad H₁ (ad H₁ H₂) w‖ ≤ C * (‖H₁ v‖ + ‖v‖))
    (h5 : ‖ad H₂ (ad H₂ H₁) w‖ ≤ C * (‖H₁ v‖ + ‖v‖)) :
    rescaledNorm (H₁ w) ≤ C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
    rescaledNorm (H₂ w) ≤ C * rescaledNorm v ∧
    rescaledNorm (ad H₁ H₂ w) ≤
      C * (Real.sqrt (rescaledNorm v * rescaledNorm (H₁ v)) + rescaledNorm v) ∧
    rescaledNorm (ad H₁ (ad H₁ H₂) w) ≤ C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
    rescaledNorm (ad H₂ (ad H₂ H₁) w) ≤ C * (rescaledNorm (H₁ v) + rescaledNorm v) := by
  set s : ℝ := (Real.sqrt (Fintype.card ι))⁻¹
  have hs : 0 ≤ s := by positivity
  have hsqrt_scale :
      s * Real.sqrt (‖v‖ * ‖H₁ v‖) = Real.sqrt (rescaledNorm v * rescaledNorm (H₁ v)) := by
    rw [rescaledNorm_apply, rescaledNorm_apply]
    calc s * Real.sqrt (‖v‖ * ‖H₁ v‖)
        = Real.sqrt (s ^ 2) * Real.sqrt (‖v‖ * ‖H₁ v‖) := by rw [Real.sqrt_sq hs]
      _ = Real.sqrt (s ^ 2 * (‖v‖ * ‖H₁ v‖)) := (Real.sqrt_mul (sq_nonneg s) _).symm
      _ = Real.sqrt ((s * ‖v‖) * (s * ‖H₁ v‖)) := by ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rescaledNorm_apply, ← mul_add, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h1 hs
  · simp only [rescaledNorm_apply, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h2 hs
  · rw [rescaledNorm_apply]
    calc s * ‖ad H₁ H₂ w‖
        ≤ s * (C * (Real.sqrt (‖v‖ * ‖H₁ v‖) + ‖v‖)) :=
          mul_le_mul_of_nonneg_left h3 hs
      _ = C * (s * Real.sqrt (‖v‖ * ‖H₁ v‖) + s * ‖v‖) := by ring
      _ = C * (Real.sqrt (rescaledNorm v * rescaledNorm (H₁ v)) + rescaledNorm v) := by
          rw [hsqrt_scale, rescaledNorm_apply]
  · simp only [rescaledNorm_apply, ← mul_add, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h4 hs
  · simp only [rescaledNorm_apply, ← mul_add, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h5 hs

/-- **Uniform exchange estimates in `rescaledNorm` on `EuclideanSpace ℂ ι`**:
for self-adjoint `H₂`, constants `C₁, C₂ : ℝ`, and length `K : ℕ`, there exists `C > 0`
independent of `H₁`, `D₁`, `h`, `l`, `ξ`, and `v` such that all five rescaled 2-norm exchange
bounds hold simultaneously. -/
theorem rescaledNorm_exchange_prod {ι : Type*} [Fintype ι]
    {H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH₂ : IsSelfAdjoint H₂) (C₁ C₂ : ℝ) (K : ℕ) :
    ∃ C > 0,
      ∀ {H₁ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι},
        HasCommutatorBound H₁ H₂ D₁ C₁ C₂ →
        ∀ {h : ℝ}, 0 ≤ h → ∀ (l : Fin K → Bool) (ξ : Fin K → ℝ),
          (∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) →
          ∀ v : EuclideanSpace ℂ ι,
            rescaledNorm (H₁ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
            rescaledNorm (H₂ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * rescaledNorm v ∧
            rescaledNorm (ad H₁ H₂ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (Real.sqrt (rescaledNorm v * rescaledNorm (H₁ v)) + rescaledNorm v) ∧
            rescaledNorm (ad H₁ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
            rescaledNorm (ad H₂ (ad H₂ H₁) (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) := by
  obtain ⟨C, hC_pos, hC⟩ := vector_norm_exchange_prod hH₂ C₁ C₂ K
  refine ⟨C, hC_pos, fun {H₁ D₁} hcomm {h} hh l ξ hξ v ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC hcomm (h := h) hh l ξ hξ v
  exact rescaledNorm_exchange_of_norm v (expProdOp H₁ H₂ K l ξ h v) h1 h2 h3 h4 h5

/-- **Uniform exchange estimates in `rescaledNorm` from rescaled commutator
bounds**: variant of `rescaledNorm_exchange_prod` taking the commutator hypotheses
directly in `rescaledNorm`. -/
theorem rescaledNorm_exchange_prod_of_rescaledNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH₂ : IsSelfAdjoint H₂) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (K : ℕ) :
    ∃ C > 0,
      ∀ {H₁ D₁ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι},
        H₁ = ContinuousLinearMap.adjoint D₁ * D₁ →
        (∀ v, rescaledNorm (ad H₁ H₂ v) ≤ C₁ * (rescaledNorm (D₁ v) + rescaledNorm v)) →
        (∀ v, rescaledNorm (ad H₁ (ad H₁ H₂) v) ≤
          C₂ * (rescaledNorm (H₁ v) + rescaledNorm v)) →
        ∀ {h : ℝ}, 0 ≤ h → ∀ (l : Fin K → Bool) (ξ : Fin K → ℝ),
          (∀ k, (C₁ + ‖H₂‖) * |ξ k| * h ≤ 1 / 2) →
          ∀ v : EuclideanSpace ℂ ι,
            rescaledNorm (H₁ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
            rescaledNorm (H₂ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * rescaledNorm v ∧
            rescaledNorm (ad H₁ H₂ (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (Real.sqrt (rescaledNorm v * rescaledNorm (H₁ v)) + rescaledNorm v) ∧
            rescaledNorm (ad H₁ (ad H₁ H₂) (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) ∧
            rescaledNorm (ad H₂ (ad H₂ H₁) (expProdOp H₁ H₂ K l ξ h v)) ≤
              C * (rescaledNorm (H₁ v) + rescaledNorm v) := by
  obtain ⟨C, hC_pos, hC⟩ := rescaledNorm_exchange_prod hH₂ C₁ C₂ K
  exact ⟨C, hC_pos, fun {H₁ D₁} hH₁ hcomm₁ hcomm₂ {h} hh l ξ hξ v ↦
    hC (hasCommutatorBound_of_rescaledNorm hH₁ hC₁ hC₂ hcomm₁ hcomm₂) (h := h) hh l ξ hξ v⟩

end ProductExchange

private lemma nonvacuity_hasCommutatorBound_noncommuting :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (H₁ H₂ D₁ : E →L[ℂ] E),
      HasCommutatorBound H₁ H₂ D₁ 2 8 ∧ IsSelfAdjoint H₂ ∧ ad H₁ H₂ ≠ 0 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let D₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 1 - v 0 else v 0 - v 1
        map_add' := fun u v ↦ by
          ext i
          simp only [PiLp.add_apply]
          split_ifs <;> ring
        map_smul' := fun c v ↦ by
          ext i
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
  let H₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else v 1
        map_add' := fun u v ↦ by
          ext i
          simp only [PiLp.add_apply]
          split_ifs <;> ring
        map_smul' := fun c v ↦ by
          ext i
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
  let H₁ : E →L[ℂ] E := ContinuousLinearMap.adjoint D₁ * D₁
  have hD₁_adj : ContinuousLinearMap.adjoint D₁ = D₁ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← isSelfAdjoint_iff,
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, D₁]
    ring
  have hH₂_sa : IsSelfAdjoint H₂ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, H₂]
  have hH₁_apply : ∀ (v : E) (i : Fin 2),
      H₁ v i = if i = 0 then 2 * (v 0 - v 1) else 2 * (v 1 - v 0) := by
    intro v i
    have hmul : H₁ v = D₁ (D₁ v) := by
      simp only [H₁, mul_apply_eq_comp, hD₁_adj]
    rw [hmul]
    fin_cases i <;>
      simp [D₁] <;> ring
  have hH₂_apply : ∀ (v : E) (i : Fin 2), H₂ v i = if i = 0 then 0 else v 1 := by
    intro v i
    fin_cases i <;> simp [H₂]
  have had_apply : ∀ (A B : E →L[ℂ] E) (v : E) (i : Fin 2),
      ad A B v i = A (B v) i - B (A v) i := fun A B v i ↦ by
    rw [ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, WithLp.ofLp_sub]
    rfl
  have had1_apply : ∀ (v : E) (i : Fin 2),
      ad H₁ H₂ v i = if i = 0 then -2 * v 1 else 2 * v 0 := by
    intro v i
    rw [had_apply, hH₁_apply (H₂ v) i, hH₂_apply (H₁ v) i, hH₂_apply v 0, hH₂_apply v 1,
      hH₁_apply v 1]
    fin_cases i <;> simp
    ring
  have had2_apply : ∀ (v : E) (i : Fin 2),
      ad H₁ (ad H₁ H₂) v i = if i = 0 then -8 * v 0 else 8 * v 1 := by
    intro v i
    rw [had_apply, hH₁_apply (ad H₁ H₂ v) i, had1_apply v 0, had1_apply v 1, had1_apply (H₁ v) i,
      hH₁_apply v 0, hH₁_apply v 1]
    fin_cases i <;> simp <;> ring
  have hcomm1 : ∀ v : E, ‖ad H₁ H₂ v‖ ≤ 2 * (‖D₁ v‖ + ‖v‖) := by
    intro v
    have hsq : ‖ad H₁ H₂ v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        had1_apply v 0, had1_apply v 1]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, norm_mul, norm_neg, Complex.norm_ofNat]
      ring
    have hnorm : ‖ad H₁ H₂ v‖ ≤ 2 * ‖v‖ := by
      have hsq' : ‖ad H₁ H₂ v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by linarith
      exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
    linarith [norm_nonneg (D₁ v)]
  have hcomm2 : ∀ v : E, ‖ad H₁ (ad H₁ H₂) v‖ ≤ 8 * (‖H₁ v‖ + ‖v‖) := by
    intro v
    have hsq : ‖ad H₁ (ad H₁ H₂) v‖ ^ 2 = 64 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        had2_apply v 0, had2_apply v 1]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, norm_mul, norm_neg, Complex.norm_ofNat]
      ring
    have hnorm : ‖ad H₁ (ad H₁ H₂) v‖ ≤ 8 * ‖v‖ := by
      have hsq' : ‖ad H₁ (ad H₁ H₂) v‖ ^ 2 ≤ (8 * ‖v‖) ^ 2 := by linarith
      exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
    linarith [norm_nonneg (H₁ v)]
  have hne : ad H₁ H₂ ≠ 0 := by
    intro hzero
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    have h0 : ad H₁ H₂ e₀ 1 = 0 := by
      rw [hzero]
      rfl
    rw [had1_apply e₀ 1] at h0
    simp [e₀] at h0
  exact ⟨E, inferInstance, inferInstance, inferInstance, H₁, H₂, D₁,
    ⟨rfl, by norm_num, by norm_num, hcomm1, hcomm2⟩, hH₂_sa, hne⟩

end Papers.arxiv_2012_13105
