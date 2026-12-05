module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.LayerBase
public import Papers.arxiv_2011_12718.LayerError
public import Papers.arxiv_2011_12718.ModifiedInterpolant

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary- and Corner-Layer Energy Interpolation Errors (`arXiv:2011.12718v1`, §4)

Formalizes **Lemma 7** (`\label{eq:Interpolation-E-energy}`) and **Lemma 8**
(`\label{eq:Interpolation-E-2}`) of Section 4, establishing `ε₁`-energy-norm Lagrange
interpolation error bounds on the Bakhvalov-type mesh for all boundary layer components
(`E₁₀, E₁₁, E₂₀, E₂₁`) and sharp `O(N^{-(k+1)})` `ε₁`-energy-norm bounds for all corner layer
components (`E₃₁, E₃₂, E₃₃, E₃₄`), paired with the strip and corner-strip projection bounds
for `P` and `Θ` from `ModifiedInterpolant`.

## Main declarations
- Boundary-layer energy bounds & Lemma 7: `exists_e10_energy_interp_error`,
  `exists_e11_energy_interp_error`, `exists_e20_energy_interp_error`,
  `exists_e21_energy_interp_error`, `lemma7_boundary_layer_energy`.
- Corner-layer sharp `O(N^{-(k+1)})` energy bounds & Lemma 8: `exists_e31_energy_interp_error`,
  `exists_e32_energy_interp_error`, `exists_e33_energy_interp_error`,
  `exists_e34_energy_interp_error`, `lemma8_corner_layer_energy`.

## Source correspondence
- `V6-11-20.tex`: §4, Lemma 7 (`\label{eq:Interpolation-E-energy}`,
  lines 864–1143) and Lemma 8 (`\label{eq:Interpolation-E-2}`, lines 1166–1748).

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set
open scoped ContDiff

/-! ### 1. Private Scaling and Weighted Energy Helpers -/

section EnergyHelpers

private lemma eps_h1_interp_err_sq_le_of_cellWeight {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) {ε₁ Bx By : ℝ}
    (hε₁ : 0 < ε₁)
    (hdx : ∀ i < T.N, ∀ j < T.N,
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        Bx * cellWeight T i j)
    (hdy : ∀ i < T.N, ∀ j < T.N,
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        By * cellWeight T i j) :
    ε₁ * h1SeminormSq (fun q ↦ v q - T.lagrangeInterp k v q) ≤ 4 * (Bx + By) := by
  have hdx' : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        (ε₁⁻¹ * Bx) * cellWeight T i j := fun i hi j hj ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hdx i hi j hj) (inv_nonneg.mpr hε₁.le)
    rwa [inv_mul_cancel_left₀ hε₁.ne', ← mul_assoc] at h1
  have hdy' : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ v q - T.lagrangeInterp k v q)) ≤
        (ε₁⁻¹ * By) * cellWeight T i j := fun i hi j hj ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hdy i hi j hj) (inv_nonneg.mpr hε₁.le)
    rwa [inv_mul_cancel_left₀ hε₁.ne', ← mul_assoc] at h1
  rcases h1_interp_err_sq_le_of_cellWeight hT hk hv hdx' hdy' with ⟨hX, hY⟩
  rw [h1SeminormSq_def, h1SeminormSqOn_def, ← l2NormSq_def, ← l2NormSq_def, mul_add]
  have hX' := (mul_le_mul_of_nonneg_left hX hε₁.le).trans_eq <| by
    rw [mul_left_comm ε₁ 4, ← mul_assoc ε₁ ε₁⁻¹, mul_inv_cancel₀ hε₁.ne', one_mul]
  have hY' := (mul_le_mul_of_nonneg_left hY hε₁.le).trans_eq <| by
    rw [mul_left_comm ε₁ 4, ← mul_assoc ε₁ ε₁⁻¹, mul_inv_cancel₀ hε₁.ne', one_mul]
  linarith

private lemma l2NormSq_le_of_l2Norm_le {e : ℝ × ℝ → ℝ} {B : ℝ} (hle : l2Norm e ≤ B) :
    l2NormSq e ≤ B ^ 2 := by
  rw [l2NormSq_def, ← sq_l2NormOn, ← l2Norm_def]
  exact pow_le_pow_left₀ (l2NormOn_nonneg _ _) hle 2

private lemma energyNormSq_le_of_eps_h1_and_l2 {ε₁ A B : ℝ} {e : ℝ × ℝ → ℝ}
    (hh1 : ε₁ * h1SeminormSq e ≤ A) (hl2 : l2NormSq e ≤ B) :
    energyNormSq ε₁ e ≤ A + B := by
  rw [energyNormSq_def, energyNormSqOn_def, ← h1SeminormSq_def, ← l2NormSq_def]
  exact add_le_add hh1 hl2

private lemma rpow_neg_k_mul_inv_sq {N : ℕ} (k : ℕ) (hN : 0 < N) :
    ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ)⁻¹) ^ 2 = ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 := by
  have h1 : (N : ℝ)⁻¹ = (N : ℝ) ^ (-((1 : ℕ) : ℝ)) := by rw [Nat.cast_one, Real.rpow_neg_one]
  rw [h1, rpow_neg_add_nat_sq k 1 (k + 1) hN rfl]

private lemma rpow_neg_le_of_le' {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) :
    (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N) (neg_le_neg hab)

private lemma rpow_neg_tau_sq_le_inv_N {N k : ℕ} {tau : ℝ} (hN : 0 < N) (hk : 1 ≤ k)
    (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) :
    ((N : ℝ) ^ (-tau)) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have h1 : (N : ℝ) ^ (-tau) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact rpow_neg_le_of_le' hN (le_trans (by exact_mod_cast (by omega : 1 ≤ k + 1)) htau)
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  calc ((N : ℝ) ^ (-tau)) ^ 2
      = (N : ℝ) ^ (-tau) * (N : ℝ) ^ (-tau) := sq _
    _ ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul h1 (h1.trans hN1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (N : ℝ)⁻¹ := mul_one _

private lemma symm_eps_le_sum {N k : ℕ} {tau p delta muA muB ε₁ ε₂ : ℝ}
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁) (hε₂ : 0 ≤ ε₂) :
    ε₁ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ ∧ Real.sqrt ε₁ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := by
  have hε₁ := hsymm.eps1_pos
  have hs1 : Real.sqrt ε₁ ≤ 1 := hsymm.sqrt_eps1_le.trans (by norm_num)
  have he1 : ε₁ ≤ Real.sqrt ε₁ := by
    calc ε₁ = Real.sqrt ε₁ * Real.sqrt ε₁ := (Real.mul_self_sqrt hε₁.le).symm
      _ ≤ 1 * Real.sqrt ε₁ := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
      _ = Real.sqrt ε₁ := one_mul _
  have hs2 : Real.sqrt ε₁ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := by
    rw [Real.sqrt_eq_rpow]; exact le_add_of_nonneg_right hε₂
  exact ⟨he1.trans hs2, hs2⟩

private lemma eps_mul_inv_sqrt {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ε₁ * (Real.sqrt ε₁)⁻¹ = Real.sqrt ε₁ ∧ ε₁ * ((Real.sqrt ε₁)⁻¹) ^ 2 = 1 := by
  have hs : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  refine ⟨?_, ?_⟩
  · calc ε₁ * (Real.sqrt ε₁)⁻¹
        = Real.sqrt ε₁ * (Real.sqrt ε₁ * (Real.sqrt ε₁)⁻¹) := by
          rw [← mul_assoc, Real.mul_self_sqrt hε₁.le]
      _ = Real.sqrt ε₁ := by rw [mul_inv_cancel₀ hs.ne', mul_one]
  · rw [inv_pow, Real.sq_sqrt hε₁.le, mul_inv_cancel₀ hε₁.ne']

private lemma fine_x_h1_zero {N k i : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hi : i ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let Gx := (1 + 8 * tau / p) ^ tau
    T.hx i * (Real.exp (-p * muA * T.x i)) ^ 2 ≤ Gx ^ 2 * muA⁻¹ * (N : ℝ)⁻¹ ∧
      T.hx i * (muA * Real.exp (-p * muA * T.x i)) ^ 2 ≤ Gx ^ 2 * muA * (N : ℝ)⁻¹ := by
  simpa using fine_x_h1_fac h (Nat.zero_le k) hi

private lemma fine_y_h1_zero {N k j : ℕ} {tau p delta muA muB ε₁ : ℝ}
    (h : SymmMeshParams N k tau p delta muA muB ε₁) (hj : j ≤ N / 4 - 2) :
    let T := bakhvalovMesh N tau p delta muA muB ε₁
    let Gy := (1 + 8 * tau / delta) ^ tau
    T.hy j * (Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2 ≤
        Gy ^ 2 * Real.sqrt ε₁ * (N : ℝ)⁻¹ ∧
      T.hy j * ((Real.sqrt ε₁)⁻¹ * Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2 ≤
        Gy ^ 2 * (Real.sqrt ε₁)⁻¹ * (N : ℝ)⁻¹ := by
  simpa using fine_y_h1_fac h (Nat.zero_le k) hj

private lemma symm_corner_scaling {N k : ℕ} {tau p delta bStar lam beta muA muB ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta)
    (hsymm : SymmMeshParams N k tau p delta muA muB ε₁)
    (hscale : SymmScaling N bStar lam beta muA muB ε₁ ε₂) :
    let S_sc := (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
      (Real.sqrt beta + beta / lam)
    0 < S_sc ∧
      ε₁ * max muA muB ≤ S_sc * (N : ℝ)⁻¹ ∧
      ε₁ * muA ≤ S_sc ∧
      ε₁ * muA * Real.sqrt ε₁ ≤ S_sc * Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2 ∧
      ε₁ * muA⁻¹ * (Real.sqrt ε₁)⁻¹ ≤ Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2 ∧
      ε₁ * (Real.sqrt ε₁)⁻¹ ≤ Real.sqrt beta * (N : ℝ)⁻¹ := by
  intro S_sc
  have hε₁ := hsymm.eps1_pos; have hN := hsymm.N_pos
  have hS1 : 0 < max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta) :=
    add_pos (lt_of_lt_of_le hlam (le_max_right _ _))
      (lt_of_lt_of_le (Real.sqrt_pos.mpr hbeta) (le_max_right _ _))
  have hS2 : 0 < Real.sqrt beta + beta / lam := by positivity
  have hS_pos : 0 < S_sc := mul_pos hS1 hS2
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have h1 : ε₁ * max muA muB ≤ S_sc * (N : ℝ)⁻¹ :=
    hscale.eps1_mul_max_mu_le.trans ((mul_le_mul_of_nonneg_left hscale.sum_eps_le hS1.le).trans_eq
      (by dsimp [S_sc]; ring))
  have h2_inv : ε₁ * muA ≤ S_sc * (N : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hε₁.le).trans h1
  have h3 : ε₁ * muA ≤ S_sc := h2_inv.trans (mul_le_of_le_one_right hS_pos.le hN1)
  have h4 : ε₁ * muA * Real.sqrt ε₁ ≤ S_sc * Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2 :=
    (mul_le_mul h2_inv hscale.sqrt_eps1_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have h5 : ε₁ * muA⁻¹ * (Real.sqrt ε₁)⁻¹ ≤ Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2 := by
    calc ε₁ * muA⁻¹ * (Real.sqrt ε₁)⁻¹
        = (ε₁ * (Real.sqrt ε₁)⁻¹) * muA⁻¹ := by ring
      _ = Real.sqrt ε₁ * muA⁻¹ := by rw [(eps_mul_inv_sqrt hε₁).1]
      _ ≤ (Real.sqrt beta * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ :=
          mul_le_mul hscale.sqrt_eps1_le hsymm.inv_muA_le_inv_N
            (inv_nonneg.mpr hsymm.muA_pos.le) (by positivity)
      _ = Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2 := by ring
  have h6 : ε₁ * (Real.sqrt ε₁)⁻¹ ≤ Real.sqrt beta * (N : ℝ)⁻¹ := by
    rw [(eps_mul_inv_sqrt hε₁).1]
    exact hscale.sqrt_eps1_le
  exact ⟨hS_pos, h1, h3, h4, h5, h6⟩

private lemma le_sum4_1 {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ≤ a + b + c + d := by linarith
private lemma le_sum4_2 {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    b ≤ a + b + c + d := by linarith
private lemma le_sum4_3 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    c ≤ a + b + c + d := by linarith
private lemma le_sum4_4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    d ≤ a + b + c + d := by linarith

private lemma corner_deriv_mono_on_rect {T : TensorMesh} (hT : T.IsRegular)
    {i j k : ℕ} {p delta muA ε₁ C_u : ℝ} (hi : i < T.N) (hj : j < T.N)
    (hp0 : 0 < p) (hmA : 0 < muA) (hd : 0 < delta) (hε₁ : 0 < ε₁) (hCu : 0 ≤ C_u)
    {v : ℝ × ℝ → ℝ} (hbd : IsCorner31Bounded v k p muA ε₁ delta C_u)
    {q : ℝ × ℝ} (hq : q ∈ T.rect i j) {a b : ℕ} (hab : a + b ≤ k + 1) :
    |iteratedPartialDeriv a b v q| ≤
      C_u * muA ^ a * (Real.sqrt ε₁)⁻¹ ^ b *
        Real.exp (-p * muA * T.x i) * Real.exp (-delta * T.y j / Real.sqrt ε₁) := by
  have h0 := hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab
  have hxy := mul_le_mul (exp_x_mono_on_rect hp0 hmA hq) (exp_y_mono_on_rect ε₁ hd hq)
    (Real.exp_pos _).le (Real.exp_pos _).le
  have h1 : C_u * ε₁ ^ (-(b : ℝ) / 2) * muA ^ a * Real.exp (-p * muA * q.1) *
      Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤
      C_u * ε₁ ^ (-(b : ℝ) / 2) * muA ^ a *
        (Real.exp (-p * muA * T.x i) * Real.exp (-delta * T.y j / Real.sqrt ε₁)) := by
    rw [mul_assoc (C_u * _ * _)]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  exact (h0.trans h1).trans_eq (by rw [inv_sqrt_pow_eq_rpow hε₁ b]; ring)

private lemma corner_deriv_on_rect_zero {T : TensorMesh} (hT : T.IsRegular)
    {i j k : ℕ} {p delta muA ε₁ C_u : ℝ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hbd : IsCorner31Bounded v k p muA ε₁ delta C_u)
    {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    |v q| ≤ C_u * Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) := by
  simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0 (Nat.zero_le _)

private lemma corner_deriv_on_rect_dx {T : TensorMesh} (hT : T.IsRegular)
    {i j k : ℕ} {p delta muA ε₁ C_u : ℝ} (hi : i < T.N) (hj : j < T.N)
    {v : ℝ × ℝ → ℝ} (hbd : IsCorner31Bounded v k p muA ε₁ delta C_u)
    {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    |partialDerivX v q| ≤
      C_u * muA * Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) := by
  rw [← iteratedPartialDeriv_one_zero]
  simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 1 0 (by omega)

private lemma corner_deriv_on_rect_dy {T : TensorMesh} (hT : T.IsRegular)
    {i j k : ℕ} {p delta muA ε₁ C_u : ℝ} (hi : i < T.N) (hj : j < T.N) (hε₁ : 0 < ε₁)
    {v : ℝ × ℝ → ℝ} (hbd : IsCorner31Bounded v k p muA ε₁ delta C_u)
    {q : ℝ × ℝ} (hq : q ∈ T.rect i j) :
    |partialDerivY v q| ≤
      C_u * (Real.sqrt ε₁)⁻¹ * Real.exp (-p * muA * q.1) *
        Real.exp (-delta * q.2 / Real.sqrt ε₁) := by
  rw [← iteratedPartialDeriv_zero_one]
  have h1 := inv_sqrt_pow_eq_rpow hε₁ 1; rw [pow_one, Nat.cast_one] at h1
  simpa [h1] using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 1 (by omega)

end EnergyHelpers

/-! ### 2. Lemma 7 (`\label{eq:Interpolation-E-energy}`): Boundary-Layer Energy Bounds -/

section BoundaryLayerEnergy

private lemma symm_e10_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ ε₂ : ℝ} {v : ℝ × ℝ → ℝ}, 0 ≤ ε₂ →
      SymmMeshParams N k tau p delta muA muB ε₁ →
      SymmScaling N bStar lam beta muA muB ε₁ ε₂ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsExpLeftBounded v k p muA C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      energyNorm ε₁ (fun q ↦ v q - T.lagrangeInterp k v q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C₀, _, hl2⟩ := symm_e10_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haH1 := apelH1Const_pos k; have hcpos := ciarletInv1DConst_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let Gx := (1 + 8 * tau / p) ^ tau; have hGx : 0 < Gx := by dsimp [Gx]; positivity
  let K_cx := (p⁻¹ + 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (min (tau / (2 * p)) 1)⁻¹) *
    ((5 : ℝ) ^ tau) ^ 2
  have hK_cx : 0 < K_cx := by
    have hm_pos : 0 < min (tau / (2 * p)) 1 := lt_min (by positivity) zero_lt_one
    dsimp [K_cx]; positivity
  let S_scale := max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)
  have hS_scale : 0 < S_scale := add_pos (lt_of_lt_of_le hlam (le_max_right _ _))
    (lt_of_lt_of_le (Real.sqrt_pos.mpr hbeta) (le_max_right _ _))
  let Cx := (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) + K_cx) * C_u ^ 2
  let Cy := (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) +
    (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2) * C_u ^ 2
  let K₁ := 4 * (Cx * S_scale + Cy)
  have hCx : 0 ≤ Cx := by dsimp [Cx]; positivity
  have hCy : 0 ≤ Cy := by have := c1Deriv2DConst_pos k; dsimp [Cy]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨Real.sqrt K₁ + Real.sqrt (C₀ ^ 2) + 1, by positivity,
    fun {N muA muB ε₁ ε₂ v} hε₂ hsymm hscale hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  let e := fun q ↦ v q - T.lagrangeInterp k v q
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos
  have hε₁ := hsymm.eps1_pos; have hmA := hsymm.muA_pos
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (by norm_cast; omega)
  have hsum0 : 0 ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := add_nonneg (Real.rpow_nonneg hε₁.le _) hε₂
  have heps_sum := (symm_eps_le_sum hsymm hε₂).1
  have hR_sq : 0 ≤ ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := sq_nonneg _
  have hcell : ∀ i < T.N, ∀ j < T.N,
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
        Cx * S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j ∧
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
        Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
    fun i hi j hj ↦ by
      have hiN : i < N := by rwa [bakhvalovMesh_N] at hi
      have hjN : j < N := by rwa [bakhvalovMesh_N] at hj
      have hcw0 := cellWeight_nonneg hT hi hj
      by_cases hi_f : i ≤ N / 4 - 2
      · rcases symm_step_le hsymm hiN hjN with ⟨hH1, _, hhy⟩
        have hy_f : ∀ m : ℕ, ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * ((1 : ℝ) ^ m * 1) ^ 2 ≤
            H ^ (2 * k) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * T.hy j := fun _ r hr ↦ by
          simpa [one_pow] using mul_le_mul_of_nonneg_right
            (step_pow_le_rpow_neg_sq r k (hT.hy_pos hj).le hhy hH1 hr) (hT.hy_pos hj).le
        rcases cell_h1_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := muA) (Ay := 1)
          (Mx := Real.exp (-p * muA * T.x i)) (My := 1) (Kx0 := Gx ^ 2 * muA⁻¹)
          (Kx1 := Gx ^ 2 * muA) (Ky0 := H ^ (2 * k)) (Ky1 := H ^ (2 * k))
          (wx := (N : ℝ)⁻¹) (wy := T.hy j) (by positivity) (by positivity) (by positivity)
          (fun q hq a b hab ↦ by
            simpa using (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab).trans
              (mul_le_mul_of_nonneg_left (exp_x_mono_on_rect hp0 hmA hq) (by positivity)))
          (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).1)
          (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).2)
          (fun r hr ↦ hy_f r r hr) (fun r hr ↦ hy_f (r + 1) r hr) with ⟨hdx, hdy⟩
        have hmu_sc : ε₁ * muA ≤ S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂) :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hε₁.le).trans hscale.eps1_mul_max_mu_le
        have hmu_inv : ε₁ * muA⁻¹ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ :=
          (mul_le_of_le_one_right hε₁.le (hsymm.inv_muA_le_inv_N.trans hN1)).trans heps_sum
        have hAx_le : apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) * C_u ^ 2 ≤ Cx := by
          dsimp [Cx]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK_cx.le) (sq_nonneg C_u)
        have hAy_le : apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) * C_u ^ 2 ≤ Cy := by
          dsimp [Cy]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg C_u)
        refine ⟨?_, ?_⟩
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
              ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) * C_u ^ 2) * (ε₁ * muA) *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ)⁻¹ * T.hy j) :=
                (mul_le_mul_of_nonneg_left hdx hε₁.le).trans_eq (by ring)
            _ ≤ Cx * (S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂)) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                  cellWeight T i j := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul hAx_le hmu_sc (by positivity) hCx) hR_sq)
                  (inv_hy_le_cellWeight hT hi hj)
                  (mul_nonneg (inv_nonneg.mpr hNp.le) (hT.hy_pos hj).le)
                  (mul_nonneg (mul_nonneg hCx (mul_nonneg hS_scale.le hsum0)) hR_sq)
            _ = Cx * S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                  cellWeight T i j := by ring
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
              ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * H ^ (2 * k) * C_u ^ 2) * (ε₁ * muA⁻¹) *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ)⁻¹ * T.hy j) :=
                (mul_le_mul_of_nonneg_left hdy hε₁.le).trans_eq (by ring)
            _ ≤ Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul hAy_le hmu_inv (by positivity) hCy) hR_sq)
                  (inv_hy_le_cellWeight hT hi hj)
                  (mul_nonneg (inv_nonneg.mpr hNp.le) (hT.hy_pos hj).le)
                  (mul_nonneg (mul_nonneg hCy hsum0) hR_sq)
      · have hdx0 := coarse_x_dx_ciarlet hsymm hiN hjN hi_f hCu hv
          (fun q hq ↦ by
            simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0 (Nat.zero_le _))
          (fun q hq ↦ by
            rw [← iteratedPartialDeriv_one_zero]
            simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 1 0 (by omega))
        have hN_sq : (N : ℝ) = (N : ℝ) ^ 2 * (N : ℝ)⁻¹ := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hNp.ne', mul_one]
        have hdx0' : l2NormSqOn (T.rect i j) (partialDerivX e) ≤
            (K_cx * C_u ^ 2) * max muA muB * ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-tau)) ^ 2) *
              ((N : ℝ)⁻¹ * T.hy j) := by
          refine hdx0.trans_eq ?_
          dsimp only [T]
          calc _ = K_cx * max muA muB * ((N : ℝ) ^ 2 * (N : ℝ)⁻¹) * ((N : ℝ) ^ (-tau)) ^ 2 *
                ((bakhvalovMesh N tau p delta muA muB ε₁).hy j * C_u ^ 2) := by rw [← hN_sq]
            _ = _ := by ring
        have hdx1 : l2NormSqOn (T.rect i j) (partialDerivX e) ≤
            (K_cx * C_u ^ 2) * max muA muB * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (sq_N_mul_rpow_neg_tau_sq_le hN htau)
            (mul_nonneg (mul_nonneg hK_cx.le (sq_nonneg C_u))
              (hmA.le.trans (le_max_left _ _))))
            (inv_hy_le_cellWeight hT hi hj)
            (mul_nonneg (inv_nonneg.mpr hNp.le) (hT.hy_pos hj).le)
            (mul_nonneg (mul_nonneg (mul_nonneg hK_cx.le (sq_nonneg C_u))
              (hmA.le.trans (le_max_left _ _))) hR_sq)).trans' hdx0'
        have hCx_le : K_cx * C_u ^ 2 ≤ Cx := by
          dsimp [Cx]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (sq_nonneg C_u)
        have hdy0 : l2NormSqOn (T.rect i j) (partialDerivY e) ≤
            ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2) *
              ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j := by
          have hM : ∀ q ∈ T.rect i j,
              |partialDerivY v q| ≤ C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-(k : ℝ)) := fun q hq ↦ by
            rw [← iteratedPartialDeriv_zero_one]
            have h0 : |iteratedPartialDeriv 0 1 v q| ≤ C_u * Real.exp (-p * muA * q.1) := by
              simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 1 (by omega)
            have hex := ((coarse_exp_x_le hsymm hiN hi_f).2 q hq).trans
              (mul_le_mul_of_nonneg_left
                (rpow_neg_le_of_le' hN
                  ((by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ (k + 1 : ℕ)).trans htau))
                (by positivity))
            exact (h0.trans (mul_le_mul_of_nonneg_left hex hCu)).trans_eq (by ring)
          have h0c : 0 ≤ (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 *
              ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := by
            have := c1Deriv2DConst_pos k; positivity
          calc l2NormSqOn (T.rect i j) (partialDerivY e)
              ≤ (1 + c1Deriv2DConst k) ^ 2 * T.hx i * T.hy j *
                  (C_u * (5 : ℝ) ^ tau * (N : ℝ) ^ (-(k : ℝ))) ^ 2 :=
                cell_dy_err_le_of_c1 hT hk hi hj hv1 hM
            _ = ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2) * (T.hx i * T.hy j) := by ring
            _ ≤ ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2) * cellWeight T i j :=
                mul_le_mul_of_nonneg_left (hx_hy_le_cellWeight hT hi hj) h0c
            _ = ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2) *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j := by ring
        have hCy_le : (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 ≤ Cy := by
          dsimp [Cy]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (sq_nonneg C_u)
        refine ⟨?_, ?_⟩
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
              ≤ (K_cx * C_u ^ 2) * (ε₁ * max muA muB) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                  cellWeight T i j := (mul_le_mul_of_nonneg_left hdx1 hε₁.le).trans_eq (by ring)
            _ ≤ Cx * (S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂)) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                  cellWeight T i j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul hCx_le hscale.eps1_mul_max_mu_le
                    (mul_nonneg hε₁.le (hmA.le.trans (le_max_left _ _))) hCx) hR_sq) hcw0
            _ = Cx * S_scale * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                  cellWeight T i j := by ring
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
              ≤ ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2) * ε₁ *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                (mul_le_mul_of_nonneg_left hdy0 hε₁.le).trans_eq (by ring)
            _ ≤ Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul hCy_le heps_sum hε₁.le hCy) hR_sq) hcw0
  have hh1 : ε₁ * h1SeminormSq e ≤ K₁ * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 :=
    (eps_h1_interp_err_sq_le_of_cellWeight hT hk hv hε₁
      (fun i hi j hj ↦ (hcell i hi j hj).1) (fun i hi j hj ↦ (hcell i hi j hj).2)).trans_eq
      (by dsimp [K₁]; ring)
  have hl2_sq := (l2NormSq_le_of_l2Norm_le (hl2 hsymm hv hbd)).trans_eq (mul_pow _ _ 2)
  exact energyNorm_le_of_sq_bounds hε₁.le hε₂ hK₁ (sq_nonneg C₀)
    (energyNormSq_le_of_eps_h1_and_l2 hh1 hl2_sq)

private lemma symm_e20_energy_interp_error (k : ℕ) (tau p delta beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ ε₂ : ℝ} {v : ℝ × ℝ → ℝ}, 0 ≤ ε₂ →
      SymmMeshParams N k tau p delta muA muB ε₁ → ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsParabolicBottomBounded v k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      energyNorm ε₁ (fun q ↦ v q - T.lagrangeInterp k v q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C₀, _, hl2⟩ := symm_e20_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta
    hbeta hCu
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haH1 := apelH1Const_pos k; have hcpos := ciarletInv1DConst_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let Gy := (1 + 8 * tau / delta) ^ tau; have hGy : 0 < Gy := by dsimp [Gy]; positivity
  let Gy_tr := (Real.sqrt beta + 4) ^ tau; have hGy_tr : 0 < Gy_tr := by dsimp [Gy_tr]; positivity
  let K_cy := (delta⁻¹ + 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (delta / tau)) * Gy_tr ^ 2
  have hK_cy : 0 < K_cy := by dsimp [K_cy]; positivity
  let Cx := (apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 +
    (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2) * C_u ^ 2
  let Cy := (apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 + K_cy) * C_u ^ 2
  let K₁ := 4 * (Cx + Cy)
  have hCx : 0 ≤ Cx := by have := c1Deriv2DConst_pos k; dsimp [Cx]; positivity
  have hCy : 0 ≤ Cy := by dsimp [Cy]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨Real.sqrt K₁ + Real.sqrt (C₀ ^ 2) + 1, by positivity,
    fun {N muA muB ε₁ ε₂ v} hε₂ hsymm hε hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  let e := fun q ↦ v q - T.lagrangeInterp k v q
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos; have hε₁ := hsymm.eps1_pos
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (by norm_cast; omega)
  have hsum0 : 0 ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := add_nonneg (Real.rpow_nonneg hε₁.le _) hε₂
  rcases symm_eps_le_sum hsymm hε₂ with ⟨heps_sum, hsqrt_sum⟩
  have hR_sq : 0 ≤ ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := sq_nonneg _
  have hcell : ∀ i < T.N, ∀ j < T.N,
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
        Cx * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j ∧
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
        Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
    fun i hi j hj ↦ by
      have hiN : i < N := by rwa [bakhvalovMesh_N] at hi
      have hjN : j < N := by rwa [bakhvalovMesh_N] at hj
      have hcw0 := cellWeight_nonneg hT hi hj
      by_cases hj_f : j ≤ N / 4 - 2
      · rcases symm_step_le hsymm hiN hjN with ⟨hH1, hhx, _⟩
        have hx_f : ∀ m : ℕ, ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * ((1 : ℝ) ^ m * 1) ^ 2 ≤
            H ^ (2 * k) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * T.hx i := fun _ l hl ↦ by
          simpa [one_pow] using mul_le_mul_of_nonneg_right
            (step_pow_le_rpow_neg_sq l k (hT.hx_pos hi).le hhx hH1 hl) (hT.hx_pos hi).le
        rcases cell_h1_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := 1)
          (Ay := (Real.sqrt ε₁)⁻¹) (Mx := 1) (My := Real.exp (-delta * T.y j / Real.sqrt ε₁))
          (Kx0 := H ^ (2 * k)) (Kx1 := H ^ (2 * k)) (Ky0 := Gy ^ 2 * Real.sqrt ε₁)
          (Ky1 := Gy ^ 2 * (Real.sqrt ε₁)⁻¹) (wx := T.hx i) (wy := (N : ℝ)⁻¹)
          (by positivity) (by positivity) (hT.hx_pos hi).le
          (fun q hq a b hab ↦ by
            simpa [inv_sqrt_pow_eq_rpow hε₁ b] using
              (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab).trans
                (mul_le_mul_of_nonneg_left (exp_y_mono_on_rect ε₁ hdelta hq) (by positivity)))
          (fun l hl ↦ hx_f l l hl) (fun l hl ↦ hx_f (l + 1) l hl)
          (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).1)
          (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).2) with ⟨hdx, hdy⟩
        have heps_sqrt : ε₁ * Real.sqrt ε₁ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ :=
          (mul_le_of_le_one_right hε₁.le (hsymm.sqrt_eps1_le.trans (by norm_num))).trans heps_sum
        have heps_inv : ε₁ * (Real.sqrt ε₁)⁻¹ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := by
          rw [(eps_mul_inv_sqrt hε₁).1]; exact hsqrt_sum
        have hAx_le : apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 * C_u ^ 2 ≤ Cx := by
          have := c1Deriv2DConst_pos k
          dsimp [Cx]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg C_u)
        have hAy_le : apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 * C_u ^ 2 ≤ Cy := by
          dsimp [Cy]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK_cy.le) (sq_nonneg C_u)
        refine ⟨?_, ?_⟩
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
              ≤ (apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 * C_u ^ 2) *
                  (ε₁ * Real.sqrt ε₁) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (T.hx i * (N : ℝ)⁻¹) :=
                (mul_le_mul_of_nonneg_left hdx hε₁.le).trans_eq (by ring)
            _ ≤ Cx * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul hAx_le heps_sqrt (by positivity) hCx) hR_sq)
                  (hx_inv_le_cellWeight hT hi hj)
                  (mul_nonneg (hT.hx_pos hi).le (inv_nonneg.mpr hNp.le))
                  (mul_nonneg (mul_nonneg hCx hsum0) hR_sq)
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
              ≤ (apelH1Const k * (k + 1 : ℝ) * H ^ (2 * k) * Gy ^ 2 * C_u ^ 2) *
                  (ε₁ * (Real.sqrt ε₁)⁻¹) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (T.hx i * (N : ℝ)⁻¹) :=
                (mul_le_mul_of_nonneg_left hdy hε₁.le).trans_eq (by ring)
            _ ≤ Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul hAy_le heps_inv (by positivity) hCy) hR_sq)
                  (hx_inv_le_cellWeight hT hi hj)
                  (mul_nonneg (hT.hx_pos hi).le (inv_nonneg.mpr hNp.le))
                  (mul_nonneg (mul_nonneg hCy hsum0) hR_sq)
      · have hdx0 : l2NormSqOn (T.rect i j) (partialDerivX e) ≤
            ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2) *
              ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j := by
          have hM : ∀ q ∈ T.rect i j,
              |partialDerivX v q| ≤ C_u * Gy_tr * (N : ℝ) ^ (-(k : ℝ)) := fun q hq ↦ by
            rw [← iteratedPartialDeriv_one_zero]
            have h0 : |iteratedPartialDeriv 1 0 v q| ≤
                C_u * Real.exp (-delta * q.2 / Real.sqrt ε₁) := by
              simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 1 0 (by omega)
            have hey := ((coarse_exp_y_le hsymm hbeta hε hjN hj_f).2 q hq).trans
              (mul_le_mul_of_nonneg_left
                (rpow_neg_le_of_le' hN
                  ((by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ (k + 1 : ℕ)).trans htau))
                hGy_tr.le)
            exact (h0.trans (mul_le_mul_of_nonneg_left hey hCu)).trans_eq (by ring)
          have h0c : 0 ≤ (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 *
              ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := by have := c1Deriv2DConst_pos k; positivity
          calc l2NormSqOn (T.rect i j) (partialDerivX e)
              ≤ (1 + c1Deriv2DConst k) ^ 2 * T.hx i * T.hy j *
                  (C_u * Gy_tr * (N : ℝ) ^ (-(k : ℝ))) ^ 2 :=
                cell_dx_err_le_of_c1 hT hk hi hj hv1 hM
            _ = ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2) * (T.hx i * T.hy j) := by ring
            _ ≤ ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2) * cellWeight T i j :=
                mul_le_mul_of_nonneg_left (hx_hy_le_cellWeight hT hi hj) h0c
            _ = ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2) *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j := by ring
        have hdy0 := coarse_y_dy_ciarlet hsymm hbeta hε hiN hjN hj_f hCu hv
          (fun q hq ↦ by
            simpa using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0 (Nat.zero_le _))
          (fun q hq ↦ by
            rw [← iteratedPartialDeriv_zero_one]
            have h1 := inv_sqrt_pow_eq_rpow hε₁ 1; rw [pow_one] at h1
            simpa [h1] using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 1 (by omega))
        have hCx_le : (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 ≤ Cx := by
          dsimp [Cx]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (sq_nonneg C_u)
        have hCy_le : K_cy * C_u ^ 2 ≤ Cy := by
          dsimp [Cy]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (sq_nonneg C_u)
        have heps_inv : ε₁ * (Real.sqrt ε₁)⁻¹ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := by
          rw [(eps_mul_inv_sqrt hε₁).1]; exact hsqrt_sum
        refine ⟨?_, ?_⟩
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
              ≤ ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2) * ε₁ *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                (mul_le_mul_of_nonneg_left hdx0 hε₁.le).trans_eq (by ring)
            _ ≤ Cx * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul hCx_le heps_sum hε₁.le hCx) hR_sq) hcw0
        · calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
              ≤ (K_cy * C_u ^ 2) * (ε₁ * (Real.sqrt ε₁)⁻¹) *
                  ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (T.hx i * (N : ℝ)⁻¹) :=
                (mul_le_mul_of_nonneg_left hdy0 hε₁.le).trans_eq (by ring)
            _ ≤ Cy * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 * cellWeight T i j :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul hCy_le heps_inv (by positivity) hCy) hR_sq)
                  (hx_inv_le_cellWeight hT hi hj)
                  (mul_nonneg (hT.hx_pos hi).le (inv_nonneg.mpr hNp.le))
                  (mul_nonneg (mul_nonneg hCy hsum0) hR_sq)
  have hh1 : ε₁ * h1SeminormSq e ≤ K₁ * (ε₁ ^ (1 / 2 : ℝ) + ε₂) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 :=
    (eps_h1_interp_err_sq_le_of_cellWeight hT hk hv hε₁
      (fun i hi j hj ↦ (hcell i hi j hj).1) (fun i hi j hj ↦ (hcell i hi j hj).2)).trans_eq
      (by dsimp [K₁]; ring)
  have hl2_sq := (l2NormSq_le_of_l2Norm_le (hl2 hsymm hε hv hbd)).trans_eq (mul_pow _ _ 2)
  exact energyNorm_le_of_sq_bounds hε₁.le hε₂ hK₁ (sq_nonneg C₀)
    (energyNormSq_le_of_eps_h1_and_l2 hh1 hl2_sq)

/-- `ε₁`-energy Lagrange interpolation error for the left exponential layer component `E₁₀`. -/
theorem exists_e10_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E10 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E10 →
      IsExpLeftBounded E10 k p (mu0 bStar beta ε₁ ε₂) C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E10 q - T.lagrangeInterp k E10 q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :=
  let ⟨C, hC, h⟩ := symm_e10_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ h hε₂.le (SymmMeshParams.of_bakhvalov hmesh)
    (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh) hv hbd⟩

/-- `ε₁`-energy Lagrange interpolation error for the right exponential layer component `E₁₁`
  (via `reflectX`). -/
theorem exists_e11_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E11 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E11 →
      IsExpRightBounded E11 k p (mu1 lam beta ε₁ ε₂) C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E11 q - T.lagrangeInterp k E11 q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :=
  let ⟨C, hC, h⟩ := symm_e10_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectX hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).2.trans_le (h hε₂.le
      (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).swap_mu
      (hv.comp contDiff_reflectX) (isExpRightBounded_iff_comp_reflectX.mp hbd))⟩

/-- `ε₁`-energy Lagrange interpolation error for the bottom parabolic layer component `E₂₀`. -/
theorem exists_e20_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E20 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E20 →
      IsParabolicBottomBounded E20 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E20 q - T.lagrangeInterp k E20 q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :=
  let ⟨C, hC, h⟩ := symm_e20_energy_interp_error k tau p delta beta C_u hk htau hp0 hdelta
    hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ h hε₂.le (SymmMeshParams.of_bakhvalov hmesh)
    (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le hv hbd⟩

/-- `ε₁`-energy Lagrange interpolation error for the top parabolic layer component `E₂₁`
  (via `reflectY`). -/
theorem exists_e21_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E21 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E21 →
      IsParabolicTopBounded E21 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E21 q - T.lagrangeInterp k E21 q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :=
  let ⟨C, hC, h⟩ := symm_e20_energy_interp_error k tau p delta beta C_u hk htau hp0 hdelta
    hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).2.trans_le (h hε₂.le
      (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le
      (hv.comp contDiff_reflectY) (isParabolicTopBounded_iff_comp_reflectY.mp hbd))⟩

/-- **Lemma 7** (`arXiv:2011.12718v1`, `\label{eq:Interpolation-E-energy}`): `ε₁`-energy-norm
  Lagrange interpolation bounds for the four boundary layer components `E₁₀, E₁₁, E₂₀, E₂₁`,
  paired with `‖P E₁₁‖_E ≤ C N^{-τ - 1/2}` and `‖Θ E₁₁‖_E ≤ C ε₁^{1/4} N^{-τ}`. -/
theorem lemma7_boundary_layer_energy (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ d.E10 q - T.lagrangeInterp k d.E10 q) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        energyNorm ε₁ (fun q ↦ d.E11 q - T.lagrangeInterp k d.E11 q) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        energyNorm ε₁ (fun q ↦ d.E20 q - T.lagrangeInterp k d.E20 q) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        energyNorm ε₁ (fun q ↦ d.E21 q - T.lagrangeInterp k d.E21 q) ≤
          C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
            (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ∧
        energyNorm ε₁ (projP T k d.E11) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
        energyNorm ε₁ (projTheta T k d.E11) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  by_cases hp1 : p < 1
  · obtain ⟨C10, _, h10⟩ := exists_e10_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C11, _, h11⟩ := exists_e11_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C20, _, h20⟩ := exists_e20_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C21, _, h21⟩ := exists_e21_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨CP, hCP, hP⟩ := exists_projP_e11_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    obtain ⟨CT, _, hT⟩ := exists_projTheta_e11_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    let C := C10 + C11 + C20 + C21 + CP + CT
    refine ⟨C, by positivity, fun {N ε₁ ε₂ d} hε₂ hmesh hsm hbd ↦ ?_⟩
    rcases hsm with ⟨_, hs10, hs11, hs20, hs21, _, _, _, _⟩
    rw [NineTermDecomp.hasComponentBounds_iff] at hbd
    rcases hbd with ⟨_, hb10, hb11, hb20, hb21, _, _, _, _⟩
    have hε₁ := hmesh.eps1_pos
    have hR0 : 0 ≤ (ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
        (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hε₁.le _) hε₂.le) _)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have hP0 : 0 ≤ (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hT0 : 0 ≤ (N : ℝ) ^ (-tau) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hε14 : 0 ≤ ε₁ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε₁.le _
    exact ⟨(h10 hε₂ hmesh hs10 hb10).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h11 hε₂ hmesh hs11 hb11).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h20 hε₂ hmesh hs20 hb20).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h21 hε₂ hmesh hs21 hb21).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (hP hε₂ hmesh hs11 hb11).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hP0),
      (hT hε₂ hmesh hs11 hb11).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε14) hT0)⟩
  · exact ⟨1, zero_lt_one, fun _ hmesh _ _ ↦ False.elim (hp1 hmesh.p_lt_one)⟩

end BoundaryLayerEnergy

/-! ### 3. Lemma 8 (`\label{eq:Interpolation-E-2}`): Sharp `O(N^{-(k+1)})` Corner-Layer Energy -/

section CornerLayerEnergy

private lemma symm_e31_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ ε₂ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ →
      SymmScaling N bStar lam beta muA muB ε₁ ε₂ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsCorner31Bounded v k p muA ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta muA muB ε₁
      energyNorm ε₁ (fun q ↦ v q - T.lagrangeInterp k v q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  obtain ⟨C₀, _, hl2⟩ := symm_e31_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta
    hbeta hCu
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haH1 := apelH1Const_pos k; have hcpos := ciarletInv1DConst_pos k
  have hc1pos := c1Deriv2DConst_pos k
  let Gx := (1 + 8 * tau / p) ^ tau; have hGx : 0 < Gx := by dsimp [Gx]; positivity
  let Gy := (1 + 8 * tau / delta) ^ tau; have hGy : 0 < Gy := by dsimp [Gy]; positivity
  let Gy_tr := (Real.sqrt beta + 4) ^ tau; have hGy_tr : 0 < Gy_tr := by dsimp [Gy_tr]; positivity
  let K_cx := (p⁻¹ + 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (min (tau / (2 * p)) 1)⁻¹) *
    ((5 : ℝ) ^ tau) ^ 2
  have hK_cx : 0 < K_cx := by
    have hm_pos : 0 < min (tau / (2 * p)) 1 := lt_min (by positivity) zero_lt_one
    dsimp [K_cx]; positivity
  let K_cy := (delta⁻¹ + 2 * ciarletInv1DConst k *
    ((k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) ^ 2 * (delta / tau)) * Gy_tr ^ 2
  have hK_cy : 0 < K_cy := by dsimp [K_cy]; positivity
  let S_sc := (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) *
    (Real.sqrt beta + beta / lam)
  have hS_sc0 : 0 < S_sc := mul_pos
    (add_pos (lt_of_lt_of_le hlam (le_max_right _ _))
      (lt_of_lt_of_le (Real.sqrt_pos.mpr hbeta) (le_max_right _ _))) (by positivity)
  let Kx1 := apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * S_sc * Real.sqrt beta * C_u ^ 2
  let Kx2 := (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * Gx ^ 2 * S_sc * C_u ^ 2
  let Kx3 := K_cx * Gy ^ 2 * S_sc * Real.sqrt beta * C_u ^ 2
  let Kx4 := K_cx * Gy_tr ^ 2 * S_sc * C_u ^ 2
  let Ky1 := apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * Real.sqrt beta * C_u ^ 2
  let Ky2 := K_cy * Gx ^ 2 * Real.sqrt beta * C_u ^ 2
  let Ky3 := (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * Gy ^ 2 * C_u ^ 2
  let Ky4 := (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2
  have hKx1 : 0 ≤ Kx1 := by dsimp [Kx1]; positivity
  have hKx2 : 0 ≤ Kx2 := by dsimp [Kx2]; positivity
  have hKx3 : 0 ≤ Kx3 := by dsimp [Kx3]; positivity
  have hKx4 : 0 ≤ Kx4 := by dsimp [Kx4]; positivity
  have hKy1 : 0 ≤ Ky1 := by dsimp [Ky1]; positivity
  have hKy2 : 0 ≤ Ky2 := by dsimp [Ky2]; positivity
  have hKy3 : 0 ≤ Ky3 := by dsimp [Ky3]; positivity
  have hKy4 : 0 ≤ Ky4 := by dsimp [Ky4]; positivity
  let Kx := Kx1 + Kx2 + Kx3 + Kx4
  let Ky := Ky1 + Ky2 + Ky3 + Ky4
  let K_tot := 4 * (Kx + Ky) + C₀ ^ 2
  have hK_tot : 0 ≤ K_tot := by dsimp [K_tot, Kx, Ky]; positivity
  refine ⟨Real.sqrt K_tot + 1, by positivity,
    fun {N muA muB ε₁ ε₂ v} hsymm hscale hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  let e := fun q ↦ v q - T.lagrangeInterp k v q
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos
  have hε₁ := hsymm.eps1_pos; have hmA := hsymm.muA_pos
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (by norm_cast; omega)
  rcases symm_corner_scaling hlam hbeta hsymm hscale with
    ⟨_, hsc_max_inv, hsc_mu, hsc_mu_sq, hsc_inv_sq, hsc_inv_sqrt⟩
  set R_sq := ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2
  have hR_sq : 0 ≤ R_sq := sq_nonneg _
  have htau_le : (N : ℝ) ^ (-tau) ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
    rpow_neg_le_of_le' hN htau
  have htau_sq_le : ((N : ℝ) ^ (-tau)) ^ 2 ≤ R_sq :=
    pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) htau_le 2
  have htau_invN : ((N : ℝ) ^ (-tau)) ^ 2 ≤ (N : ℝ)⁻¹ :=
    rpow_neg_tau_sq_le_inv_N hN hk htau
  have hcell : ∀ i < T.N, ∀ j < T.N,
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤ Kx * R_sq * cellWeight T i j ∧
      ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤ Ky * R_sq * cellWeight T i j :=
    fun i hi j hj ↦ by
      have hiN : i < N := by rwa [bakhvalovMesh_N] at hi
      have hjN : j < N := by rwa [bakhvalovMesh_N] at hj
      have hcw0 := cellWeight_nonneg hT hi hj
      have hRC0 : 0 ≤ R_sq * cellWeight T i j := mul_nonneg hR_sq hcw0
      by_cases hi_f : i ≤ N / 4 - 2
      · by_cases hj_f : j ≤ N / 4 - 2
        · -- Q1: fine-x, fine-y
          rcases cell_h1_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := muA)
            (Ay := (Real.sqrt ε₁)⁻¹) (Mx := Real.exp (-p * muA * T.x i))
            (My := Real.exp (-delta * T.y j / Real.sqrt ε₁))
            (Kx0 := Gx ^ 2 * muA⁻¹) (Kx1 := Gx ^ 2 * muA)
            (Ky0 := Gy ^ 2 * Real.sqrt ε₁) (Ky1 := Gy ^ 2 * (Real.sqrt ε₁)⁻¹)
            (wx := (N : ℝ)⁻¹) (wy := (N : ℝ)⁻¹)
            (by positivity) (by positivity) (by positivity)
            (fun q hq a b hab ↦ corner_deriv_mono_on_rect hT hi hj hp0 hmA hdelta hε₁ hCu hbd hq
              hab)
            (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).1)
            (fun l hl ↦ (fine_x_h1_fac hsymm hl hi_f).2)
            (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).1)
            (fun r hr ↦ (fine_y_h1_fac hsymm hr hj_f).2) with ⟨hdx, hdy⟩
          have hdx_q1 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
              Kx1 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
                ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2) *
                    (ε₁ * muA * Real.sqrt ε₁) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
                  (mul_le_mul_of_nonneg_left hdx hε₁.le).trans_eq (by ring)
              _ ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2) *
                    (S_sc * Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    cellWeight T i j :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsc_mu_sq (by positivity)) (sq_nonneg _))
                    (inv_inv_le_cellWeight hT hi hj) (by positivity) (by positivity)
              _ = Kx1 * R_sq * cellWeight T i j := by
                  dsimp [Kx1, R_sq]; rw [← rpow_neg_k_mul_inv_sq k hN]; ring
          have hdy_q1 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
              Ky1 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
                ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2) *
                    (ε₁ * muA⁻¹ * (Real.sqrt ε₁)⁻¹) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
                  (mul_le_mul_of_nonneg_left hdy hε₁.le).trans_eq (by ring)
              _ ≤ (apelH1Const k * (k + 1 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2) *
                    (Real.sqrt beta * ((N : ℝ)⁻¹) ^ 2) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    cellWeight T i j :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsc_inv_sq (by positivity)) (sq_nonneg _))
                    (inv_inv_le_cellWeight hT hi hj) (by positivity) (by positivity)
              _ = Ky1 * R_sq * cellWeight T i j := by
                  dsimp [Ky1, R_sq]; rw [← rpow_neg_k_mul_inv_sq k hN]; ring
          exact ⟨hdx_q1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_1 hKx2 hKx3 hKx4) hR_sq) hcw0),
            hdy_q1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_1 hKy2 hKy3 hKy4) hR_sq) hcw0)⟩
        · -- Q2: fine-x, coarse-y
          have hey := coarse_exp_y_le (i := i) hsymm hbeta hscale.eps1_le hjN hj_f
          have hfx0 := fine_x_h1_zero hsymm hi_f
          have hM_dx : ∀ q ∈ T.rect i j, |partialDerivX v q| ≤
              C_u * Gy_tr * (muA * Real.exp (-p * muA * T.x i)) * (N : ℝ) ^ (-tau) :=
            fun q hq ↦ by
              have h0 := corner_deriv_on_rect_dx hT hi hj hbd hq
              have hxy := mul_le_mul (exp_x_mono_on_rect hp0 hmA hq) (hey.2 q hq)
                (Real.exp_pos _).le (Real.exp_pos _).le
              have hmul : C_u * muA *
                  (Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁)) ≤
                  C_u * muA * (Real.exp (-p * muA * T.x i) * (Gy_tr * (N : ℝ) ^ (-tau))) :=
                mul_le_mul_of_nonneg_left hxy (mul_nonneg hCu hmA.le)
              exact (h0.trans ((by ring :
                C_u * muA * Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) =
                  C_u * muA * (Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * q.2 / Real.sqrt ε₁))) ▸ hmul)).trans_eq (by ring)
          have hdx_cell := cell_dx_err_le_of_c1 hT hk hi hj hv1 hM_dx
          have hdx_q2 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
              Kx2 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
                ≤ (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 * ε₁ *
                    (T.hx i * (muA * Real.exp (-p * muA * T.x i)) ^ 2) *
                    ((N : ℝ) ^ (-tau)) ^ 2 * T.hy j :=
                  (mul_le_mul_of_nonneg_left hdx_cell hε₁.le).trans_eq (by ring)
              _ ≤ (1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * C_u ^ 2 * ε₁ *
                    (Gx ^ 2 * muA * (N : ℝ)⁻¹) * R_sq * T.hy j :=
                  mul_le_mul_of_nonneg_right (mul_le_mul
                    (mul_le_mul_of_nonneg_left hfx0.2 (by positivity)) htau_sq_le (sq_nonneg _)
                    (by positivity)) (hT.hy_pos hj).le
              _ = ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * Gx ^ 2 * C_u ^ 2) * (ε₁ * muA) *
                    R_sq * ((N : ℝ)⁻¹ * T.hy j) := by ring
              _ ≤ ((1 + c1Deriv2DConst k) ^ 2 * Gy_tr ^ 2 * Gx ^ 2 * C_u ^ 2) * S_sc *
                    R_sq * cellWeight T i j :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsc_mu (by positivity)) hR_sq)
                    (inv_hy_le_cellWeight hT hi hj)
                    (mul_nonneg (inv_nonneg.mpr hNp.le) (hT.hy_pos hj).le) (by positivity)
              _ = Kx2 * R_sq * cellWeight T i j := by dsimp [Kx2]; ring
          have hdy_ci := coarse_y_dy_ciarlet hsymm hbeta hscale.eps1_le hiN hjN hj_f
            (C_u := C_u * Real.exp (-p * muA * T.x i)) (by positivity) hv
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_zero hT hi hj hbd hq
              have hxy := mul_le_mul_of_nonneg_right (exp_x_mono_on_rect hp0 hmA hq)
                (Real.exp_pos (-delta * q.2 / Real.sqrt ε₁)).le
              have h1 := mul_le_mul_of_nonneg_left hxy hCu
              exact (h0.trans_eq (mul_assoc _ _ _)).trans (h1.trans_eq (mul_assoc _ _ _).symm))
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_dy hT hi hj hε₁ hbd hq
              have hxy := mul_le_mul_of_nonneg_right (exp_x_mono_on_rect hp0 hmA hq)
                (Real.exp_pos (-delta * q.2 / Real.sqrt ε₁)).le
              have hmul := mul_le_mul_of_nonneg_left hxy
                (mul_nonneg hCu (inv_nonneg.mpr (Real.sqrt_nonneg ε₁)))
              exact (h0.trans ((by ring :
                C_u * (Real.sqrt ε₁)⁻¹ * Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * q.2 / Real.sqrt ε₁) =
                  C_u * (Real.sqrt ε₁)⁻¹ * (Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * q.2 / Real.sqrt ε₁))) ▸ hmul)).trans_eq (by ring))
          have hdy_q2 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
              Ky2 * R_sq * cellWeight T i j := by
            have hmu_sq : muA⁻¹ * (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (-((1 : ℕ) : ℝ))) ^ 2 := by
              rw [Nat.cast_one, Real.rpow_neg_one, sq]
              exact mul_le_mul_of_nonneg_right hsymm.inv_muA_le_inv_N (inv_nonneg.mpr hNp.le)
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
                ≤ (K_cy * C_u ^ 2) * (ε₁ * (Real.sqrt ε₁)⁻¹) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    (T.hx i * (Real.exp (-p * muA * T.x i)) ^ 2) * (N : ℝ)⁻¹ :=
                  (mul_le_mul_of_nonneg_left hdy_ci hε₁.le).trans_eq (by ring)
              _ ≤ (K_cy * C_u ^ 2) * (Real.sqrt beta * (N : ℝ)⁻¹) * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 *
                    (Gx ^ 2 * muA⁻¹ * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsc_inv_sqrt (by positivity)) (sq_nonneg _))
                    hfx0.1 (mul_nonneg (hT.hx_pos hi).le (sq_nonneg _)) (by positivity))
                    (inv_nonneg.mpr hNp.le)
              _ = (K_cy * Gx ^ 2 * Real.sqrt beta * C_u ^ 2) *
                    (((N : ℝ) ^ (-(k : ℝ))) ^ 2 * (muA⁻¹ * (N : ℝ)⁻¹)) * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
                  by ring
              _ ≤ (K_cy * Gx ^ 2 * Real.sqrt beta * C_u ^ 2) *
                    (((N : ℝ) ^ (-(k : ℝ))) ^ 2 * ((N : ℝ) ^ (-((1 : ℕ) : ℝ))) ^ 2) *
                    cellWeight T i j :=
                  mul_le_mul (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hmu_sq (sq_nonneg _)) (by positivity))
                    (inv_inv_le_cellWeight hT hi hj) (mul_nonneg (inv_nonneg.mpr hNp.le)
                      (inv_nonneg.mpr hNp.le)) (by positivity)
              _ = Ky2 * R_sq * cellWeight T i j := by
                  dsimp [Ky2, R_sq]
                  rw [rpow_neg_add_nat_sq k 1 (k + 1) hN rfl]
          exact ⟨hdx_q2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_2 hKx1 hKx3 hKx4) hR_sq) hcw0),
            hdy_q2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_2 hKy1 hKy3 hKy4) hR_sq) hcw0)⟩
      · have hex := coarse_exp_x_le (j := j) hsymm hiN hi_f
        by_cases hj_f : j ≤ N / 4 - 2
        · -- Q3: coarse-x, fine-y
          have hfy0 := fine_y_h1_zero hsymm hj_f
          have hdx_ci := coarse_x_dx_ciarlet hsymm hiN hjN hi_f
            (C_y := C_u * Real.exp (-delta * T.y j / Real.sqrt ε₁)) (by positivity) hv
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_zero hT hi hj hbd hq
              have hxy := mul_le_mul_of_nonneg_left (exp_y_mono_on_rect ε₁ hdelta hq)
                (Real.exp_pos (-p * muA * q.1)).le
              have h1 := mul_le_mul_of_nonneg_left hxy hCu
              calc |v q|
                  ≤ C_u * Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) := h0
                _ ≤ C_u * (Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * T.y j / Real.sqrt ε₁)) := by
                  rw [mul_assoc C_u]; exact h1
                _ = C_u * Real.exp (-delta * T.y j / Real.sqrt ε₁) *
                    Real.exp (-p * muA * q.1) := by ring)
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_dx hT hi hj hbd hq
              have hxy := mul_le_mul_of_nonneg_left (exp_y_mono_on_rect ε₁ hdelta hq)
                (Real.exp_pos (-p * muA * q.1)).le
              have h1 := mul_le_mul_of_nonneg_left hxy (mul_nonneg hCu hmA.le)
              calc |partialDerivX v q|
                  ≤ C_u * muA * Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * q.2 / Real.sqrt ε₁) := h0
                _ ≤ C_u * muA * (Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * T.y j / Real.sqrt ε₁)) := by
                  rw [mul_assoc (C_u * muA)]; exact h1
                _ = C_u * Real.exp (-delta * T.y j / Real.sqrt ε₁) * muA *
                    Real.exp (-p * muA * q.1) := by ring)
          have hdx_q3 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
              Kx3 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
                ≤ (K_cx * C_u ^ 2) * (ε₁ * max muA muB) * (N : ℝ) * ((N : ℝ) ^ (-tau)) ^ 2 *
                    (T.hy j * (Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2) :=
                  (mul_le_mul_of_nonneg_left hdx_ci hε₁.le).trans_eq (by ring)
              _ ≤ (K_cx * C_u ^ 2) * (S_sc * (N : ℝ)⁻¹) * (N : ℝ) * R_sq *
                    (Gy ^ 2 * Real.sqrt ε₁ * (N : ℝ)⁻¹) :=
                  mul_le_mul (mul_le_mul
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsc_max_inv (by positivity)) hNp.le)
                    htau_sq_le (sq_nonneg _) (by positivity))
                    hfy0.1 (mul_nonneg (hT.hy_pos hj).le (sq_nonneg _)) (by positivity)
              _ = (K_cx * Gy ^ 2 * S_sc * C_u ^ 2) * Real.sqrt ε₁ *
                    ((N : ℝ) * (N : ℝ)⁻¹) * R_sq * (N : ℝ)⁻¹ := by ring
              _ ≤ (K_cx * Gy ^ 2 * S_sc * C_u ^ 2) * (Real.sqrt beta * (N : ℝ)⁻¹) * 1 *
                    R_sq * (N : ℝ)⁻¹ := by
                  rw [mul_inv_cancel₀ hNp.ne', mul_one, mul_one]
                  have hse_sc : K_cx * Gy ^ 2 * S_sc * C_u ^ 2 * Real.sqrt ε₁ ≤
                      K_cx * Gy ^ 2 * S_sc * C_u ^ 2 * (Real.sqrt beta * (N : ℝ)⁻¹) :=
                    mul_le_mul_of_nonneg_left hscale.sqrt_eps1_le (by positivity)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    hse_sc hR_sq) (inv_nonneg.mpr hNp.le)
              _ = Kx3 * R_sq * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by dsimp [Kx3]; ring
              _ ≤ Kx3 * R_sq * cellWeight T i j :=
                  mul_le_mul_of_nonneg_left (inv_inv_le_cellWeight hT hi hj) (by positivity)
          have hM_dy : ∀ q ∈ T.rect i j, |partialDerivY v q| ≤
              C_u * (5 : ℝ) ^ tau * ((Real.sqrt ε₁)⁻¹ *
                Real.exp (-delta * T.y j / Real.sqrt ε₁)) * (N : ℝ) ^ (-tau) :=
            fun q hq ↦ by
              have h0 := corner_deriv_on_rect_dy hT hi hj hε₁ hbd hq
              have hxy := mul_le_mul (hex.2 q hq) (exp_y_mono_on_rect ε₁ hdelta hq)
                (Real.exp_pos _).le (by positivity)
              have hmul : C_u * (Real.sqrt ε₁)⁻¹ *
                  (Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁)) ≤
                  C_u * (Real.sqrt ε₁)⁻¹ *
                  ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) * Real.exp (-delta * T.y j / Real.sqrt ε₁)) :=
                mul_le_mul_of_nonneg_left hxy (by positivity)
              have hl : C_u * (Real.sqrt ε₁)⁻¹ * Real.exp (-p * muA * q.1) *
                  Real.exp (-delta * q.2 / Real.sqrt ε₁) =
                  C_u * (Real.sqrt ε₁)⁻¹ *
                  (Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁)) := by ring
              have hr : C_u * (Real.sqrt ε₁)⁻¹ *
                  ((5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) * Real.exp (-delta * T.y j / Real.sqrt ε₁)) =
                  C_u * (5 : ℝ) ^ tau *
                    ((Real.sqrt ε₁)⁻¹ * Real.exp (-delta * T.y j / Real.sqrt ε₁)) *
                    (N : ℝ) ^ (-tau) := by ring
              exact (h0.trans (hl ▸ hmul)).trans_eq hr
          have hdy_cell := cell_dy_err_le_of_c1 hT hk hi hj hv1 hM_dy
          have hse1 : Real.sqrt ε₁ ≤ 1 := hsymm.sqrt_eps1_le.trans (by norm_num)
          have hdy_q3 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
              Ky3 * R_sq * cellWeight T i j := by
            have h0_fy : 0 ≤ (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 *
                T.hx i := mul_nonneg (by positivity) (hT.hx_pos hi).le
            have h0_fx : 0 ≤ Gy ^ 2 * (Real.sqrt ε₁)⁻¹ * (N : ℝ)⁻¹ := by positivity
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
                ≤ (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 * T.hx i *
                    (T.hy j * ((Real.sqrt ε₁)⁻¹ *
                      Real.exp (-delta * T.y j / Real.sqrt ε₁)) ^ 2) *
                    (ε₁ * ((N : ℝ) ^ (-tau)) ^ 2) :=
                  (mul_le_mul_of_nonneg_left hdy_cell hε₁.le).trans_eq (by ring)
              _ ≤ (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 * T.hx i *
                    (Gy ^ 2 * (Real.sqrt ε₁)⁻¹ * (N : ℝ)⁻¹) * (ε₁ * R_sq) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hfy0.2 h0_fy)
                    (mul_le_mul_of_nonneg_left htau_sq_le hε₁.le)
                    (mul_nonneg hε₁.le (sq_nonneg _)) (mul_nonneg h0_fy h0_fx)
              _ = ((1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * Gy ^ 2 * C_u ^ 2) *
                    (ε₁ * (Real.sqrt ε₁)⁻¹) * R_sq * (T.hx i * (N : ℝ)⁻¹) := by ring
              _ ≤ Ky3 * 1 * R_sq * cellWeight T i j := by
                  rw [(eps_mul_inv_sqrt hε₁).1]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hse1 hKy3) hR_sq)
                    (hx_inv_le_cellWeight hT hi hj)
                    (mul_nonneg (hT.hx_pos hi).le (inv_nonneg.mpr hNp.le)) (by positivity)
              _ = Ky3 * R_sq * cellWeight T i j := by ring
          exact ⟨hdx_q3.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_3 hKx1 hKx2 hKx4) hR_sq) hcw0),
            hdy_q3.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_3 hKy1 hKy2 hKy4) hR_sq) hcw0)⟩
        · -- Q4: coarse-x, coarse-y
          have hey := coarse_exp_y_le (i := i) hsymm hbeta hscale.eps1_le hjN hj_f
          have hdx_ci := coarse_x_dx_ciarlet hsymm hiN hjN hi_f
            (C_y := C_u * Gy_tr * (N : ℝ) ^ (-tau)) (by positivity) hv
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_zero hT hi hj hbd hq
              have h1 := mul_le_mul_of_nonneg_left (hey.2 q hq)
                (Real.exp_pos (-p * muA * q.1)).le
              have h2 := mul_le_mul_of_nonneg_left h1 hCu
              calc |v q|
                  ≤ C_u * Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) := h0
                _ ≤ C_u * (Real.exp (-p * muA * q.1) * (Gy_tr * (N : ℝ) ^ (-tau))) := by
                  rw [mul_assoc C_u]; exact h2
                _ = C_u * Gy_tr * (N : ℝ) ^ (-tau) * Real.exp (-p * muA * q.1) := by
                  dsimp [Gy_tr]; ring)
            (fun q hq ↦ by
              have h0 := corner_deriv_on_rect_dx hT hi hj hbd hq
              have h1 := mul_le_mul_of_nonneg_left (hey.2 q hq)
                (Real.exp_pos (-p * muA * q.1)).le
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCu hmA.le)
              calc |partialDerivX v q|
                  ≤ C_u * muA * Real.exp (-p * muA * q.1) *
                    Real.exp (-delta * q.2 / Real.sqrt ε₁) := h0
                _ ≤ C_u * muA * (Real.exp (-p * muA * q.1) * (Gy_tr * (N : ℝ) ^ (-tau))) := by
                  rw [mul_assoc (C_u * muA)]; exact h2
                _ = C_u * Gy_tr * (N : ℝ) ^ (-tau) * muA * Real.exp (-p * muA * q.1) := by
                  dsimp [Gy_tr]; ring)
          have hdx_q4 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e) ≤
              Kx4 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivX e)
                ≤ (K_cx * Gy_tr ^ 2 * C_u ^ 2) * ((ε₁ * max muA muB) * (N : ℝ)) *
                    ((N : ℝ) ^ (-tau)) ^ 2 * (((N : ℝ) ^ (-tau)) ^ 2 * T.hy j) :=
                  (mul_le_mul_of_nonneg_left hdx_ci hε₁.le).trans_eq (by ring)
              _ ≤ (K_cx * Gy_tr ^ 2 * C_u ^ 2) * ((S_sc * (N : ℝ)⁻¹) * (N : ℝ)) *
                    R_sq * ((N : ℝ)⁻¹ * T.hy j) :=
                  mul_le_mul (mul_le_mul
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_max_inv hNp.le)
                      (by positivity))
                    htau_sq_le (sq_nonneg _) (by positivity))
                    (mul_le_mul_of_nonneg_right htau_invN (hT.hy_pos hj).le)
                    (mul_nonneg (sq_nonneg _) (hT.hy_pos hj).le) (by positivity)
              _ = Kx4 * ((N : ℝ)⁻¹ * (N : ℝ)) * R_sq * ((N : ℝ)⁻¹ * T.hy j) := by
                  dsimp [Kx4]; ring
              _ ≤ Kx4 * R_sq * cellWeight T i j := by
                  rw [inv_mul_cancel₀ hNp.ne', mul_one]
                  exact mul_le_mul_of_nonneg_left (inv_hy_le_cellWeight hT hi hj)
                    (mul_nonneg hKx4 hR_sq)
          have hM_dy : ∀ q ∈ T.rect i j, |partialDerivY v q| ≤
              C_u * (5 : ℝ) ^ tau * (Real.sqrt ε₁)⁻¹ * (N : ℝ) ^ (-tau) := fun q hq ↦ by
            have h0 := corner_deriv_on_rect_dy hT hi hj hε₁ hbd hq
            have hey1 := (rect_exp_le_one hT hi hj ε₁ hp0.le hmA.le hdelta.le hq).2
            have h1 := (h0.trans (mul_le_of_le_one_right (by positivity) hey1)).trans
              (mul_le_mul_of_nonneg_left (hex.2 q hq) (by positivity))
            exact h1.trans_eq (by ring)
          have hdy_cell := cell_dy_err_le_of_c1 hT hk hi hj hv1 hM_dy
          have hdy_q4 : ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e) ≤
              Ky4 * R_sq * cellWeight T i j := by
            calc ε₁ * l2NormSqOn (T.rect i j) (partialDerivY e)
                ≤ (1 + c1Deriv2DConst k) ^ 2 * ((5 : ℝ) ^ tau) ^ 2 * C_u ^ 2 *
                    (ε₁ * ((Real.sqrt ε₁)⁻¹) ^ 2) * ((N : ℝ) ^ (-tau)) ^ 2 *
                    (T.hx i * T.hy j) :=
                  (mul_le_mul_of_nonneg_left hdy_cell hε₁.le).trans_eq (by ring)
              _ ≤ Ky4 * R_sq * cellWeight T i j := by
                  rw [(eps_mul_inv_sqrt hε₁).2, mul_one]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left htau_sq_le hKy4)
                    (hx_hy_le_cellWeight hT hi hj)
                    (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le) (by positivity)
          exact ⟨hdx_q4.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_4 hKx1 hKx2 hKx3) hR_sq) hcw0),
            hdy_q4.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_sum4_4 hKy1 hKy2 hKy3) hR_sq) hcw0)⟩
  have hh1 := (eps_h1_interp_err_sq_le_of_cellWeight hT hk hv hε₁
    (fun i hi j hj ↦ (hcell i hi j hj).1) (fun i hi j hj ↦ (hcell i hi j hj).2))
  have hl2_sq := (l2NormSq_le_of_l2Norm_le (hl2 hsymm hscale.eps1_le hv hbd)).trans_eq
    (mul_pow _ _ 2)
  have hen : energyNormSq ε₁ e ≤ K_tot * R_sq := by
    refine (energyNormSq_le_of_eps_h1_and_l2 hh1 hl2_sq).trans_eq ?_
    dsimp [K_tot, R_sq]; ring
  exact energyNorm_le_of_sq_single hK_tot hen

/-- Sharp `O(N^{-(k+1)})` `ε₁`-energy Lagrange interpolation error for the corner layer `E₃₁`. -/
theorem exists_e31_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E31 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E31 →
      IsCorner31Bounded E31 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E31 q - T.lagrangeInterp k E31 q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ h (SymmMeshParams.of_bakhvalov hmesh)
    (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh) hv hbd⟩

/-- Sharp `O(N^{-(k+1)})` `ε₁`-energy Lagrange interpolation error for `E₃₂` (via `reflectX`). -/
theorem exists_e32_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E32 q - T.lagrangeInterp k E32 q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectX hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).2.trans_le (h (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).swap_mu
      (hv.comp contDiff_reflectX) (isCorner32Bounded_iff_comp_reflectX.mp hbd))⟩

/-- Sharp `O(N^{-(k+1)})` `ε₁`-energy Lagrange interpolation error for `E₃₃`
  (via `reflectY` and `reflectX`). -/
theorem exists_e33_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E33 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E33 →
      IsCorner33Bounded E33 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E33 q - T.lagrangeInterp k E33 q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ ((bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).2.trans (bakhvalov_interp_reflectX hmesh.four_dvd
      hmesh.N_pos hk (isRegular_bakhvalovMesh hmesh) _).2).trans_le
    (h (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).swap_mu
      ((hv.comp contDiff_reflectY).comp contDiff_reflectX)
      (isCorner33Bounded_iff_comp_reflectY_reflectX.mp hbd))⟩

/-- Sharp `O(N^{-(k+1)})` `ε₁`-energy Lagrange interpolation error for `E₃₄` (via `reflectY`). -/
theorem exists_e34_energy_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E34 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E34 →
      IsCorner34Bounded E34 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ E34 q - T.lagrangeInterp k E34 q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_energy_interp_error k tau p delta bStar lam beta C_u hk htau hp0
    hdelta hlam hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).2.trans_le (h (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh)
      (hv.comp contDiff_reflectY) (isCorner34Bounded_iff_comp_reflectY.mp hbd))⟩

/-- **Lemma 8** (`arXiv:2011.12718v1`, `\label{eq:Interpolation-E-2}`): sharp `O(N^{-(k+1)})`
  `ε₁`-energy-norm Lagrange interpolation bounds for all four corner layer components
  `E₃₁, E₃₂, E₃₃, E₃₄`, paired with `‖P Eⱼ‖_E ≤ C N^{-τ - 1/2}` and
  `‖Θ Eⱼ‖_E ≤ C ε₁^{1/4} N^{-τ}` for `j ∈ {32, 33}`. -/
theorem lemma8_corner_layer_energy (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      energyNorm ε₁ (fun q ↦ d.E31 q - T.lagrangeInterp k d.E31 q) ≤
          C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
        energyNorm ε₁ (fun q ↦ d.E32 q - T.lagrangeInterp k d.E32 q) ≤
          C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
        energyNorm ε₁ (fun q ↦ d.E33 q - T.lagrangeInterp k d.E33 q) ≤
          C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
        energyNorm ε₁ (fun q ↦ d.E34 q - T.lagrangeInterp k d.E34 q) ≤
          C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
        energyNorm ε₁ (projP T k d.E32) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
        energyNorm ε₁ (projP T k d.E33) ≤ C * (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) ∧
        energyNorm ε₁ (projTheta T k d.E32) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) ∧
        energyNorm ε₁ (projTheta T k d.E33) ≤ C * ε₁ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-tau) := by
  by_cases hp1 : p < 1
  · obtain ⟨C31, hC31, h31⟩ := exists_e31_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C32, _, h32⟩ := exists_e32_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C33, _, h33⟩ := exists_e33_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨C34, _, h34⟩ := exists_e34_energy_interp_error k tau p delta bStar lam beta C_u
      hk htau hp0 hdelta hlam hlb hbeta hCu
    obtain ⟨CP2, _, hP2⟩ := exists_projP_e32_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    obtain ⟨CP3, _, hP3⟩ := exists_projP_e33_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    obtain ⟨CT2, _, hT2⟩ := exists_projTheta_e32_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    obtain ⟨CT3, _, hT3⟩ := exists_projTheta_e33_energy_bound k tau p delta bStar lam beta C_u
      hk htau hp0 hp1 hdelta hlam hlb hbeta hCu
    let C := C31 + C32 + C33 + C34 + CP2 + CP3 + CT2 + CT3
    refine ⟨C, by positivity, fun {N ε₁ ε₂ d} hε₂ hmesh hsm hbd ↦ ?_⟩
    rcases hsm with ⟨_, _, _, _, _, hs31, hs32, hs33, hs34⟩
    rw [NineTermDecomp.hasComponentBounds_iff] at hbd
    rcases hbd with ⟨_, _, _, _, _, hb31, hb32, hb33, hb34⟩
    have hε₁ := hmesh.eps1_pos
    have hR0 : 0 ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hP0 : 0 ≤ (N : ℝ) ^ (-tau - (1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hT0 : 0 ≤ (N : ℝ) ^ (-tau) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hε14 : 0 ≤ ε₁ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε₁.le _
    exact ⟨(h31 hε₂ hmesh hs31 hb31).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h32 hε₂ hmesh hs32 hb32).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h33 hε₂ hmesh hs33 hb33).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (h34 hε₂ hmesh hs34 hb34).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR0),
      (hP2 hε₂ hmesh hs32 hb32).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hP0),
      (hP3 hε₂ hmesh hs33 hb33).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hP0),
      (hT2 hε₂ hmesh hs32 hb32).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε14) hT0),
      (hT3 hε₂ hmesh hs33 hb33).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε14) hT0)⟩
  · exact ⟨1, zero_lt_one, fun _ hmesh _ _ ↦ False.elim (hp1 hmesh.p_lt_one)⟩

end CornerLayerEnergy

end Papers.arxiv_2011_12718
end
