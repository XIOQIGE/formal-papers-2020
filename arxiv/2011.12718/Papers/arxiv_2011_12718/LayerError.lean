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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth-Component and Layer `L^2` Interpolation Errors (`arXiv:2011.12718v1`, §4)

Establishes Lagrange interpolation error bounds on the Bakhvalov-type mesh for the smooth
solution component `S` (in `L^2`, `H^1`, directional `∂_x`, and `ε₁`-energy norms) together with
**Lemma 6** (`\label{eq:Interpolation-L2}`), proving uniform `O(N^{-(k+1)})` `L^2` interpolation
error across all eight boundary and corner layer components `E₁₀, E₁₁, E₂₀, E₂₁, E₃₁, E₃₂, E₃₃,
E₃₄`.

## Main declarations
- Smooth component `S`: `exists_regular_l2_interp_error`, `exists_regular_h1_interp_error`,
  `exists_regular_dx_interp_error`, `exists_regular_energy_interp_error`.
- Symmetric-mesh layer `L^2` bounds: `symm_e10_l2_interp_error`, `symm_e20_l2_interp_error`,
  `symm_e31_l2_interp_error`.
- Componentwise & combined Lemma 6: `exists_e10_l2_interp_error`, `exists_e11_l2_interp_error`,
  `exists_e20_l2_interp_error`, `exists_e21_l2_interp_error`, `exists_e31_l2_interp_error`,
  `exists_e32_l2_interp_error`, `exists_e33_l2_interp_error`, `exists_e34_l2_interp_error`,
  `lemma6_layer_l2_interp_error`.

## Source correspondence
- `V6-11-20.tex`: §4 (smooth-component bounds on line 1753 and
  Lemma 6 `\label{eq:Interpolation-L2}`, lines 756–860) and §5 (`\eqref{eq:III}`).

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set
open scoped ContDiff

/-! ### 1. Regular Component (`S`) Interpolation Errors -/

section RegularComponentError

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for the regular component `S`. -/
theorem exists_regular_l2_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {S : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S → IsSmoothBounded S k C_u →
      l2Norm (fun q ↦ S q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k S q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haL2 := apelL2Const_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let B0 := Real.sqrt (apelL2Const k * (k + 2 : ℝ)) * H ^ (2 * (k + 1)) * (C_u + 1)
  refine ⟨2 * B0, by positivity, fun {N mu0Val mu1Val ε₁ S} hmesh hS_reg hS_bd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
  have hT := isRegular_bakhvalovMesh hmesh; have hN := hmesh.N_pos
  refine (l2Norm_interp_err_le_of_cellWeight (B := B0 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) hT hk
    hS_reg (by positivity) fun i hi j hj ↦ ?_).trans_eq (by ring)
  rcases symm_step_le (SymmMeshParams.of_bakhvalov hmesh) hi hj with ⟨hH1, hhx, hhy⟩
  have hcel := cell_l2_apel_sep hT hk hN hi hj hS_reg (C_u := C_u) (Ax := 1) (Ay := 1) (Mx := 1)
    (My := 1) (Kx := H ^ (2 * (k + 1))) (Ky := H ^ (2 * (k + 1))) (by positivity)
    (fun q hq a b hab ↦ by simpa using hS_bd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab)
    (fun l hl ↦ by
      simpa [one_pow] using step_pow_le_rpow_neg_sq l (k + 1) (hT.hx_pos hi).le hhx hH1 hl)
    (fun r hr ↦ by
      simpa [one_pow] using step_pow_le_rpow_neg_sq r (k + 1) (hT.hy_pos hj).le hhy hH1 hr)
  have hKB : apelL2Const k * (k + 2 : ℝ) * H ^ (2 * (k + 1)) * H ^ (2 * (k + 1)) * C_u ^ 2 ≤
      B0 ^ 2 := by
    dsimp [B0]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      mul_assoc (apelL2Const k * (k + 2 : ℝ)), ← pow_add, ← pow_mul,
      show 2 * (k + 1) + 2 * (k + 1) = 2 * (k + 1) * 2 by omega]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCu (by linarith) 2) (by positivity)
  exact hcel.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hKB (sq_nonneg _))
    (hx_hy_le_cellWeight hT hi hj) (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le)
    (by positivity)).trans_eq (by ring))

/-- Full `H^1` seminorm Lagrange interpolation error `O(N^{-k})` for the regular part `S`. -/
theorem exists_regular_h1_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {S : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S → IsSmoothBounded S k C_u →
      Real.sqrt (h1SeminormSq
          (fun q ↦ S q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k S q)) ≤
        C * (N : ℝ) ^ (-(k : ℝ)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haH1 := apelH1Const_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let C := Real.sqrt (8 * apelH1Const k * (k + 1 : ℝ)) * H ^ (2 * k) * (C_u + 1)
  refine ⟨C, by positivity, fun {N mu0Val mu1Val ε₁ S} hmesh hS_reg hS_bd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta mu0Val mu1Val ε₁
  have hT := isRegular_bakhvalovMesh hmesh; have hN := hmesh.N_pos
  have hcell : ∀ i < T.N, ∀ j < T.N,
      l2NormSqOn (T.rect i j) (partialDerivX (fun q ↦ S q - T.lagrangeInterp k S q)) ≤
        (apelH1Const k * (k + 1 : ℝ) * H ^ (4 * k) * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2) *
          cellWeight T i j ∧
      l2NormSqOn (T.rect i j) (partialDerivY (fun q ↦ S q - T.lagrangeInterp k S q)) ≤
        (apelH1Const k * (k + 1 : ℝ) * H ^ (4 * k) * C_u ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2) *
          cellWeight T i j := fun i hi j hj ↦ by
    rcases symm_step_le (SymmMeshParams.of_bakhvalov hmesh) hi hj with ⟨hH1, hhx, hhy⟩
    have hx_f : ∀ m : ℕ, ∀ l ≤ k, (T.hx i) ^ (2 * l) * T.hx i * ((1 : ℝ) ^ m * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(l : ℝ))) ^ 2 * T.hx i := fun _ l hl ↦ by
      simpa [one_pow] using mul_le_mul_of_nonneg_right
        (step_pow_le_rpow_neg_sq l k (hT.hx_pos hi).le hhx hH1 hl) (hT.hx_pos hi).le
    have hy_f : ∀ m : ℕ, ∀ r ≤ k, (T.hy j) ^ (2 * r) * T.hy j * ((1 : ℝ) ^ m * 1) ^ 2 ≤
        H ^ (2 * k) * ((N : ℝ) ^ (-(r : ℝ))) ^ 2 * T.hy j := fun _ r hr ↦ by
      simpa [one_pow] using mul_le_mul_of_nonneg_right
        (step_pow_le_rpow_neg_sq r k (hT.hy_pos hj).le hhy hH1 hr) (hT.hy_pos hj).le
    rcases cell_h1_apel_sep hT hk hN hi hj hS_reg (C_u := C_u) (Ax := 1) (Ay := 1) (Mx := 1)
      (My := 1) (Kx0 := H ^ (2 * k)) (Kx1 := H ^ (2 * k)) (Ky0 := H ^ (2 * k)) (Ky1 := H ^ (2 * k))
      (wx := T.hx i) (wy := T.hy j) (by positivity) (by positivity) (hT.hx_pos hi).le
      (fun q hq a b hab ↦ by simpa using hS_bd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab)
      (fun l hl ↦ hx_f l l hl) (fun l hl ↦ hx_f (l + 1) l hl)
      (fun r hr ↦ hy_f r r hr) (fun r hr ↦ hy_f (r + 1) r hr) with ⟨hdx, hdy⟩
    have hH4 : H ^ (2 * k) * H ^ (2 * k) = H ^ (4 * k) := by
      rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
    have hK0 : 0 ≤ apelH1Const k * (k + 1 : ℝ) * H ^ (4 * k) * C_u ^ 2 *
        ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := by positivity
    exact ⟨(hdx.trans_eq (by rw [mul_assoc (apelH1Const k * (k + 1 : ℝ)), hH4])).trans
        (mul_le_mul_of_nonneg_left (hx_hy_le_cellWeight hT hi hj) hK0),
      (hdy.trans_eq (by rw [mul_assoc (apelH1Const k * (k + 1 : ℝ)), hH4])).trans
        (mul_le_mul_of_nonneg_left (hx_hy_le_cellWeight hT hi hj) hK0)⟩
  rcases h1_interp_err_sq_le_of_cellWeight hT hk hS_reg
    (fun i hi j hj ↦ (hcell i hi j hj).1) (fun i hi j hj ↦ (hcell i hi j hj).2) with ⟨hdx, hdy⟩
  have hKC : 8 * (apelH1Const k * (k + 1 : ℝ) * H ^ (4 * k) * C_u ^ 2) ≤ C ^ 2 := by
    dsimp [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      show 2 * k * 2 = 4 * k by omega]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCu (by linarith : C_u ≤ C_u + 1) 2)
      (by positivity : 0 ≤ 8 * apelH1Const k * (k + 1 : ℝ) * H ^ (4 * k))]
  have hh1 : h1SeminormSq (fun q ↦ S q - T.lagrangeInterp k S q) ≤
      (C * (N : ℝ) ^ (-(k : ℝ))) ^ 2 := by
    rw [h1SeminormSq_def, h1SeminormSqOn_def, ← l2NormSq_def, ← l2NormSq_def, mul_pow]
    nlinarith [sq_nonneg ((N : ℝ) ^ (-(k : ℝ)))]
  exact (Real.sqrt_le_sqrt hh1).trans_eq (Real.sqrt_sq (by positivity))

/-- Horizontal `H^1` (`∂_x`) Lagrange interpolation error `O(N^{-k})` for the regular part `S`. -/
theorem exists_regular_dx_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {S : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S → IsSmoothBounded S k C_u →
      l2Norm (partialDerivX
          (fun q ↦ S q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k S q)) ≤
        C * (N : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC, hh1⟩ := exists_regular_h1_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  refine ⟨C, hC, fun hmesh hS_reg hS_bd ↦ ?_⟩; rw [l2Norm_def, l2NormOn_def]
  refine (Real.sqrt_le_sqrt ?_).trans (hh1 hmesh hS_reg hS_bd)
  rw [h1SeminormSq_def, h1SeminormSqOn_def]; exact le_add_of_nonneg_right (l2NormSqOn_nonneg _ _)

/-- Energy-norm Lagrange interpolation error for the regular component `S`. -/
theorem exists_regular_energy_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ ε₂ : ℝ} {S : ℝ × ℝ → ℝ},
      0 ≤ ε₂ → IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S → IsSmoothBounded S k C_u →
      energyNorm ε₁ (fun q ↦
          S q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k S q) ≤
        C * ((ε₁ ^ (1 / 2 : ℝ) + ε₂) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(k : ℝ)) +
          (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨C₀, _, hl2⟩ := exists_regular_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  obtain ⟨C₁, _, hh1⟩ := exists_regular_h1_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  refine ⟨Real.sqrt (C₁ ^ 2) + Real.sqrt (C₀ ^ 2) + 1, by positivity,
    fun {N mu0Val mu1Val ε₁ ε₂ S} hε₂ hmesh hS_reg hS_bd ↦ ?_⟩
  let e := fun q ↦ S q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k S q
  have hε1 := hmesh.eps1_pos
  have heps_le : ε₁ ≤ ε₁ ^ (1 / 2 : ℝ) + ε₂ := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [hmesh.sqrt_eps1_le, Real.mul_self_sqrt hε1.le, Real.sqrt_nonneg ε₁]
  have hl2_sq : l2NormSq e ≤ C₀ ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 := by
    rw [l2NormSq_def, ← sq_l2NormOn, ← l2Norm_def, ← mul_pow]
    exact pow_le_pow_left₀ (l2NormOn_nonneg _ _) (hl2 hmesh hS_reg hS_bd) 2
  have hh1_sq : h1SeminormSq e ≤ C₁ ^ 2 * ((N : ℝ) ^ (-(k : ℝ))) ^ 2 := by
    rw [h1SeminormSq_def, ← sq_h1SeminormOn, h1SeminormOn_def, ← h1SeminormSq_def, ← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hh1 hmesh hS_reg hS_bd) 2
  refine energyNorm_le_of_sq_bounds hε1.le hε₂ (sq_nonneg C₁) (sq_nonneg C₀) ?_
  rw [energyNormSq_def, energyNormSqOn_def, ← h1SeminormSq_def, ← l2NormSq_def]
  linarith [mul_le_mul heps_le hh1_sq (h1SeminormSqOn_nonneg _ _)
    (add_nonneg (Real.rpow_nonneg hε1.le _) hε₂)]

end RegularComponentError

/-! ### 2. Lemma 6 (`\label{eq:Interpolation-L2}`): `L^2` Error for Layer Components -/

section LayerL2Error

/-- Symmetric-mesh `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for a left exponential
  boundary layer. -/
theorem symm_e10_l2_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsExpLeftBounded v k p muA C_u →
      l2Norm (fun q ↦ v q - (bakhvalovMesh N tau p delta muA muB ε₁).lagrangeInterp k v q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haL2 := apelL2Const_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let Gx := (1 + 8 * tau / p) ^ tau; have hGx : 0 < Gx := by dsimp [Gx]; positivity
  let A₁ := Real.sqrt (apelL2Const k * (k + 2 : ℝ)) * Gx * H ^ (k + 1)
  let A₂ := (1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * (5 : ℝ) ^ tau
  let B0 := (A₁ + A₂) * (C_u + 1)
  refine ⟨2 * B0, by positivity, fun {N muA muB ε₁ v} hsymm hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos; have hmA := hsymm.muA_pos
  rcases sq_mul_le_add_sq (a := A₁) (b := A₂) (by positivity) (by positivity) hCu with ⟨hB1, hB2⟩
  refine (l2Norm_interp_err_le_of_cellWeight (B := B0 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) hT hk
    hv (by positivity) fun i hi j hj ↦ ?_).trans_eq (by ring)
  by_cases hi_f : i ≤ N / 4 - 2
  · rcases symm_step_le hsymm hi hj with ⟨hH1, _, hhy⟩
    have hcel := cell_l2_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := muA) (Ay := 1)
      (Mx := Real.exp (-p * muA * T.x i)) (My := 1) (Kx := Gx ^ 2) (Ky := H ^ (2 * (k + 1)))
      (by positivity)
      (fun q hq a b hab ↦ by
        simpa using (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab).trans
          (mul_le_mul_of_nonneg_left (exp_x_mono_on_rect hp0 hmA hq) (by positivity)))
      (fun l hl ↦ fine_x_l2_fac hsymm ((by exact_mod_cast hl : (l : ℝ) ≤ (k + 1 : ℕ)).trans htau)
        hi_f)
      (fun r hr ↦ by
        simpa [one_pow] using step_pow_le_rpow_neg_sq r (k + 1) (hT.hy_pos hj).le hhy hH1 hr)
    have hA1 : apelL2Const k * (k + 2 : ℝ) * Gx ^ 2 * H ^ (2 * (k + 1)) * C_u ^ 2 =
        A₁ ^ 2 * C_u ^ 2 := by
      dsimp [A₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
        mul_comm (k + 1) 2]
    exact hcel.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hA1.trans_le hB1) (sq_nonneg _))
      (hx_hy_le_cellWeight hT hi hj) (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le)
      (by positivity)).trans_eq (by ring))
  · refine (coarse_cell_l2_le (G := (5 : ℝ) ^ tau) hT hk hN htau hCu (by positivity) hi hj
        fun q hq ↦ ?_).trans
      ((by rw [mul_pow] : _ = A₂ ^ 2 * C_u ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 *
        cellWeight T i j).trans_le ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _))
          (cellWeight_nonneg hT hi hj)).trans_eq (by ring)))
    simpa [mul_assoc] using (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0
      (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left ((coarse_exp_x_le hsymm hi hi_f).2 q hq)
        (by positivity))

/-- Symmetric-mesh `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for a bottom parabolic
  boundary layer. -/
theorem symm_e20_l2_interp_error (k : ℕ) (tau p delta beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ → ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsParabolicBottomBounded v k ε₁ delta C_u →
      l2Norm (fun q ↦ v q - (bakhvalovMesh N tau p delta muA muB ε₁).lagrangeInterp k v q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haL2 := apelL2Const_pos k
  let H := 4 * tau / p + 4 * tau / delta + 2; have hH : 0 < H := by dsimp [H]; positivity
  let Gy := (1 + 8 * tau / delta) ^ tau; have hGy : 0 < Gy := by dsimp [Gy]; positivity
  let Gy_tr := (Real.sqrt beta + 4) ^ tau; have hGy_tr : 0 < Gy_tr := by dsimp [Gy_tr]; positivity
  let A₁ := Real.sqrt (apelL2Const k * (k + 2 : ℝ)) * H ^ (k + 1) * Gy
  let A₂ := (1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * Gy_tr
  let B0 := (A₁ + A₂) * (C_u + 1)
  refine ⟨2 * B0, by positivity, fun {N muA muB ε₁ v} hsymm hε hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos; have hε₁ := hsymm.eps1_pos
  rcases sq_mul_le_add_sq (a := A₁) (b := A₂) (by positivity) (by positivity) hCu with ⟨hB1, hB2⟩
  refine (l2Norm_interp_err_le_of_cellWeight (B := B0 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) hT hk
    hv (by positivity) fun i hi j hj ↦ ?_).trans_eq (by ring)
  by_cases hj_f : j ≤ N / 4 - 2
  · rcases symm_step_le hsymm hi hj with ⟨hH1, hhx, _⟩
    have hcel := cell_l2_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := 1)
      (Ay := (Real.sqrt ε₁)⁻¹) (Mx := 1) (My := Real.exp (-delta * T.y j / Real.sqrt ε₁))
      (Kx := H ^ (2 * (k + 1))) (Ky := Gy ^ 2) (by positivity)
      (fun q hq a b hab ↦ by
        simpa [inv_sqrt_pow_eq_rpow hε₁ b] using
          (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab).trans
            (mul_le_mul_of_nonneg_left (exp_y_mono_on_rect ε₁ hdelta hq) (by positivity)))
      (fun l hl ↦ by
        simpa [one_pow] using step_pow_le_rpow_neg_sq l (k + 1) (hT.hx_pos hi).le hhx hH1 hl)
      (fun r hr ↦ fine_y_l2_fac hsymm ((by exact_mod_cast hr : (r : ℝ) ≤ (k + 1 : ℕ)).trans htau)
        hj_f)
    have hA1 : apelL2Const k * (k + 2 : ℝ) * H ^ (2 * (k + 1)) * Gy ^ 2 * C_u ^ 2 =
        A₁ ^ 2 * C_u ^ 2 := by
      dsimp [A₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
        mul_comm (k + 1) 2]
    exact hcel.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hA1.trans_le hB1) (sq_nonneg _))
      (hx_hy_le_cellWeight hT hi hj) (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le)
      (by positivity)).trans_eq (by ring))
  · refine (coarse_cell_l2_le hT hk hN htau hCu hGy_tr.le hi hj fun q hq ↦ ?_).trans
      ((by rw [mul_pow] : _ = A₂ ^ 2 * C_u ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 *
        cellWeight T i j).trans_le ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _))
          (cellWeight_nonneg hT hi hj)).trans_eq (by ring)))
    simpa [mul_assoc] using (hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0
      (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left
        ((coarse_exp_y_le hsymm hbeta hε hj hj_f).2 q hq) (by positivity))

/-- Symmetric-mesh `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for a bottom-left corner
  layer. -/
theorem symm_e31_l2_interp_error (k : ℕ) (tau p delta beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {muA muB ε₁ : ℝ} {v : ℝ × ℝ → ℝ},
      SymmMeshParams N k tau p delta muA muB ε₁ → ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v → IsCorner31Bounded v k p muA ε₁ delta C_u →
      l2Norm (fun q ↦ v q - (bakhvalovMesh N tau p delta muA muB ε₁).lagrangeInterp k v q) ≤
        C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have htau0 : 0 < tau := lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) htau
  have haL2 := apelL2Const_pos k
  let Gx := (1 + 8 * tau / p) ^ tau; have hGx : 0 < Gx := by dsimp [Gx]; positivity
  let Gy := (1 + 8 * tau / delta) ^ tau; have hGy : 0 < Gy := by dsimp [Gy]; positivity
  let G_tr := (5 : ℝ) ^ tau + (Real.sqrt beta + 4) ^ tau
  have hG_tr : 0 < G_tr := by dsimp [G_tr]; positivity
  let A₁ := Real.sqrt (apelL2Const k * (k + 2 : ℝ)) * Gx * Gy
  let A₂ := (1 + (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2) * G_tr
  let B0 := (A₁ + A₂) * (C_u + 1)
  refine ⟨2 * B0, by positivity, fun {N muA muB ε₁ v} hsymm hε hv hbd ↦ ?_⟩
  let T := bakhvalovMesh N tau p delta muA muB ε₁
  have hT : T.IsRegular := hsymm.isRegular; have hN := hsymm.N_pos
  have hε₁ := hsymm.eps1_pos; have hmA := hsymm.muA_pos
  rcases sq_mul_le_add_sq (a := A₁) (b := A₂) (by positivity) (by positivity) hCu with ⟨hB1, hB2⟩
  refine (l2Norm_interp_err_le_of_cellWeight (B := B0 * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) hT hk
    hv (by positivity) fun i hi j hj ↦ ?_).trans_eq (by ring)
  by_cases hff : i ≤ N / 4 - 2 ∧ j ≤ N / 4 - 2
  · have hcel := cell_l2_apel_sep hT hk hN hi hj hv (C_u := C_u) (Ax := muA)
      (Ay := (Real.sqrt ε₁)⁻¹) (Mx := Real.exp (-p * muA * T.x i))
      (My := Real.exp (-delta * T.y j / Real.sqrt ε₁)) (Kx := Gx ^ 2) (Ky := Gy ^ 2) (by positivity)
      (fun q hq a b hab ↦ by
        have h0 := hbd q (hT.rect_subset_unitSquareClosed hi hj hq) a b hab
        have hxy := mul_le_mul (exp_x_mono_on_rect hp0 hmA hq) (exp_y_mono_on_rect ε₁ hdelta hq)
          (Real.exp_pos _).le (Real.exp_pos _).le
        have h1 : C_u * ε₁ ^ (-(b : ℝ) / 2) * muA ^ a * Real.exp (-p * muA * q.1) *
            Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤
            C_u * ε₁ ^ (-(b : ℝ) / 2) * muA ^ a *
              (Real.exp (-p * muA * T.x i) * Real.exp (-delta * T.y j / Real.sqrt ε₁)) := by
          rw [mul_assoc (C_u * _ * _)]
          exact mul_le_mul_of_nonneg_left hxy (by positivity)
        exact (h0.trans h1).trans_eq (by rw [inv_sqrt_pow_eq_rpow hε₁ b]; ring))
      (fun l hl ↦ fine_x_l2_fac hsymm ((by exact_mod_cast hl : (l : ℝ) ≤ (k + 1 : ℕ)).trans htau)
        hff.1)
      (fun r hr ↦ fine_y_l2_fac hsymm ((by exact_mod_cast hr : (r : ℝ) ≤ (k + 1 : ℕ)).trans htau)
        hff.2)
    have hA1 : apelL2Const k * (k + 2 : ℝ) * Gx ^ 2 * Gy ^ 2 * C_u ^ 2 = A₁ ^ 2 * C_u ^ 2 := by
      dsimp [A₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hcel.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hA1.trans_le hB1) (sq_nonneg _))
      (hx_hy_le_cellWeight hT hi hj) (mul_nonneg (hT.hx_pos hi).le (hT.hy_pos hj).le)
      (by positivity)).trans_eq (by ring))
  · refine (coarse_cell_l2_le hT hk hN htau hCu hG_tr.le hi hj fun q hq ↦ ?_).trans
      ((by rw [mul_pow] : _ = A₂ ^ 2 * C_u ^ 2 * ((N : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) ^ 2 *
        cellWeight T i j).trans_le ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _))
          (cellWeight_nonneg hT hi hj)).trans_eq (by ring)))
    have h0 : |v q| ≤ C_u * (Real.exp (-p * muA * q.1) *
        Real.exp (-delta * q.2 / Real.sqrt ε₁)) := by
      simpa [mul_assoc] using hbd q (hT.rect_subset_unitSquareClosed hi hj hq) 0 0 (Nat.zero_le _)
    rcases rect_exp_le_one hT hi hj ε₁ hp0.le hmA.le hdelta.le hq with ⟨hex1, hey1⟩
    have hNr : 0 ≤ (N : ℝ) ^ (-tau) := Real.rpow_nonneg (Nat.cast_nonneg N) (-tau)
    have hprod : Real.exp (-p * muA * q.1) * Real.exp (-delta * q.2 / Real.sqrt ε₁) ≤
        G_tr * (N : ℝ) ^ (-tau) := by
      by_cases hi_c : ¬ i ≤ N / 4 - 2
      · exact (mul_le_of_le_one_right (Real.exp_pos _).le hey1).trans
          (((coarse_exp_x_le hsymm hi hi_c).2 q hq).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hNr))
      · have hj_c : ¬ j ≤ N / 4 - 2 := fun hj_f ↦ hff ⟨not_not.mp hi_c, hj_f⟩
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hex1).trans
          (((coarse_exp_y_le hsymm hbeta hε hj hj_c).2 q hq).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hNr))
    exact h0.trans ((mul_le_mul_of_nonneg_left hprod hCu).trans_eq (by ring))

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₁₀`. -/
theorem exists_e10_l2_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {E10 : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E10 → IsExpLeftBounded E10 k p mu0Val C_u →
      l2Norm (fun q ↦ E10 q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k
        E10 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e10_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  ⟨C, hC, fun hmesh hv hbd ↦ h (SymmMeshParams.of_bakhvalov hmesh) hv hbd⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₁₁` (via `reflectX`). -/
theorem exists_e11_l2_interp_error (k : ℕ) (tau p delta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p)
    (hdelta : 0 < delta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {mu0Val mu1Val ε₁ : ℝ} {E11 : ℝ × ℝ → ℝ},
      IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E11 → IsExpRightBounded E11 k p mu1Val C_u →
      l2Norm (fun q ↦ E11 q - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).lagrangeInterp k
        E11 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e10_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  ⟨C, hC, fun hmesh hv hbd ↦ (bakhvalov_interp_reflectX hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).1.trans_le (h (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (hv.comp contDiff_reflectX) (isExpRightBounded_iff_comp_reflectX.mp hbd))⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₂₀`. -/
theorem exists_e20_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E20 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E20 → IsParabolicBottomBounded E20 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E20 q - T.lagrangeInterp k E20 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e20_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ h (SymmMeshParams.of_bakhvalov hmesh)
    (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le hv hbd⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₂₁` (via `reflectY`). -/
theorem exists_e21_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E21 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E21 → IsParabolicTopBounded E21 k ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E21 q - T.lagrangeInterp k E21 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e20_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).1.trans_le (h (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le (hv.comp contDiff_reflectY)
      (isParabolicTopBounded_iff_comp_reflectY.mp hbd))⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₃₁`. -/
theorem exists_e31_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E31 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E31 →
      IsCorner31Bounded E31 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E31 q - T.lagrangeInterp k E31 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ h (SymmMeshParams.of_bakhvalov hmesh)
    (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le hv hbd⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₃₂` (via `reflectX`). -/
theorem exists_e32_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E32 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E32 →
      IsCorner32Bounded E32 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E32 q - T.lagrangeInterp k E32 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectX hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).1.trans_le (h (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le (hv.comp contDiff_reflectX)
      (isCorner32Bounded_iff_comp_reflectX.mp hbd))⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₃₃` (via `reflectY` and `reflectX`). -/
theorem exists_e33_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E33 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E33 →
      IsCorner33Bounded E33 k p (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E33 q - T.lagrangeInterp k E33 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ ((bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).1.trans (bakhvalov_interp_reflectX hmesh.four_dvd
      hmesh.N_pos hk (isRegular_bakhvalovMesh hmesh) _).1).trans_le
    (h (SymmMeshParams.of_bakhvalov hmesh).swap_mu
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le
      ((hv.comp contDiff_reflectY).comp contDiff_reflectX)
      (isCorner33Bounded_iff_comp_reflectY_reflectX.mp hbd))⟩

/-- `L^2` Lagrange interpolation error `O(N^{-(k+1)})` for `E₃₄` (via `reflectY`). -/
theorem exists_e34_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {E34 : ℝ × ℝ → ℝ}, 0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) E34 →
      IsCorner34Bounded E34 k p (mu0 bStar beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ E34 q - T.lagrangeInterp k E34 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  let ⟨C, hC, h⟩ := symm_e31_l2_interp_error k tau p delta beta C_u hk htau hp0 hdelta hbeta hCu
  ⟨C, hC, fun hε₂ hmesh hv hbd ↦ (bakhvalov_interp_reflectY hmesh.four_dvd hmesh.N_pos hk
    (isRegular_bakhvalovMesh hmesh) _).1.trans_le (h (SymmMeshParams.of_bakhvalov hmesh)
      (SymmScaling.of_bakhvalov hlam hlb hbeta hε₂ hmesh).eps1_le (hv.comp contDiff_reflectY)
      (isCorner34Bounded_iff_comp_reflectY.mp hbd))⟩

/-- **Lemma 6** (`arXiv:2011.12718v1`, `\label{eq:Interpolation-L2}`): uniform `O(N^{-(k+1)})`
  `L^2` Lagrange interpolation error across all eight boundary and corner layer components. -/
theorem lemma6_layer_l2_interp_error (k : ℕ) (tau p delta bStar lam beta C_u : ℝ)
    (hk : 1 ≤ k) (htau : ((k + 1 : ℕ) : ℝ) ≤ tau) (hp0 : 0 < p) (hdelta : 0 < delta)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) (hCu : 0 ≤ C_u) :
    ∃ C > 0, ∀ {N : ℕ} {ε₁ ε₂ : ℝ} {d : NineTermDecomp},
      0 < ε₂ →
      IsBakhvalovMeshParams N k tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ →
      d.SmoothComponents k →
      d.HasComponentBounds k p (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C_u →
      let T := bakhvalovMesh N tau p delta (mu0 bStar beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁
      l2Norm (fun q ↦ d.E10 q - T.lagrangeInterp k d.E10 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E11 q - T.lagrangeInterp k d.E11 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E20 q - T.lagrangeInterp k d.E20 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E21 q - T.lagrangeInterp k d.E21 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E31 q - T.lagrangeInterp k d.E31 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E32 q - T.lagrangeInterp k d.E32 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E33 q - T.lagrangeInterp k d.E33 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ∧
      l2Norm (fun q ↦ d.E34 q - T.lagrangeInterp k d.E34 q) ≤ C * (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  by
  obtain ⟨C10, hC10, h10⟩ := exists_e10_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  obtain ⟨C11, hC11, h11⟩ := exists_e11_l2_interp_error k tau p delta C_u hk htau hp0 hdelta hCu
  obtain ⟨C20, hC20, h20⟩ := exists_e20_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C21, hC21, h21⟩ := exists_e21_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C31, hC31, h31⟩ := exists_e31_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C32, hC32, h32⟩ := exists_e32_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C33, hC33, h33⟩ := exists_e33_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  obtain ⟨C34, hC34, h34⟩ := exists_e34_l2_interp_error k tau p delta bStar lam beta C_u hk htau
    hp0 hdelta hlam hlb hbeta hCu
  let C := C10 + C11 + C20 + C21 + C31 + C32 + C33 + C34
  refine ⟨C, by positivity, fun {N ε₁ ε₂ d} hε₂ hmesh hsm hbd ↦ ?_⟩
  rcases hsm with ⟨_, hs10, hs11, hs20, hs21, hs31, hs32, hs33, hs34⟩
  rw [NineTermDecomp.hasComponentBounds_iff] at hbd
  rcases hbd with ⟨_, hb10, hb11, hb20, hb21, hb31, hb32, hb33, hb34⟩
  have hr : 0 ≤ (N : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact ⟨(h10 hmesh hs10 hb10).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h11 hmesh hs11 hb11).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h20 hε₂ hmesh hs20 hb20).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h21 hε₂ hmesh hs21 hb21).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h31 hε₂ hmesh hs31 hb31).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h32 hε₂ hmesh hs32 hb32).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h33 hε₂ hmesh hs33 hb33).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr),
    (h34 hε₂ hmesh hs34 hb34).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr)⟩

end LayerL2Error

end Papers.arxiv_2011_12718
end
