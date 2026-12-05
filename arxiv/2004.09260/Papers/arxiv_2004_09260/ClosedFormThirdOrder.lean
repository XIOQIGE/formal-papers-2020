module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2004_09260.FourierModes
public import Papers.arxiv_2004_09260.ThirdOrderExpansion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Form Third-Order Wobbling Formula (`arXiv:2004.09260v3`)

This module formalizes Section 5.5 (Proposition 5.6 and supporting complex-derivative and
idealised-tilt bounds, `wobbly28.tex`, lines 890–936 and 958) of Antoine Gournay, *Balancing
non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Gradient and Hessian bounds on the closed unit disc**: exact formulas for `gradC` and
   `‖fderiv ℝ (fderiv ℝ ·)‖` for `z ↦ Re(a z^j)` and `z ↦ (1/2)(‖z‖² - 1) Re(b z^{2k})`, giving
   `‖∇h‖ ≤ ‖b‖` and `‖D²h‖ ≤ (4k + 1)‖b‖` on `Metric.closedBall (0 : ℂ) 1`.
2. **Idealised tilt of monomial terrains**: explicit formula for
   `T.idealTilt (fun z ↦ (a * z ^ j).re) θ` and linearity of `T.idealTilt`.
3. **Proposition 5.6 (`RigidTable.thirdOrderWobble_cexBaseTerrain`,
   `RigidTable.thirdOrderWobble_plus_cancel_ge`)**: for a degenerate mode `k ≥ 2` and
   `g₁(z) = Re(z^k) + (1/2)(‖z‖² - 1) Re(b z^{2k})`, exact formulas for `F_0^{(1)} ≡ 0`,
   `q_0(θ)`, and the Fourier decomposition of `w_3(θ)` into `κ(b), A_k, W_{2k}, W_{3k}, W_{4k}`,
   together with cancellation by `g₃(z) = Re(∑_{j ∈ {2k, 3k, 4k}} a_j z^j)`.

## Main declarations

* `Papers.arxiv_2004_09260.contDiff_re_mul_pow`, `Papers.arxiv_2004_09260.cexBaseTerrain`
* `Papers.arxiv_2004_09260.RigidTable.tiltCoeffPlus`,
  `Papers.arxiv_2004_09260.RigidTable.tiltCoeffMinus`,
  `Papers.arxiv_2004_09260.RigidTable.idealTilt_re_mul_pow`
* `Papers.arxiv_2004_09260.RigidTable.xiPlus`, `Papers.arxiv_2004_09260.RigidTable.xiMinus`,
  `Papers.arxiv_2004_09260.RigidTable.cexS`, `Papers.arxiv_2004_09260.RigidTable.cexKappa`,
  `Papers.arxiv_2004_09260.RigidTable.cexAk`, `Papers.arxiv_2004_09260.RigidTable.cexW2k`,
  `Papers.arxiv_2004_09260.RigidTable.cexW3k`, `Papers.arxiv_2004_09260.RigidTable.cexW4k`
* `Papers.arxiv_2004_09260.RigidTable.thirdOrderWobble_cexBaseTerrain` (Proposition 5.6)
* `Papers.arxiv_2004_09260.RigidTable.thirdOrderWobble_plus_cancel_ge` (Proposition 5.6)
-/

public section

namespace Papers.arxiv_2004_09260

private theorem rot_pow (θ : ℝ) (n : ℕ) : rot θ ^ n = rot ((n : ℝ) * θ) := by
  rw [rot_eq, rot_eq, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-! ### 1. Complex Gradient and Hessian Bounds on the Closed Unit Disc -/

/-- General second-derivative norm bound from a Fréchet derivative of `gradC g`. -/
theorem norm_fderiv_fderiv_le_of_hasFDerivAt_gradC {g : ℂ → ℝ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hL : HasFDerivAt (gradC g) L z) :
    ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ‖L‖ := by
  have hinner_eq : fderiv ℝ g = fun x ↦ (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (gradC g x) := by
    funext x
    ext w
    exact (inner_gradC g x w).symm
  have hfd2 : HasFDerivAt (fderiv ℝ g) ((innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)).comp L) z := by
    rw [hinner_eq]
    exact (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)).hasFDerivAt.comp z hL
  have hnorm_inner : ‖(innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
    change |inner ℝ v w| ≤ ‖v‖ * ‖w‖
    exact abs_real_inner_le_norm v w
  rw [hfd2.fderiv]
  calc
    ‖(innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)).comp L‖
      ≤ ‖(innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right hnorm_inner (norm_nonneg L)
    _ = ‖L‖ := one_mul _

theorem contDiff_re_mul_pow (a : ℂ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (a * z ^ j).re) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow j))

theorem hasFDerivAt_re_mul_pow (a : ℂ) (j : ℕ) (z : ℂ) :
    HasFDerivAt (fun x : ℂ ↦ (a * x ^ j).re)
      (Complex.reCLM.comp (((j : ℂ) * a * z ^ (j - 1)) • ContinuousLinearMap.id ℝ ℂ)) z := by
  have hpow : HasFDerivAt (fun x : ℂ ↦ x ^ j)
      (((j : ℂ) * z ^ (j - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
    have hd := (hasDerivAt_pow j z).hasFDerivAt.restrictScalars ℝ
    convert hd using 1
    ext w
    simp [smul_eq_mul, mul_comm]
  have hmul : HasFDerivAt (fun x : ℂ ↦ a * x ^ j)
      (((j : ℂ) * a * z ^ (j - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
    convert hpow.const_smul a using 1
    ext w
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  exact Complex.reCLM.hasFDerivAt.comp z hmul

theorem gradC_re_mul_pow (a : ℂ) (j : ℕ) (z : ℂ) :
    gradC (fun x : ℂ ↦ (a * x ^ j).re) z = (j : ℂ) * star a * star z ^ (j - 1) := by
  refine gradC_eq_of_hasFDerivAt (hasFDerivAt_re_mul_pow a j z) fun w ↦ ?_
  rw [complex_inner_eq_re_star_mul]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    Complex.reCLM_apply, smul_eq_mul, star_mul', star_pow, star_star]
  rw [Complex.star_def, Complex.conj_natCast]

theorem norm_gradC_re_mul_pow (a : ℂ) (j : ℕ) (z : ℂ) :
    ‖gradC (fun x : ℂ ↦ (a * x ^ j).re) z‖ = (j : ℝ) * ‖a‖ * ‖z‖ ^ (j - 1) := by
  rw [gradC_re_mul_pow, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.star_def, Complex.norm_conj, Complex.norm_conj]

theorem norm_gradC_re_mul_pow_le (a : ℂ) (j : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖gradC (fun x : ℂ ↦ (a * x ^ j).re) z‖ ≤ (j : ℝ) * ‖a‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_gradC_re_mul_pow]
  have hpow : ‖z‖ ^ (j - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  calc
    (j : ℝ) * ‖a‖ * ‖z‖ ^ (j - 1) ≤ (j : ℝ) * ‖a‖ * 1 := by gcongr
    _ = (j : ℝ) * ‖a‖ := mul_one _

theorem hasFDerivAt_gradC_re_mul_pow (a : ℂ) (j : ℕ) (z : ℂ) :
    HasFDerivAt (gradC (fun x : ℂ ↦ (a * x ^ j).re))
      (((j : ℂ) * ((j - 1 : ℕ) : ℂ) * star a * star z ^ (j - 2)) •
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
  have heq : gradC (fun x : ℂ ↦ (a * x ^ j).re) =
      fun x : ℂ ↦ ((j : ℂ) * star a) * (star x) ^ (j - 1) := by
    funext x; rw [gradC_re_mul_pow]
  rw [heq]
  have hst : HasFDerivAt (fun x : ℂ ↦ star x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have hpow : HasFDerivAt (fun u : ℂ ↦ u ^ (j - 1))
      ((((j - 1 : ℕ) : ℂ) * star z ^ (j - 2)) • ContinuousLinearMap.id ℝ ℂ) (star z) := by
    have hd := (hasDerivAt_pow (j - 1) (star z)).hasFDerivAt.restrictScalars ℝ
    convert hd using 1
    ext w
    simp [smul_eq_mul, mul_comm, Nat.sub_sub]
  have hcomp := (hpow.comp z hst).const_smul ((j : ℂ) * star a)
  convert hcomp using 1
  · funext x; rfl
  · ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    ring

theorem norm_fderiv_fderiv_re_mul_pow_le (a : ℂ) (j : ℕ) (z : ℂ) :
    ‖fderiv ℝ (fderiv ℝ (fun x : ℂ ↦ (a * x ^ j).re)) z‖ ≤
      (j : ℝ) * ((j - 1 : ℕ) : ℝ) * ‖a‖ * ‖z‖ ^ (j - 2) := by
  have h1 := norm_fderiv_fderiv_le_of_hasFDerivAt_gradC (hasFDerivAt_gradC_re_mul_pow a j z)
  refine h1.trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have hcw : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ) w‖ = ‖w‖ := by
    change ‖(starRingEnd ℂ) w‖ = ‖w‖; exact Complex.norm_conj w
  rw [hcw, Complex.star_def, Complex.norm_conj, Complex.norm_conj]

/-- Radial-weighted perturbation `h(z) = (1/2) * (‖z‖² - 1) * Re(b * z^(2k))` (`§5.5`, line 897). -/
@[expose]
noncomputable def radialPerturb (k : ℕ) (b : ℂ) (z : ℂ) : ℝ :=
  (1 / 2) * (‖z‖ ^ 2 - 1) * (b * z ^ (2 * k)).re

/-- Base terrain `g₁(z) = Re(z^k) + (1/2) * (‖z‖² - 1) * Re(b * z^(2k))` of Proposition 5.6
(`wobbly28.tex`, line 897). -/
@[expose]
noncomputable def cexBaseTerrain (k : ℕ) (b : ℂ) (z : ℂ) : ℝ :=
  (z ^ k).re + radialPerturb k b z

theorem contDiff_radialPerturb (k : ℕ) (b : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPerturb k b) := by
  have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ inner ℝ z z := by
      funext z; exact (real_inner_self_eq_norm_sq z).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  exact (contDiff_const.mul (hnsq.sub contDiff_const)).mul (contDiff_re_mul_pow b (2 * k))

theorem contDiff_cexBaseTerrain (k : ℕ) (b : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (cexBaseTerrain k b) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (z ^ k).re) := by
    simpa using contDiff_re_mul_pow 1 k
  exact h1.add (contDiff_radialPerturb k b)

theorem hasFDerivAt_half_norm_sq_sub_one (z : ℂ) :
    HasFDerivAt (fun x : ℂ ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)) (innerSL ℝ z) z := by
  have hnsq : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have heq : (fun x : ℂ ↦ ‖x‖ ^ 2) = fun x : ℂ ↦ inner ℝ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    have hid : HasFDerivAt (fun x : ℂ ↦ x) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
    have h := hid.inner ℝ hid
    convert h using 1
    ext w
    simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      real_inner_comm w z]
    ring
  have h := (hnsq.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
  convert h using 1
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem gradC_radialPerturb (k : ℕ) (b : ℂ) (z : ℂ) :
    gradC (radialPerturb k b) z =
      (b * z ^ (2 * k)).re • z +
        ((1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) • (((2 * k : ℕ) : ℂ) * star b * star z ^ (2 * k - 1)) := by
  have hu := hasFDerivAt_half_norm_sq_sub_one z
  have hv := hasFDerivAt_re_mul_pow b (2 * k) z
  have hprod : HasFDerivAt (radialPerturb k b)
      (((1 / 2 : ℝ) * (‖z‖ ^ 2 - 1)) •
          (Complex.reCLM.comp (((2 * k : ℕ) * b * z ^ (2 * k - 1)) •
            ContinuousLinearMap.id ℝ ℂ)) +
        (b * z ^ (2 * k)).re • innerSL ℝ z) z :=
    hu.mul hv
  refine gradC_eq_of_hasFDerivAt hprod fun w ↦ ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.reCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have h2 : inner ℝ (((2 * k : ℕ) : ℂ) * star b * star z ^ (2 * k - 1)) w =
      (((2 * k : ℕ) : ℂ) * b * z ^ (2 * k - 1) * w).re := by
    rw [complex_inner_eq_re_star_mul]
    simp only [star_mul', star_pow, star_star]
    rw [Complex.star_def, Complex.conj_natCast]
  rw [h2]; ring

theorem gradC_cexBaseTerrain (k : ℕ) (b : ℂ) (z : ℂ) :
    gradC (cexBaseTerrain k b) z =
      (k : ℂ) * star z ^ (k - 1) + gradC (radialPerturb k b) z := by
  have h1 : HasFDerivAt (fun x : ℂ ↦ (x ^ k).re)
      (fderiv ℝ (fun x : ℂ ↦ (x ^ k).re) z) z := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ ↦ (x ^ k).re) := by
      simpa using contDiff_re_mul_pow 1 k
    exact (hc.differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (radialPerturb k b) (fderiv ℝ (radialPerturb k b) z) z :=
    ((contDiff_radialPerturb k b).differentiable (by simp) z).hasFDerivAt
  have hsum := h1.add h2
  have hfd : fderiv ℝ (cexBaseTerrain k b) z =
      fderiv ℝ (fun x : ℂ ↦ (x ^ k).re) z + fderiv ℝ (radialPerturb k b) z := hsum.fderiv
  have hg1 : gradC (fun x : ℂ ↦ (x ^ k).re) z = (k : ℂ) * star z ^ (k - 1) := by
    have := gradC_re_mul_pow 1 k z
    simpa using this
  have hre1 : (fderiv ℝ (fun x : ℂ ↦ (x ^ k).re) z) 1 = ((k : ℂ) * star z ^ (k - 1)).re := by
    rw [← hg1]; rfl
  have him1 : (fderiv ℝ (fun x : ℂ ↦ (x ^ k).re) z) Complex.I =
      ((k : ℂ) * star z ^ (k - 1)).im := by
    rw [← hg1]; rfl
  apply Complex.ext
  · simp only [gradC_eq, hfd, add_apply, Complex.add_re, hre1]
  · simp only [gradC_eq, hfd, add_apply, Complex.add_im, him1]

/-- Elementary inequality `(k - (k - 1) t) * t^(k - 1) ≤ 1` for `k ≥ 1` and `t ∈ [0, 1]`. -/
private theorem poly_grad_bound {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * t) * t ^ (k - 1) ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsplit : (((m + 1 : ℕ) : ℝ) - ((m + 1 - 1 : ℕ) : ℝ) * t) * t ^ (m + 1 - 1) =
        (((m : ℝ) - ((m - 1 : ℕ) : ℝ) * t) * t ^ (m - 1)) * t + (1 - t) * t ^ m := by
      have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
      have hcast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      have hpow : t ^ (m - 1) * t = t ^ m := by rw [← pow_succ, hm1]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hcast]
      linear_combination -(((m : ℝ) - ((m : ℝ) - 1) * t) * hpow)
    rw [hsplit]
    have htm : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
    have h1 := mul_le_mul_of_nonneg_right ih ht0
    have h2 := mul_le_mul_of_nonneg_left htm (sub_nonneg.mpr ht1)
    linarith

/-- Elementary inequality `k(2k - 1) t^(k - 1) - (2k² - 5k - 1) t^k ≤ 4k + 1` for `k ≥ 2` and
`t ∈ [0, 1]`. -/
private theorem poly_hess_bound {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((k : ℝ) * (2 * (k : ℝ) - 1)) * t ^ (k - 1) -
        (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) - 1) * t ^ k ≤
      4 * (k : ℝ) + 1 := by
  set A : ℝ := (k : ℝ) * (2 * (k : ℝ) - 1)
  set B : ℝ := 2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) - 1
  have hAB : A - B = 4 * (k : ℝ) + 1 := by simp only [A, B]; ring
  have h1m1 : 1 - t ^ (k - 1) = (1 - t) * ∑ i ∈ Finset.range (k - 1), t ^ i := by
    have := geom_sum_mul_neg t (k - 1)
    linarith
  have h1m2 : 1 - t ^ k = (1 - t) * ∑ i ∈ Finset.range k, t ^ i := by
    have := geom_sum_mul_neg t k
    linarith
  have hsum_split : ∑ i ∈ Finset.range k, t ^ i =
      (∑ i ∈ Finset.range (k - 1), t ^ i) + t ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    conv_lhs => rw [hk1, Finset.sum_range_succ]
  have hsum_ge : ((k - 1 : ℕ) : ℝ) * t ^ (k - 1) ≤ ∑ i ∈ Finset.range (k - 1), t ^ i := by
    calc
      ((k - 1 : ℕ) : ℝ) * t ^ (k - 1)
        = ∑ _i ∈ Finset.range (k - 1), t ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (k - 1), t ^ i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact pow_le_pow_of_le_one ht0 ht1 hi.le
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hdiff : (4 * (k : ℝ) + 1) - (A * t ^ (k - 1) - B * t ^ k) =
      (1 - t) * ((4 * (k : ℝ) + 1) * (∑ i ∈ Finset.range (k - 1), t ^ i) - B * t ^ (k - 1)) := by
    have hrew : (4 * (k : ℝ) + 1) - (A * t ^ (k - 1) - B * t ^ k) =
        A * (1 - t ^ (k - 1)) - B * (1 - t ^ k) := by
      rw [← hAB]; ring
    rw [hrew, h1m1, h1m2, hsum_split, ← hAB]
    ring
  have hinner_nn : 0 ≤ (4 * (k : ℝ) + 1) * (∑ i ∈ Finset.range (k - 1), t ^ i) -
      B * t ^ (k - 1) := by
    have hcoef_nn : 0 ≤ ((k : ℝ) - 1) * (4 * (k : ℝ) + 1) - B := by
      have : ((k : ℝ) - 1) * (4 * (k : ℝ) + 1) - B = 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
        simp only [B]; ring
      rw [this]; positivity
    have hmul : (4 * (k : ℝ) + 1) * (((k : ℝ) - 1) * t ^ (k - 1)) ≤
        (4 * (k : ℝ) + 1) * (∑ i ∈ Finset.range (k - 1), t ^ i) := by
      rw [← hcast]
      exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have htk_nn : 0 ≤ t ^ (k - 1) := pow_nonneg ht0 _
    nlinarith [mul_nonneg hcoef_nn htk_nn]
  have hge : 0 ≤ (4 * (k : ℝ) + 1) - (A * t ^ (k - 1) - B * t ^ k) := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr ht1) hinner_nn
  linarith

/-- Uniform gradient bound `‖∇h(z)‖ ≤ ‖b‖` on the closed unit disc (`wobbly28.tex`, lines 958,
974). -/
theorem norm_gradC_radialPerturb_le {k : ℕ} (hk : 1 ≤ k) (b : ℂ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖gradC (radialPerturb k b) z‖ ≤ ‖b‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  set ρ : ℝ := ‖z‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hρ1 : ρ ≤ 1 := hz
  have h1sub : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  rw [gradC_radialPerturb]
  calc
    ‖(b * z ^ (2 * k)).re • z +
        ((1 / 2 : ℝ) * (ρ ^ 2 - 1)) • (((2 * k : ℕ) : ℂ) * star b * star z ^ (2 * k - 1))‖
      ≤ ‖(b * z ^ (2 * k)).re • z‖ +
          ‖((1 / 2 : ℝ) * (ρ ^ 2 - 1)) •
            (((2 * k : ℕ) : ℂ) * star b * star z ^ (2 * k - 1))‖ := norm_add_le _ _
    _ ≤ (‖b‖ * ρ ^ (2 * k)) * ρ +
          ((1 / 2 : ℝ) * (1 - ρ ^ 2)) * ((2 * k : ℝ) * ‖b‖ * ρ ^ (2 * k - 1)) := by
        have h1 : ‖(b * z ^ (2 * k)).re • z‖ ≤ (‖b‖ * ρ ^ (2 * k)) * ρ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hre : |(b * z ^ (2 * k)).re| ≤ ‖b * z ^ (2 * k)‖ := Complex.abs_re_le_norm _
          rw [norm_mul, norm_pow] at hre
          exact mul_le_mul_of_nonneg_right hre hρ0
        have h2 : ‖((1 / 2 : ℝ) * (ρ ^ 2 - 1)) •
            (((2 * k : ℕ) : ℂ) * star b * star z ^ (2 * k - 1))‖ =
            ((1 / 2 : ℝ) * (1 - ρ ^ 2)) * ((2 * k : ℝ) * ‖b‖ * ρ ^ (2 * k - 1)) := by
          rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
            Complex.star_def, Complex.norm_conj, Complex.norm_conj]
          have habs : |(1 / 2 : ℝ) * (ρ ^ 2 - 1)| = (1 / 2 : ℝ) * (1 - ρ ^ 2) := by
            rw [abs_of_nonpos (by nlinarith)]; ring
          rw [habs]; push_cast; ring
        linarith
    _ = ‖b‖ * (((k : ℝ) - ((k - 1 : ℕ) : ℝ) * ρ ^ 2) * ρ ^ (2 * (k - 1)) * ρ) := by
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
        have hp1 : ρ ^ (2 * k - 1) = ρ ^ (2 * (k - 1)) * ρ := by
          rw [← pow_succ]; congr 1; omega
        have hp2 : ρ ^ (2 * k) * ρ = ρ ^ (2 * (k - 1)) * ρ ^ 2 * ρ := by
          rw [← pow_add, ← pow_succ, ← pow_succ]; congr 1; omega
        rw [mul_assoc ‖b‖, hcast, hp1, hp2]; ring
    _ ≤ ‖b‖ * (1 * 1) := by
        have hpoly := poly_grad_bound hk (sq_nonneg ρ) (by nlinarith)
        rw [← pow_mul] at hpoly
        have hnn : 0 ≤ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * ρ ^ 2) * ρ ^ (2 * (k - 1)) := by
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
          rw [hcast]
          have h1 : 0 ≤ (k : ℝ) - ((k : ℝ) - 1) * ρ ^ 2 := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith
          exact mul_nonneg h1 (pow_nonneg hρ0 _)
        have hprod : (((k : ℝ) - ((k - 1 : ℕ) : ℝ) * ρ ^ 2) * ρ ^ (2 * (k - 1))) * ρ ≤ 1 * 1 :=
          mul_le_mul hpoly hρ1 hρ0 zero_le_one
        exact mul_le_mul_of_nonneg_left hprod (norm_nonneg b)
    _ = ‖b‖ := by ring

/-- Uniform Hessian bound `‖D²h(z)‖ ≤ (4k + 1)‖b‖` on the closed unit disc (`wobbly28.tex`,
lines 958, 974). -/
theorem norm_fderiv_fderiv_radialPerturb_le {k : ℕ} (hk : 2 ≤ k) (b : ℂ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (fderiv ℝ (radialPerturb k b)) z‖ ≤ (4 * (k : ℝ) + 1) * ‖b‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  set ρ : ℝ := ‖z‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hρ1 : ρ ≤ 1 := hz
  set v : ℂ → ℝ := fun x ↦ (b * x ^ (2 * k)).re
  set u : ℂ → ℝ := fun x ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
  set Gv : ℂ → ℂ := gradC v
  have hgrad_eq : gradC (radialPerturb k b) = fun x ↦ v x • x + u x • Gv x := by
    funext x
    simp only [v, u, Gv, gradC_radialPerturb, gradC_re_mul_pow]
  have hv_fd : HasFDerivAt v (innerSL ℝ (Gv z)) z := by
    have h := hasFDerivAt_re_mul_pow b (2 * k) z
    convert h using 1
    ext w
    rw [innerSL_apply_apply, inner_gradC, h.fderiv]
  have hu_fd : HasFDerivAt u (innerSL ℝ z) z := hasFDerivAt_half_norm_sq_sub_one z
  have hGv_fd := hasFDerivAt_gradC_re_mul_pow b (2 * k) z
  let Lv : ℂ →L[ℝ] ℂ := (((2 * k : ℕ) : ℂ) * (((2 * k - 1 : ℕ) : ℂ)) * star b *
    star z ^ (2 * k - 2)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hterm1 : HasFDerivAt (fun x : ℂ ↦ v x • x)
      (v z • ContinuousLinearMap.id ℝ ℂ + (innerSL ℝ (Gv z)).smulRight z) z :=
    hv_fd.smul (hasFDerivAt_id z)
  have hterm2 : HasFDerivAt (fun x : ℂ ↦ u x • Gv x)
      (u z • Lv + (innerSL ℝ z).smulRight (Gv z)) z :=
    hu_fd.smul hGv_fd
  have hgrad_fd : HasFDerivAt (gradC (radialPerturb k b))
      ((v z • ContinuousLinearMap.id ℝ ℂ + (innerSL ℝ (Gv z)).smulRight z) +
        (u z • Lv + (innerSL ℝ z).smulRight (Gv z))) z := by
    rw [hgrad_eq]
    exact hterm1.add hterm2
  refine (norm_fderiv_fderiv_le_of_hasFDerivAt_gradC hgrad_fd).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hGv_norm : ‖Gv z‖ = (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k - 1) := by
    simpa [Gv, v, ρ] using norm_gradC_re_mul_pow b (2 * k) z
  have hv_norm : |v z| ≤ ‖b‖ * ρ ^ (2 * k) := by
    calc
      |(b * z ^ (2 * k)).re| ≤ ‖b * z ^ (2 * k)‖ := Complex.abs_re_le_norm _
      _ = ‖b‖ * ρ ^ (2 * k) := by rw [norm_mul, norm_pow]
  have hu_abs : |u z| = (1 / 2 : ℝ) * (1 - ρ ^ 2) := by
    simp only [u, ρ]
    rw [abs_of_nonpos (by nlinarith)]; ring
  have hLv_norm : ‖Lv w‖ = (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ‖b‖ * ρ ^ (2 * k - 2) * ‖w‖ := by
    simp only [Lv, smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hcw : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ) w‖ = ‖w‖ := by
      change ‖(starRingEnd ℂ) w‖ = ‖w‖; exact Complex.norm_conj w
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcw, Complex.star_def, Complex.norm_conj, Complex.norm_conj, hcast]
    push_cast; ring
  have h1 : ‖((innerSL ℝ (Gv z)).smulRight z) w‖ ≤ (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (Gv z) w
    have hp : ρ ^ (2 * k - 1) * ρ = ρ ^ (2 * k) := by
      rw [← pow_succ]; congr 1; omega
    calc
      |inner ℝ (Gv z) w| * ρ ≤ (‖Gv z‖ * ‖w‖) * ρ := mul_le_mul_of_nonneg_right hcs hρ0
      _ = (2 * (k : ℝ)) * ‖b‖ * (ρ ^ (2 * k - 1) * ρ) * ‖w‖ := by rw [hGv_norm]; ring
      _ = (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ := by rw [hp]
  have h2 : ‖(v z • ContinuousLinearMap.id ℝ ℂ) w‖ ≤ ‖b‖ * ρ ^ (2 * k) * ‖w‖ := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv_norm (norm_nonneg w)
  have h3 : ‖((innerSL ℝ z).smulRight (Gv z)) w‖ ≤ (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm z w
    have hp : ρ * ρ ^ (2 * k - 1) = ρ ^ (2 * k) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    calc
      |inner ℝ z w| * ‖Gv z‖ ≤ (ρ * ‖w‖) * ‖Gv z‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = (2 * (k : ℝ)) * ‖b‖ * (ρ * ρ ^ (2 * k - 1)) * ‖w‖ := by rw [hGv_norm]; ring
      _ = (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ := by rw [hp]
  have h4 : ‖(u z • Lv) w‖ =
      ((1 / 2 : ℝ) * (1 - ρ ^ 2)) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ‖b‖ *
        ρ ^ (2 * k - 2) * ‖w‖) := by
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, hu_abs, hLv_norm]
  have htri : ‖((v z • ContinuousLinearMap.id ℝ ℂ + (innerSL ℝ (Gv z)).smulRight z) +
      (u z • Lv + (innerSL ℝ z).smulRight (Gv z))) w‖ ≤
      ‖((innerSL ℝ (Gv z)).smulRight z) w‖ + ‖(v z • ContinuousLinearMap.id ℝ ℂ) w‖ +
        ‖((innerSL ℝ z).smulRight (Gv z)) w‖ + ‖(u z • Lv) w‖ := by
    simp only [add_apply]
    linarith [norm_add_le ((v z • ContinuousLinearMap.id ℝ ℂ) w +
        ((innerSL ℝ (Gv z)).smulRight z) w)
        ((u z • Lv) w + ((innerSL ℝ z).smulRight (Gv z)) w),
      norm_add_le ((v z • ContinuousLinearMap.id ℝ ℂ) w) (((innerSL ℝ (Gv z)).smulRight z) w),
      norm_add_le ((u z • Lv) w) (((innerSL ℝ z).smulRight (Gv z)) w)]
  have hsum_eq : (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ + ‖b‖ * ρ ^ (2 * k) * ‖w‖ +
      (2 * (k : ℝ)) * ‖b‖ * ρ ^ (2 * k) * ‖w‖ +
      ((1 / 2 : ℝ) * (1 - ρ ^ 2)) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ‖b‖ *
        ρ ^ (2 * k - 2) * ‖w‖) =
      (((k : ℝ) * (2 * (k : ℝ) - 1)) * (ρ ^ 2) ^ (k - 1) -
        (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) - 1) * (ρ ^ 2) ^ k) * (‖b‖ * ‖w‖) := by
    have hp1 : (ρ ^ 2) ^ (k - 1) = ρ ^ (2 * k - 2) := by
      rw [← pow_mul]; congr 1; omega
    have hp2 : (ρ ^ 2) ^ k = ρ ^ (2 * k) := by rw [← pow_mul]
    have hp3 : ρ ^ 2 * ρ ^ (2 * k - 2) = ρ ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hp1, hp2]
    linear_combination -((k : ℝ) * (2 * (k : ℝ) - 1) * ‖b‖ * ‖w‖) * hp3
  have hpoly := poly_hess_bound hk (sq_nonneg ρ) (by nlinarith)
  calc
    ‖((v z • ContinuousLinearMap.id ℝ ℂ + (innerSL ℝ (Gv z)).smulRight z) +
        (u z • Lv + (innerSL ℝ z).smulRight (Gv z))) w‖
      ≤ (((k : ℝ) * (2 * (k : ℝ) - 1)) * (ρ ^ 2) ^ (k - 1) -
          (2 * (k : ℝ) ^ 2 - 5 * (k : ℝ) - 1) * (ρ ^ 2) ^ k) * (‖b‖ * ‖w‖) := by
          linarith [htri, h1, h2, h3, h4, hsum_eq]
    _ ≤ (4 * (k : ℝ) + 1) * (‖b‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg (norm_nonneg b) (norm_nonneg w))
    _ = (4 * (k : ℝ) + 1) * ‖b‖ * ‖w‖ := by ring

/-- Combined gradient bound for `cexBaseTerrain k b` on the closed unit disc:
`‖∇g₁(z)‖ ≤ k + ‖b‖`. -/
theorem norm_gradC_cexBaseTerrain_le {k : ℕ} (hk : 1 ≤ k) (b : ℂ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖gradC (cexBaseTerrain k b) z‖ ≤ (k : ℝ) + ‖b‖ := by
  rw [gradC_cexBaseTerrain]
  have h1 : ‖(k : ℂ) * star z ^ (k - 1)‖ ≤ (k : ℝ) := by
    have := norm_gradC_re_mul_pow_le 1 k hz
    rw [gradC_re_mul_pow, star_one, mul_one, norm_one, mul_one] at this
    exact this
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_gradC_radialPerturb_le hk b hz))

/-- Combined Hessian bound for `cexBaseTerrain k b` on the closed unit disc:
`‖D²g₁(z)‖ ≤ k(k - 1) + (4k + 1)‖b‖`. -/
theorem norm_fderiv_fderiv_cexBaseTerrain_le {k : ℕ} (hk : 2 ≤ k) (b : ℂ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (fderiv ℝ (cexBaseTerrain k b)) z‖ ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) + (4 * (k : ℝ) + 1) * ‖b‖ := by
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ ↦ (x ^ k).re) := by
    simpa using contDiff_re_mul_pow 1 k
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (radialPerturb k b) := contDiff_radialPerturb k b
  have hfd_add : fderiv ℝ (cexBaseTerrain k b) =
      fun x ↦ fderiv ℝ (fun y : ℂ ↦ (y ^ k).re) x + fderiv ℝ (radialPerturb k b) x := by
    funext x
    exact (((hc1.differentiable (by simp) x).hasFDerivAt).add
      ((hc2.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun y : ℂ ↦ (y ^ k).re)) z :=
    (hc1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (radialPerturb k b)) z :=
    (hc2.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  rw [hfd_add, fderiv_fun_add hd1 hd2]
  have h1 : ‖fderiv ℝ (fderiv ℝ (fun y : ℂ ↦ (y ^ k).re)) z‖ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have h0 := norm_fderiv_fderiv_re_mul_pow_le 1 k z
    simp only [one_mul, norm_one, mul_one] at h0
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hp : ‖z‖ ^ (k - 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    calc
      ‖fderiv ℝ (fderiv ℝ (fun y : ℂ ↦ (y ^ k).re)) z‖
        ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ‖z‖ ^ (k - 2) := h0
      _ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * 1 := by gcongr
      _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := mul_one _
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_fderiv_fderiv_radialPerturb_le hk b hz))

/-! ### 2. Idealised Tilt and Idealised Wobbling of Monomial Terrains -/

/-- Linearity of `RigidTable.idealTilt` under addition. -/
theorem RigidTable.idealTilt_add (T : RigidTable) (g₁ g₂ : ℂ → ℝ) (θ : ℝ) :
    T.idealTilt (fun z ↦ g₁ z + g₂ z) θ = T.idealTilt g₁ θ + T.idealTilt g₂ θ := by
  symm
  refine T.eq_idealTilt_of_inner ?_ ?_
  · rw [inner_add_right, T.idealTilt_inner_AC, T.idealTilt_inner_AC]; ring
  · rw [inner_add_right, T.idealTilt_inner_BD, T.idealTilt_inner_BD]; ring

/-- Linearity of `RigidTable.idealTilt` under real scalar multiplication. -/
theorem RigidTable.idealTilt_smul (T : RigidTable) (c : ℝ) (g : ℂ → ℝ) (θ : ℝ) :
    T.idealTilt (fun z ↦ c * g z) θ = c • T.idealTilt g θ := by
  symm
  refine T.eq_idealTilt_of_inner ?_ ?_
  · rw [real_inner_smul_right, T.idealTilt_inner_AC]; ring
  · rw [real_inner_smul_right, T.idealTilt_inner_BD]; ring

/-- Idealised tilt coefficients `ξ_+^{(j)}` and `ξ_-^{(j)}` for `z ↦ Re(a z^j)` (`wobbly28.tex`,
line 958). -/
@[expose]
noncomputable def RigidTable.tiltCoeffPlus (T : RigidTable) (j : ℕ) : ℂ :=
  ((T.unitFoot .B - T.unitFoot .D) * (T.unitFoot .A ^ j - T.unitFoot .C ^ j) -
      (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B ^ j - T.unitFoot .D ^ j)) /
    (2 * Complex.I *
      ((star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im : ℂ))

@[expose]
noncomputable def RigidTable.tiltCoeffMinus (T : RigidTable) (j : ℕ) : ℂ :=
  ((T.unitFoot .B - T.unitFoot .D) * star (T.unitFoot .A ^ j - T.unitFoot .C ^ j) -
      (T.unitFoot .A - T.unitFoot .C) * star (T.unitFoot .B ^ j - T.unitFoot .D ^ j)) /
    (2 * Complex.I *
      ((star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im : ℂ))

theorem RigidTable.unitFoot_diag_cross_ne_zero (T : RigidTable) :
    (star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im ≠ 0 := by
  have h := T.diag_cross_ne_zero
  have heq : star (T.foot .A - T.foot .C) * (T.foot .B - T.foot .D) =
      ((T.radius ^ 2 : ℝ) : ℂ) *
        (star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)) := by
    rw [T.foot_eq_radius_smul_unitFoot .A, T.foot_eq_radius_smul_unitFoot .C,
      T.foot_eq_radius_smul_unitFoot .B, T.foot_eq_radius_smul_unitFoot .D,
      ← smul_sub, ← smul_sub, Complex.real_smul, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_pow]
    ring
  rw [heq, Complex.im_ofReal_mul] at h
  exact right_ne_zero_of_mul h

/-- Explicit idealised tilt formula for `z ↦ Re(a z^j)` when `r = 1` (`wobbly28.tex`, line 958). -/
theorem RigidTable.idealTilt_re_mul_pow (T : RigidTable) (hr : T.radius = 1) (a : ℂ) (j : ℕ)
    (θ : ℝ) :
    T.idealTilt (fun z ↦ (a * z ^ j).re) θ =
      rot θ * (a * T.tiltCoeffPlus j * rot ((j : ℝ) * θ) +
        star a * T.tiltCoeffMinus j * rot (-((j : ℝ) * θ))) := by
  symm
  set D₁ : ℂ := T.unitFoot .A - T.unitFoot .C
  set D₂ : ℂ := T.unitFoot .B - T.unitFoot .D
  set E₁ : ℂ := T.unitFoot .A ^ j - T.unitFoot .C ^ j
  set E₂ : ℂ := T.unitFoot .B ^ j - T.unitFoot .D ^ j
  set Δ : ℝ := (star D₁ * D₂).im
  have hΔ : Δ ≠ 0 := T.unitFoot_diag_cross_ne_zero
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have h2IΔ : (2 : ℂ) * Complex.I * (Δ : ℂ) = star D₁ * D₂ - D₁ * star D₂ := by
    apply Complex.ext <;> simp [Δ]
    ring
  set w : ℂ := a * rot ((j : ℝ) * θ)
  have hsw : star w = star a * rot (-((j : ℝ) * θ)) := by
    simp only [w, star_mul', rot_neg]
  set q₀ : ℂ := w * T.tiltCoeffPlus j + star w * T.tiltCoeffMinus j
  have hq_eq : a * T.tiltCoeffPlus j * rot ((j : ℝ) * θ) +
      star a * T.tiltCoeffMinus j * rot (-((j : ℝ) * θ)) = q₀ := by
    simp only [q₀, w, hsw]; ring
  rw [hq_eq]
  have hfoot : ∀ E : TableLeg, T.foot E = T.unitFoot E := fun E ↦ by
    rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul]
  have hstar_m : star (T.tiltCoeffMinus j) =
      -(star D₂ * E₁ - star D₁ * E₂) / (2 * Complex.I * (Δ : ℂ)) := by
    rw [RigidTable.tiltCoeffMinus]
    change star ((D₂ * star E₁ - D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ))) = _
    rw [star_div₀, star_sub, star_mul', star_mul', star_star, star_star, star_mul', star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
      ← Complex.star_def]
    field_simp [hΔc]
  have hstar_p : star (T.tiltCoeffPlus j) =
      -(star D₂ * star E₁ - star D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ)) := by
    rw [RigidTable.tiltCoeffPlus]
    change star ((D₂ * E₁ - D₁ * E₂) / (2 * Complex.I * (Δ : ℂ))) = _
    rw [star_div₀, star_sub, star_mul', star_mul', star_mul', star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
      ← Complex.star_def]
    field_simp [hΔc]
  have hinner_eval : ∀ (D E_val : ℂ),
      star D * T.tiltCoeffPlus j + D * star (T.tiltCoeffMinus j) = E_val →
      star D * T.tiltCoeffMinus j + D * star (T.tiltCoeffPlus j) = star E_val →
      inner ℝ D q₀ = (w * E_val).re := by
    intro D E_val h1 h2
    have hc : (2 : ℂ) * ((inner ℝ D q₀ : ℝ) : ℂ) = w * E_val + star w * star E_val := by
      have hi : ((inner ℝ D q₀ : ℝ) : ℂ) = (star D * q₀ + D * star q₀) / 2 := by
        rw [complex_inner_eq_re_star_mul]
        apply Complex.ext <;> simp
        ring
      rw [hi, mul_div_cancel₀ _ two_ne_zero]
      simp only [q₀, star_add, star_mul', star_star]
      linear_combination w * h1 + star w * h2
    have hre := congrArg Complex.re hc
    have hrhs : (w * E_val + star w * star E_val).re = 2 * (w * E_val).re := by
      simp; ring
    have hlhs : ((2 : ℂ) * ((inner ℝ D q₀ : ℝ) : ℂ)).re = 2 * inner ℝ D q₀ := by simp
    linarith
  have hpow_rot : ∀ E : TableLeg, a * (rot θ * T.unitFoot E) ^ j = w * T.unitFoot E ^ j := by
    intro E
    rw [mul_pow, rot_pow]
    simp only [w]; ring
  refine T.eq_idealTilt_of_inner ?_ ?_
  · simp_rw [hfoot, ← mul_sub, inner_rot_mul]
    change inner ℝ D₁ q₀ = (a * (rot θ * T.unitFoot .A) ^ j).re -
      (a * (rot θ * T.unitFoot .C) ^ j).re
    rw [hpow_rot .A, hpow_rot .C, ← Complex.sub_re, ← mul_sub]
    refine hinner_eval D₁ E₁ ?_ ?_
    · rw [hstar_m, RigidTable.tiltCoeffPlus]
      change star D₁ * ((D₂ * E₁ - D₁ * E₂) / (2 * Complex.I * (Δ : ℂ))) +
        D₁ * (-(star D₂ * E₁ - star D₁ * E₂) / (2 * Complex.I * (Δ : ℂ))) = E₁
      field_simp [hΔc]
      linear_combination -E₁ * h2IΔ
    · rw [hstar_p, RigidTable.tiltCoeffMinus]
      change star D₁ * ((D₂ * star E₁ - D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ))) +
        D₁ * (-(star D₂ * star E₁ - star D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ))) = star E₁
      field_simp [hΔc]
      linear_combination -star E₁ * h2IΔ
  · simp_rw [hfoot, ← mul_sub, inner_rot_mul]
    change inner ℝ D₂ q₀ = (a * (rot θ * T.unitFoot .B) ^ j).re -
      (a * (rot θ * T.unitFoot .D) ^ j).re
    rw [hpow_rot .B, hpow_rot .D, ← Complex.sub_re, ← mul_sub]
    refine hinner_eval D₂ E₂ ?_ ?_
    · rw [hstar_m, RigidTable.tiltCoeffPlus]
      change star D₂ * ((D₂ * E₁ - D₁ * E₂) / (2 * Complex.I * (Δ : ℂ))) +
        D₂ * (-(star D₂ * E₁ - star D₁ * E₂) / (2 * Complex.I * (Δ : ℂ))) = E₂
      field_simp [hΔc]
      linear_combination -E₂ * h2IΔ
    · rw [hstar_p, RigidTable.tiltCoeffMinus]
      change star D₂ * ((D₂ * star E₁ - D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ))) +
        D₂ * (-(star D₂ * star E₁ - star D₁ * star E₂) / (2 * Complex.I * (Δ : ℂ))) = star E₂
      field_simp [hΔc]
      linear_combination -star E₂ * h2IΔ

theorem RigidTable.norm_idealTilt_re_mul_pow_le (T : RigidTable) (hr : T.radius = 1) (a : ℂ)
    (j : ℕ) (θ : ℝ) :
    ‖T.idealTilt (fun z ↦ (a * z ^ j).re) θ‖ ≤
      ‖a‖ * (‖T.tiltCoeffPlus j‖ + ‖T.tiltCoeffMinus j‖) := by
  rw [T.idealTilt_re_mul_pow hr a j θ, norm_mul, norm_rot, one_mul]
  calc
    ‖a * T.tiltCoeffPlus j * rot ((j : ℝ) * θ) +
        star a * T.tiltCoeffMinus j * rot (-((j : ℝ) * θ))‖
      ≤ ‖a * T.tiltCoeffPlus j * rot ((j : ℝ) * θ)‖ +
          ‖star a * T.tiltCoeffMinus j * rot (-((j : ℝ) * θ))‖ := norm_add_le _ _
    _ = ‖a‖ * (‖T.tiltCoeffPlus j‖ + ‖T.tiltCoeffMinus j‖) := by
        simp only [norm_mul, norm_rot, mul_one, Complex.star_def, Complex.norm_conj]; ring

/-- Idealised wobbling function of a monomial terrain `z ↦ Re(a z^j)` when `r = 1`:
`F_0(θ) = -Re(m(j) a e^{ijθ})`. -/
theorem RigidTable.idealWobble_re_mul_pow (T : RigidTable) (hr : T.radius = 1) (a : ℂ) (j : ℕ)
    (θ : ℝ) :
    T.idealWobble (fun z ↦ (a * z ^ j).re) θ =
      -(T.modeMultiplier j * a * rot ((j : ℝ) * θ)).re := by
  rw [RigidTable.idealWobble_apply]
  have hfoot : ∀ E : TableLeg, T.foot E = T.unitFoot E := fun E ↦ by
    rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul]
  have hsum : ∑ E : TableLeg, T.cWeight E * (a * (rot θ * T.foot E) ^ j).re =
      (a * rot ((j : ℝ) * θ) * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (j : ℤ)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [hfoot E, mul_pow, rot_pow, zpow_natCast]
    have hmul : a * rot ((j : ℝ) * θ) * ((T.cWeight E : ℂ) * T.unitFoot E ^ j) =
        ((T.cWeight E : ℝ) : ℂ) * (a * (rot ((j : ℝ) * θ) * T.unitFoot E ^ j)) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hsum, T.sum_cWeight_mul_unitFoot_zpow]
  have hneg : a * rot ((j : ℝ) * θ) * -T.modeMultiplier j =
      -(T.modeMultiplier j * a * rot ((j : ℝ) * θ)) := by ring
  rw [hneg, Complex.neg_re]

/-! ### 3. Proposition 5.6 (Closed-Form Third-Order Wobbling Formula) -/

/-- Tilt coefficients `ξ_+` and `ξ_-` of Proposition 5.6 (`wobbly28.tex`, line 899). -/
@[expose]
noncomputable def RigidTable.xiPlus (T : RigidTable) (k : ℕ) : ℂ :=
  T.modeMultiplier ((k : ℤ) - 1) / star (T.modeMultiplier 2)

@[expose]
noncomputable def RigidTable.xiMinus (T : RigidTable) (k : ℕ) : ℂ :=
  star (T.modeMultiplier ((k : ℤ) + 1)) / star (T.modeMultiplier 2)

/-- Mean-wobbling factor `S` of Proposition 5.6 (`wobbly28.tex`, line 907). -/
@[expose]
noncomputable def RigidTable.cexS (T : RigidTable) (k : ℕ) : ℂ :=
  T.modeMultiplier (2 * (k : ℤ) + 2) * star (T.xiPlus k) ^ 2 +
    2 * T.modeMultiplier (2 * (k : ℤ)) * star (T.xiPlus k) * T.xiMinus k +
    T.modeMultiplier (2 * (k : ℤ) - 2) * T.xiMinus k ^ 2

/-- Mean third-order wobbling `κ(b) = (1/8) Re(b S)` (`wobbly28.tex`, line 907). -/
@[expose]
noncomputable def RigidTable.cexKappa (T : RigidTable) (k : ℕ) (b : ℂ) : ℝ :=
  (1 / 8) * (b * T.cexS k).re

/-- Mode-`k` coefficient `A_k` of `w_3` in Proposition 5.6 (`wobbly28.tex`, line 909). -/
@[expose]
noncomputable def RigidTable.cexAk (T : RigidTable) (k : ℕ) : ℂ :=
  ((k : ℂ) / 4) * (2 * T.modeMultiplier ((k : ℤ) - 2) * T.xiPlus k * T.xiMinus k +
    star (T.modeMultiplier ((k : ℤ) - 2)) * star (T.xiMinus k) ^ 2)

/-- Mode-`2k` coefficient `W_{2k}` of `w_3` in Proposition 5.6 (`wobbly28.tex`, line 911). -/
@[expose]
noncomputable def RigidTable.cexW2k (T : RigidTable) (k : ℕ) (b : ℂ) : ℂ :=
  (b / 4) * (((‖T.xiPlus k‖ ^ 2 + ‖T.xiMinus k‖ ^ 2 : ℝ) : ℂ) * T.modeMultiplier (2 * (k : ℤ)) +
    T.xiPlus k * T.xiMinus k * T.modeMultiplier (2 * (k : ℤ) - 2) +
    star (T.xiPlus k) * star (T.xiMinus k) * T.modeMultiplier (2 * (k : ℤ) + 2))

/-- Mode-`3k` coefficient `W_{3k}` of `w_3` in Proposition 5.6 (`wobbly28.tex`, line 913). -/
@[expose]
noncomputable def RigidTable.cexW3k (T : RigidTable) (k : ℕ) : ℂ :=
  ((k : ℂ) / 4) * T.modeMultiplier ((k : ℤ) - 2) * T.xiPlus k ^ 2

/-- Mode-`4k` coefficient `W_{4k}` of `w_3` in Proposition 5.6 (`wobbly28.tex`, line 915). -/
@[expose]
noncomputable def RigidTable.cexW4k (T : RigidTable) (k : ℕ) (b : ℂ) : ℂ :=
  (b / 8) * (T.xiPlus k ^ 2 * T.modeMultiplier (2 * (k : ℤ) - 2) +
    2 * T.xiPlus k * star (T.xiMinus k) * T.modeMultiplier (2 * (k : ℤ)) +
    star (T.xiMinus k) ^ 2 * T.modeMultiplier (2 * (k : ℤ) + 2))

/-- **Proposition 5.6 (Part 1)**: `F_0^{(1)} ≡ 0` for `cexBaseTerrain k b` whenever `k ∈ 𝒦`
(`wobbly28.tex`, line 903). -/
theorem RigidTable.idealWobble_cexBaseTerrain (T : RigidTable) (hr : T.radius = 1)
    {k : ℕ} (hdeg : (k : ℤ) ∈ T.degenerateModes) (b : ℂ) (θ : ℝ) :
    T.idealWobble (cexBaseTerrain k b) θ = 0 := by
  have heq : T.idealWobble (cexBaseTerrain k b) θ =
      T.idealWobble (fun z ↦ ((1 : ℂ) * z ^ k).re) θ := by
    rw [RigidTable.idealWobble_apply, RigidTable.idealWobble_apply]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp [cexBaseTerrain, radialPerturb, T.norm_foot E, hr]
  rw [heq, T.idealWobble_re_mul_pow hr 1 k θ]
  have hmk : T.modeMultiplier k = 0 := hdeg
  simp [hmk]

/-- **Proposition 5.6 (Part 2)**: exact formula for the idealised tilt `q_0(θ)` of
`cexBaseTerrain k b` (`wobbly28.tex`, line 903). -/
theorem RigidTable.idealTilt_cexBaseTerrain (T : RigidTable) (hr : T.radius = 1)
    {k : ℕ} (hdeg : (k : ℤ) ∈ T.degenerateModes) (b : ℂ) (θ : ℝ) :
    T.idealTilt (cexBaseTerrain k b) θ =
      rot θ * (T.xiPlus k * rot ((k : ℝ) * θ) + T.xiMinus k * rot (-((k : ℝ) * θ))) := by
  obtain ⟨α₀, α₁, α₂, hlin⟩ := (T.mem_degenerateModes_iff_linear_comb k).mp hdeg
  obtain ⟨hα₁, hα₂, _⟩ := T.degenerateMode_coeffs_eq hdeg hlin
  have hα₁_eq : star α₁ = T.xiMinus k := by
    rw [hα₁, star_div₀, RigidTable.xiMinus]
  have hα₂_eq : α₂ = T.xiPlus k := hα₂
  symm
  set ζ : ℂ := rot ((k : ℝ) * θ)
  set q₀ : ℂ := T.xiPlus k * ζ + T.xiMinus k * star ζ
  have hq_rot : T.xiPlus k * rot ((k : ℝ) * θ) + T.xiMinus k * rot (-((k : ℝ) * θ)) = q₀ := by
    simp only [q₀, ζ, rot_neg]
  rw [hq_rot]
  have hval : ∀ E : TableLeg, cexBaseTerrain k b (rot θ * T.foot E) =
      (ζ * α₀).re + inner ℝ (rot θ * T.foot E) (rot θ * q₀) := by
    intro E
    have hfoot : T.foot E = T.unitFoot E := by
      rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul]
    have hn : ‖rot θ * T.foot E‖ = 1 := by simp [T.norm_foot E, hr]
    rw [cexBaseTerrain, radialPerturb, hn, one_pow, sub_self, mul_zero, zero_mul, add_zero,
      hfoot, inner_rot_mul, mul_pow, rot_pow]
    have hek : T.unitFoot E ^ k = α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E) := by
      simpa [zpow_natCast] using hlin E
    rw [hek, complex_inner_eq_re_star_mul]
    have hre_conj : (ζ * (α₁ * T.unitFoot E)).re =
        (star (T.unitFoot E) * (T.xiMinus k * star ζ)).re := by
      rw [← Complex.conj_re (ζ * (α₁ * T.unitFoot E)), ← Complex.star_def, star_mul', star_mul',
        hα₁_eq]
      congr 1; ring
    have hre_p : (ζ * (α₂ * star (T.unitFoot E))).re =
        (star (T.unitFoot E) * (T.xiPlus k * ζ)).re := by
      rw [hα₂_eq]; congr 1; ring
    have hexp : ζ * (α₀ + α₁ * T.unitFoot E + α₂ * star (T.unitFoot E)) =
        ζ * α₀ + ζ * (α₁ * T.unitFoot E) + ζ * (α₂ * star (T.unitFoot E)) := by ring
    have hexp2 : star (T.unitFoot E) * q₀ =
        star (T.unitFoot E) * (T.xiPlus k * ζ) + star (T.unitFoot E) * (T.xiMinus k * star ζ) := by
      simp only [q₀]; ring
    rw [hexp, hexp2, Complex.add_re, Complex.add_re, Complex.add_re, hre_conj, hre_p]
    ring
  refine T.eq_idealTilt_of_inner ?_ ?_
  · rw [hval .A, hval .C, inner_sub_left]; ring
  · rw [hval .B, hval .D, inner_sub_left]; ring

/-- **Proposition 5.6 (Part 3)**: closed-form Fourier expansion of `w_3(θ)` for `cexBaseTerrain k b`
(`wobbly28.tex`, lines 904–916). -/
theorem RigidTable.thirdOrderWobble_cexBaseTerrain (T : RigidTable) (hr : T.radius = 1)
    {k : ℕ} (hk : 2 ≤ k) (hdeg : (k : ℤ) ∈ T.degenerateModes) (b : ℂ) (θ : ℝ) :
    T.thirdOrderWobble (cexBaseTerrain k b) θ =
      T.cexKappa k b +
        (T.cexAk k * rot ((k : ℝ) * θ)).re +
        (T.cexW2k k b * rot ((2 * k : ℕ) * θ)).re +
        (T.cexW3k k * rot ((3 * k : ℕ) * θ)).re +
        (T.cexW4k k b * rot ((4 * k : ℕ) * θ)).re := by
  have hmk : T.modeMultiplier k = 0 := hdeg
  set p : ℂ := T.xiPlus k
  set q : ℂ := T.xiMinus k
  set ζ : ℂ := rot ((k : ℝ) * θ)
  have hζ1 : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rot, one_pow,
      Complex.ofReal_one]
  have hζ2 : ζ ^ 2 = rot ((2 * k : ℕ) * θ) := by
    rw [rot_pow]; congr 1; push_cast; ring
  have hζ3 : ζ ^ 3 = rot ((3 * k : ℕ) * θ) := by
    rw [rot_pow]; congr 1; push_cast; ring
  have hζ4 : ζ ^ 4 = rot ((4 * k : ℕ) * θ) := by
    rw [rot_pow]; congr 1; push_cast; ring
  have hfoot : ∀ E : TableLeg, T.foot E = T.unitFoot E := fun E ↦ by
    rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul]
  have hq0 : T.idealTilt (cexBaseTerrain k b) θ = rot θ * (p * ζ + q * star ζ) := by
    rw [T.idealTilt_cexBaseTerrain hr hdeg b θ, rot_neg]
  set Z : TableLeg → ℂ := fun E ↦ star (T.unitFoot E) * p + T.unitFoot E * star q
  have hu_dot : ∀ E : TableLeg,
      inner ℝ (rot θ * T.foot E) (T.idealTilt (cexBaseTerrain k b) θ) = (Z E * ζ).re := by
    intro E
    rw [hfoot E, hq0, inner_rot_mul, complex_inner_eq_re_star_mul]
    have hconj : (star (T.unitFoot E) * (q * star ζ)).re = (T.unitFoot E * star q * ζ).re := by
      rw [← Complex.conj_re (star (T.unitFoot E) * (q * star ζ)), ← Complex.star_def,
        star_mul', star_mul', star_star, star_star]
      congr 1; ring
    have hexp : star (T.unitFoot E) * (p * ζ + q * star ζ) =
        star (T.unitFoot E) * p * ζ + star (T.unitFoot E) * (q * star ζ) := by ring
    have hZ : Z E * ζ = star (T.unitFoot E) * p * ζ + T.unitFoot E * star q * ζ := by
      simp only [Z]; ring
    rw [hexp, hZ, Complex.add_re, Complex.add_re, hconj]
  have hgrad_dot : ∀ E : TableLeg,
      inner ℝ (gradC (cexBaseTerrain k b) (rot θ * T.foot E))
          (T.idealTilt (cexBaseTerrain k b) θ) =
        (k : ℝ) * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re +
          (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * (Z E * ζ).re := by
    intro E
    have hn : ‖rot θ * T.foot E‖ = 1 := by simp [T.norm_foot E, hr]
    rw [gradC_cexBaseTerrain, gradC_radialPerturb, hn, one_pow, sub_self, mul_zero, zero_smul,
      add_zero, inner_add_left, real_inner_smul_left, hu_dot E, hq0, hfoot E]
    have hrot_pow : (rot θ * T.unitFoot E) ^ (2 * k) = ζ ^ 2 * T.unitFoot E ^ (2 * k) := by
      rw [mul_pow, rot_pow, hζ2]
    rw [hrot_pow, show b * (ζ ^ 2 * T.unitFoot E ^ (2 * k)) =
      b * ζ ^ 2 * T.unitFoot E ^ (2 * k) by ring]
    congr 1
    rw [complex_inner_eq_re_star_mul, star_mul', star_pow, star_star, Complex.star_def,
      Complex.conj_natCast, ← Complex.star_def, mul_pow, rot_pow]
    have hpow_rot : rot (((k - 1 : ℕ) : ℝ) * θ) * rot θ = ζ := by
      rw [← rot_add]; congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have hmul : (k : ℂ) * (rot (((k - 1 : ℕ) : ℝ) * θ) * T.unitFoot E ^ (k - 1)) *
        (rot θ * (p * ζ + q * star ζ)) =
        ((k : ℝ) : ℂ) * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)) := by
      calc
        (k : ℂ) * (rot (((k - 1 : ℕ) : ℝ) * θ) * T.unitFoot E ^ (k - 1)) *
            (rot θ * (p * ζ + q * star ζ))
          = ((k : ℝ) : ℂ) * (T.unitFoot E ^ (k - 1) *
              ((rot (((k - 1 : ℕ) : ℝ) * θ) * rot θ) * (p * ζ + q * star ζ))) := by
              simp only [Complex.ofReal_natCast]; ring
        _ = ((k : ℝ) : ℂ) * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q * (ζ * star ζ))) := by
              rw [hpow_rot]; ring
        _ = ((k : ℝ) : ℂ) * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)) := by
              rw [hζ1, mul_one]
    rw [hmul, Complex.re_ofReal_mul]
  -- Split `w_3` into the `k`-term and the `b`-term
  rw [RigidTable.thirdOrderWobble_eq]
  have hsplit : -(1 / 2 : ℝ) * ∑ E : TableLeg,
        T.cWeight E *
          inner ℝ (gradC (cexBaseTerrain k b) (rot θ * T.foot E))
            (T.idealTilt (cexBaseTerrain k b) θ) *
          inner ℝ (rot θ * T.foot E) (T.idealTilt (cexBaseTerrain k b) θ) =
      (-(k : ℝ) / 2 * ∑ E : TableLeg,
        T.cWeight E * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re * (Z E * ζ).re) +
      (-(1 / 2 : ℝ) * ∑ E : TableLeg,
        T.cWeight E * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * ((Z E * ζ).re) ^ 2) := by
    simp_rw [hgrad_dot, hu_dot]
    have hterm : ∀ E : TableLeg,
        T.cWeight E * ((k : ℝ) * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re +
          (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * (Z E * ζ).re) * (Z E * ζ).re =
        (k : ℝ) * (T.cWeight E * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re * (Z E * ζ).re) +
        (T.cWeight E * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * ((Z E * ζ).re) ^ 2) :=
      fun E ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit]
  -- Helper for evaluating weighted sums `∑ c_E e_E^j`
  have hsum_m : ∀ (m : ℤ) (a : ℂ),
      ∑ E : TableLeg, (T.cWeight E : ℂ) * (a * T.unitFoot E ^ m) = -a * T.modeMultiplier m := by
    intro m a
    calc
      ∑ E : TableLeg, (T.cWeight E : ℂ) * (a * T.unitFoot E ^ m)
        = a * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ ↦ by ring
      _ = -a * T.modeMultiplier m := by rw [T.sum_cWeight_mul_unitFoot_zpow]; ring
  have hE1 : ∀ E : TableLeg, T.unitFoot E * star (T.unitFoot E) = 1 := fun E ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T.norm_unitFoot, one_pow,
      Complex.ofReal_one]
  -- Evaluate Part A (`k`-term)
  have hPartA : -(k : ℝ) / 2 * ∑ E : TableLeg,
        T.cWeight E * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re * (Z E * ζ).re =
      (T.cexAk k * rot ((k : ℝ) * θ)).re + (T.cexW3k k * rot ((3 * k : ℕ) * θ)).re := by
    have hre_mul : ∀ x y : ℂ, x.re * y.re = (1 / 2 : ℝ) * (x * y + x * star y).re := by
      intro x y; simp; ring
    have hterm_A : ∀ E : TableLeg,
        T.cWeight E * (T.unitFoot E ^ (k - 1) * (p * ζ ^ 2 + q)).re * (Z E * ζ).re =
        (1 / 2 : ℝ) * ((T.cWeight E : ℂ) *
          ((p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) * T.unitFoot E ^ ((k : ℤ) - 2) +
           (p * star q * ζ ^ 3 + (p * star p + q * star q) * ζ + q * star p * star ζ) *
             T.unitFoot E ^ (k : ℤ))).re := by
      intro E
      rw [mul_assoc, hre_mul, ← mul_assoc, mul_comm (T.cWeight E), mul_assoc]
      congr 1
      rw [← Complex.re_ofReal_mul]
      congr 2
      have hkm2 : T.unitFoot E ^ (k - 1) * star (T.unitFoot E) = T.unitFoot E ^ ((k : ℤ) - 2) := by
        rw [← zpow_natCast, show ((k - 1 : ℕ) : ℤ) = ((k : ℤ) - 2) + 1 by omega,
          zpow_add_one₀ (T.unitFoot_ne_zero E)]
        linear_combination T.unitFoot E ^ ((k : ℤ) - 2) * hE1 E
      have hk0 : T.unitFoot E ^ (k - 1) * T.unitFoot E = T.unitFoot E ^ (k : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), zpow_natCast]
      simp only [Z, star_add, star_mul', star_star]
      linear_combination
        (p ^ 2 * ζ ^ 3 + p * q * ζ + p * q * (ζ ^ 2 * star ζ) + q ^ 2 * star ζ) * hkm2 +
        (p * star q * ζ ^ 3 + q * star q * ζ + p * star p * (ζ ^ 2 * star ζ) +
          q * star p * star ζ) * hk0 +
        ((p * q * T.unitFoot E ^ ((k : ℤ) - 2) + p * star p * T.unitFoot E ^ (k : ℤ)) * ζ) * hζ1
    simp_rw [hterm_A, ← Finset.mul_sum, ← Complex.re_sum, mul_add, Finset.sum_add_distrib,
      hsum_m, hmk, mul_zero, add_zero]
    have hcoeff_re : -(k : ℝ) / 2 * ((1 / 2 : ℝ) *
        (-(p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) *
          T.modeMultiplier ((k : ℤ) - 2)).re) =
        (((k : ℂ) / 4) * ((p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) *
          T.modeMultiplier ((k : ℤ) - 2))).re := by
      have h1 : -(k : ℝ) / 2 * ((1 / 2 : ℝ) *
          (-(p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) *
            T.modeMultiplier ((k : ℤ) - 2)).re) =
          ((k : ℝ) / 4) * (((p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) *
            T.modeMultiplier ((k : ℤ) - 2)).re) := by
        rw [neg_mul, Complex.neg_re]; ring
      rw [h1, ← Complex.re_ofReal_mul]
      congr 1; push_cast; ring
    rw [hcoeff_re]
    have hconj_q2 : (((k : ℂ) / 4) * (q ^ 2 * star ζ * T.modeMultiplier ((k : ℤ) - 2))).re =
        (((k : ℂ) / 4) * (star (T.modeMultiplier ((k : ℤ) - 2)) * star q ^ 2 * ζ)).re := by
      rw [← Complex.conj_re (((k : ℂ) / 4) * (q ^ 2 * star ζ * T.modeMultiplier ((k : ℤ) - 2))),
        ← Complex.star_def, star_mul', star_mul', star_mul', star_div₀, star_pow, star_star,
        Complex.star_def, Complex.conj_natCast, Complex.conj_ofNat, ← Complex.star_def]
      congr 1; ring
    have hsplit_c : ((k : ℂ) / 4) * ((p ^ 2 * ζ ^ 3 + 2 * p * q * ζ + q ^ 2 * star ζ) *
        T.modeMultiplier ((k : ℤ) - 2)) =
        ((k : ℂ) / 4) * (2 * T.modeMultiplier ((k : ℤ) - 2) * p * q * ζ) +
        ((k : ℂ) / 4) * (q ^ 2 * star ζ * T.modeMultiplier ((k : ℤ) - 2)) +
        T.cexW3k k * ζ ^ 3 := by
      simp only [RigidTable.cexW3k, p, q]; ring
    rw [hsplit_c, Complex.add_re, Complex.add_re, hconj_q2, hζ3, RigidTable.cexAk]
    have hAk_eq : T.cexAk k * rot ((k : ℝ) * θ) =
        ((k : ℂ) / 4) * (2 * T.modeMultiplier ((k : ℤ) - 2) * p * q * ζ) +
        ((k : ℂ) / 4) * (star (T.modeMultiplier ((k : ℤ) - 2)) * star q ^ 2 * ζ) := by
      simp only [RigidTable.cexAk, p, q, ζ]; ring
    rw [← RigidTable.cexAk, hAk_eq, Complex.add_re]
  -- Evaluate Part B (`b`-term)
  have hPartB : -(1 / 2 : ℝ) * ∑ E : TableLeg,
        T.cWeight E * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * ((Z E * ζ).re) ^ 2 =
      T.cexKappa k b + (T.cexW2k k b * rot ((2 * k : ℕ) * θ)).re +
        (T.cexW4k k b * rot ((4 * k : ℕ) * θ)).re := by
    have hsq_re : ∀ E : TableLeg, (((Z E * ζ).re ^ 2 : ℝ) : ℂ) =
        (1 / 4 : ℂ) * (Z E ^ 2 * ζ ^ 2 + 2 * (Z E * star (Z E)) + star (Z E) ^ 2 * star ζ ^ 2) := by
      intro E
      have hre : ((Z E * ζ).re : ℂ) = (Z E * ζ + star (Z E) * star ζ) / 2 := by
        apply Complex.ext <;> simp
        ring
      rw [Complex.ofReal_pow, hre]
      linear_combination (1 / 2 : ℂ) * (Z E * star (Z E)) * hζ1
    have hnorm_p : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_q : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hterm_B : ∀ E : TableLeg,
        T.cWeight E * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * ((Z E * ζ).re) ^ 2 =
        (1 / 4 : ℝ) * ((T.cWeight E : ℂ) *
          ((b * (star p ^ 2 + 2 * star p * star q * ζ ^ 2 + star q ^ 2 * ζ ^ 4)) *
              T.unitFoot E ^ (2 * (k : ℤ) + 2) +
           (b * (2 * star p * q + 2 * (((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ)) * ζ ^ 2 +
              2 * p * star q * ζ ^ 4)) * T.unitFoot E ^ (2 * (k : ℤ)) +
           (b * (q ^ 2 + 2 * p * q * ζ ^ 2 + p ^ 2 * ζ ^ 4)) *
              T.unitFoot E ^ (2 * (k : ℤ) - 2))).re := by
      intro E
      have hmul_r : T.cWeight E * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re * ((Z E * ζ).re) ^ 2 =
          ((T.cWeight E : ℂ) * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)) *
            (((Z E * ζ).re ^ 2 : ℝ) : ℂ)).re := by
        rw [mul_assoc, mul_comm (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)).re, ← Complex.re_ofReal_mul,
          ← Complex.re_ofReal_mul]
        congr 1; ring
      rw [hmul_r, hsq_re E]
      have h2k_eq : T.unitFoot E ^ (2 * k) = T.unitFoot E ^ (2 * (k : ℤ)) := by
        rw [← zpow_natCast]; push_cast; rfl
      have h2kp2 : T.unitFoot E ^ (2 * k) * T.unitFoot E ^ 2 =
          T.unitFoot E ^ (2 * (k : ℤ) + 2) := by
        rw [h2k_eq, ← zpow_natCast (T.unitFoot E) 2, ← zpow_add₀ (T.unitFoot_ne_zero E)]; rfl
      have h2km2 : T.unitFoot E ^ (2 * k) * star (T.unitFoot E) ^ 2 =
          T.unitFoot E ^ (2 * (k : ℤ) - 2) := by
        have hs2 : T.unitFoot E ^ (2 : ℤ) * star (T.unitFoot E) ^ 2 = 1 := by
          rw [zpow_two]; linear_combination (T.unitFoot E * star (T.unitFoot E) + 1) * hE1 E
        have hsplit_2k : T.unitFoot E ^ (2 * (k : ℤ)) =
            T.unitFoot E ^ (2 * (k : ℤ) - 2) * T.unitFoot E ^ (2 : ℤ) := by
          rw [← zpow_add₀ (T.unitFoot_ne_zero E)]; congr 1; ring
        rw [h2k_eq, hsplit_2k]
        linear_combination T.unitFoot E ^ (2 * (k : ℤ) - 2) * hs2
      have hζ2_inv : ζ ^ 2 * star ζ ^ 2 = 1 := by
        linear_combination (ζ * star ζ + 1) * hζ1
      have hZ_expand : (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)) *
          (Z E ^ 2 * ζ ^ 2 + 2 * (Z E * star (Z E)) + star (Z E) ^ 2 * star ζ ^ 2) =
          (b * (star p ^ 2 + 2 * star p * star q * ζ ^ 2 + star q ^ 2 * ζ ^ 4)) *
              T.unitFoot E ^ (2 * (k : ℤ) + 2) +
          (b * (2 * star p * q + 2 * (((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ)) * ζ ^ 2 +
              2 * p * star q * ζ ^ 4)) * T.unitFoot E ^ (2 * (k : ℤ)) +
          (b * (q ^ 2 + 2 * p * q * ζ ^ 2 + p ^ 2 * ζ ^ 4)) *
              T.unitFoot E ^ (2 * (k : ℤ) - 2) := by
        simp only [Z, star_add, star_mul', star_star, Complex.ofReal_add]
        linear_combination
          (b * (star p ^ 2 * (ζ ^ 2 * star ζ ^ 2) + 2 * star p * star q * ζ ^ 2 +
            star q ^ 2 * ζ ^ 4)) * h2kp2 +
          (b * (q ^ 2 * (ζ ^ 2 * star ζ ^ 2) + 2 * p * q * ζ ^ 2 + p ^ 2 * ζ ^ 4)) * h2km2 +
          (2 * b * (star p * q * (ζ ^ 2 * star ζ ^ 2) + (p * star p + q * star q) * ζ ^ 2 +
            p * star q * ζ ^ 4) * T.unitFoot E ^ (2 * k)) * (hE1 E) +
          (b * (2 * star p * q * (ζ ^ 2 * star ζ ^ 2) + 2 * (p * star p + q * star q) * ζ ^ 2 +
            2 * p * star q * ζ ^ 4)) * h2k_eq +
          (2 * b * ζ ^ 2 * T.unitFoot E ^ (2 * (k : ℤ))) * (hnorm_p + hnorm_q) +
          (b * (star p ^ 2 * T.unitFoot E ^ (2 * (k : ℤ) + 2) +
            2 * star p * q * T.unitFoot E ^ (2 * (k : ℤ)) +
            q ^ 2 * T.unitFoot E ^ (2 * (k : ℤ) - 2))) * hζ2_inv
      have hlhs : (T.cWeight E : ℂ) * (b * ζ ^ 2 * T.unitFoot E ^ (2 * k)) *
          ((1 / 4 : ℂ) * (Z E ^ 2 * ζ ^ 2 + 2 * (Z E * star (Z E)) +
            star (Z E) ^ 2 * star ζ ^ 2)) =
          ((1 / 4 : ℝ) : ℂ) * ((T.cWeight E : ℂ) *
            ((b * ζ ^ 2 * T.unitFoot E ^ (2 * k)) *
              (Z E ^ 2 * ζ ^ 2 + 2 * (Z E * star (Z E)) + star (Z E) ^ 2 * star ζ ^ 2))) := by
        push_cast; ring
      rw [hlhs, Complex.re_ofReal_mul, hZ_expand]
    simp_rw [hterm_B, ← Finset.mul_sum, ← Complex.re_sum]
    set cP2 : ℂ := b * (star p ^ 2 + 2 * star p * star q * ζ ^ 2 + star q ^ 2 * ζ ^ 4)
    set cP0 : ℂ := b * (2 * star p * q + 2 * (((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ)) * ζ ^ 2 +
      2 * p * star q * ζ ^ 4)
    set cM2 : ℂ := b * (q ^ 2 + 2 * p * q * ζ ^ 2 + p ^ 2 * ζ ^ 4)
    have hsum_3 : ∑ E : TableLeg, (T.cWeight E : ℂ) *
        (cP2 * T.unitFoot E ^ (2 * (k : ℤ) + 2) + cP0 * T.unitFoot E ^ (2 * (k : ℤ)) +
          cM2 * T.unitFoot E ^ (2 * (k : ℤ) - 2)) =
        -cP2 * T.modeMultiplier (2 * (k : ℤ) + 2) + -cP0 * T.modeMultiplier (2 * (k : ℤ)) +
          -cM2 * T.modeMultiplier (2 * (k : ℤ) - 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_m]
    rw [hsum_3]
    have hcoeff_B : -(1 / 2 : ℝ) * ((1 / 4 : ℝ) *
        (-cP2 * T.modeMultiplier (2 * (k : ℤ) + 2) + -cP0 * T.modeMultiplier (2 * (k : ℤ)) +
          -cM2 * T.modeMultiplier (2 * (k : ℤ) - 2)).re) =
        ((1 / 8 : ℂ) * b * T.cexS k + T.cexW2k k b * ζ ^ 2 + T.cexW4k k b * ζ ^ 4).re := by
      have hneg_sum : -(1 / 2 : ℝ) * ((1 / 4 : ℝ) *
          (-cP2 * T.modeMultiplier (2 * (k : ℤ) + 2) + -cP0 * T.modeMultiplier (2 * (k : ℤ)) +
            -cM2 * T.modeMultiplier (2 * (k : ℤ) - 2)).re) =
          (((1 / 8 : ℝ) : ℂ) *
            (cP2 * T.modeMultiplier (2 * (k : ℤ) + 2) + cP0 * T.modeMultiplier (2 * (k : ℤ)) +
              cM2 * T.modeMultiplier (2 * (k : ℤ) - 2))).re := by
        simp only [neg_mul, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul]; ring
      rw [hneg_sum]
      congr 1
      simp only [cP2, cP0, cM2, RigidTable.cexS, RigidTable.cexW2k, RigidTable.cexW4k, p, q]
      push_cast; ring
    rw [hcoeff_B, Complex.add_re, Complex.add_re, hζ2, hζ4, RigidTable.cexKappa]
    have hk_re : ((1 / 8 : ℂ) * b * T.cexS k).re = (1 / 8 : ℝ) * (b * T.cexS k).re := by
      rw [mul_assoc, show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hk_re]
  rw [hPartA, hPartB]
  ring

/-- **Proposition 5.6 (Part 4, exact and rounded cancellation)** (`wobbly28.tex`, lines 917–920 and
952–954): adding `g₃(z) = Re(a₂ z^{2k} + a₃ z^{3k} + a₄ z^{4k})` gives
`W₃(θ) = w₃(θ) + F_0^{(3)}(θ) ≥ κ(b) - ‖A_k‖ - ∑_j ‖W_j - m(j) a_j‖`.
In particular, when `a_j = W_j / m(j)` (`m(j) ≠ 0`),
`W₃(θ) = κ(b) + Re(A_k e^{ikθ}) ≥ κ(b) - ‖A_k‖`. -/
theorem RigidTable.thirdOrderWobble_plus_cancel_eq (T : RigidTable) (hr : T.radius = 1)
    {k : ℕ} (hk : 2 ≤ k) (hdeg : (k : ℤ) ∈ T.degenerateModes) (b a₂ a₃ a₄ : ℂ) (θ : ℝ) :
    T.thirdOrderWobble (cexBaseTerrain k b) θ +
        T.idealWobble
          (fun z ↦ (a₂ * z ^ (2 * k) + a₃ * z ^ (3 * k) + a₄ * z ^ (4 * k)).re) θ =
      T.cexKappa k b +
        (T.cexAk k * rot ((k : ℝ) * θ)).re +
        ((T.cexW2k k b - T.modeMultiplier (2 * k) * a₂) * rot ((2 * k : ℕ) * θ)).re +
        ((T.cexW3k k - T.modeMultiplier (3 * k) * a₃) * rot ((3 * k : ℕ) * θ)).re +
        ((T.cexW4k k b - T.modeMultiplier (4 * k) * a₄) * rot ((4 * k : ℕ) * θ)).re := by
  rw [T.thirdOrderWobble_cexBaseTerrain hr hk hdeg b θ]
  have hf3 : T.idealWobble
      (fun z ↦ (a₂ * z ^ (2 * k) + a₃ * z ^ (3 * k) + a₄ * z ^ (4 * k)).re) θ =
      -(T.modeMultiplier (2 * k) * a₂ * rot ((2 * k : ℕ) * θ)).re -
      (T.modeMultiplier (3 * k) * a₃ * rot ((3 * k : ℕ) * θ)).re -
      (T.modeMultiplier (4 * k) * a₄ * rot ((4 * k : ℕ) * θ)).re := by
    have hsplit : (fun z : ℂ ↦ (a₂ * z ^ (2 * k) + a₃ * z ^ (3 * k) + a₄ * z ^ (4 * k)).re) =
        fun z ↦ (a₂ * z ^ (2 * k)).re + (a₃ * z ^ (3 * k)).re + (a₄ * z ^ (4 * k)).re := by
      funext z; simp
    rw [hsplit, RigidTable.idealWobble_apply]
    simp_rw [mul_add, Finset.sum_add_distrib]
    change T.idealWobble (fun z ↦ (a₂ * z ^ (2 * k)).re) θ +
      T.idealWobble (fun z ↦ (a₃ * z ^ (3 * k)).re) θ +
      T.idealWobble (fun z ↦ (a₄ * z ^ (4 * k)).re) θ = _
    rw [T.idealWobble_re_mul_pow hr a₂ (2 * k) θ, T.idealWobble_re_mul_pow hr a₃ (3 * k) θ,
      T.idealWobble_re_mul_pow hr a₄ (4 * k) θ]
    push_cast; ring
  rw [hf3]
  simp only [sub_mul, Complex.sub_re]
  push_cast
  ring

theorem RigidTable.thirdOrderWobble_plus_cancel_ge (T : RigidTable) (hr : T.radius = 1)
    {k : ℕ} (hk : 2 ≤ k) (hdeg : (k : ℤ) ∈ T.degenerateModes) (b a₂ a₃ a₄ : ℂ) (θ : ℝ) :
    T.cexKappa k b - ‖T.cexAk k‖ -
        ‖T.cexW2k k b - T.modeMultiplier (2 * k) * a₂‖ -
        ‖T.cexW3k k - T.modeMultiplier (3 * k) * a₃‖ -
        ‖T.cexW4k k b - T.modeMultiplier (4 * k) * a₄‖ ≤
      T.thirdOrderWobble (cexBaseTerrain k b) θ +
        T.idealWobble
          (fun z ↦ (a₂ * z ^ (2 * k) + a₃ * z ^ (3 * k) + a₄ * z ^ (4 * k)).re) θ := by
  rw [T.thirdOrderWobble_plus_cancel_eq hr hk hdeg b a₂ a₃ a₄ θ]
  have hre_ge : ∀ (z : ℂ) (φ : ℝ), -‖z‖ ≤ (z * rot φ).re := fun z φ ↦ by
    have h1 := neg_abs_le (z * rot φ).re
    have h2 : |(z * rot φ).re| ≤ ‖z * rot φ‖ := Complex.abs_re_le_norm _
    rw [norm_mul, norm_rot, mul_one] at h2
    linarith
  linarith [hre_ge (T.cexAk k) ((k : ℝ) * θ),
    hre_ge (T.cexW2k k b - T.modeMultiplier (2 * k) * a₂) ((2 * k : ℕ) * θ),
    hre_ge (T.cexW3k k - T.modeMultiplier (3 * k) * a₃) ((3 * k : ℕ) * θ),
    hre_ge (T.cexW4k k b - T.modeMultiplier (4 * k) * a₄) ((4 * k : ℕ) * θ)]

theorem radialPerturb_eq (k : ℕ) (b z : ℂ) :
    radialPerturb k b z = (1 / 2) * (‖z‖ ^ 2 - 1) * (b * z ^ (2 * k)).re := rfl

theorem cexBaseTerrain_eq (k : ℕ) (b z : ℂ) :
    cexBaseTerrain k b z = (z ^ k).re + radialPerturb k b z := rfl

theorem RigidTable.tiltCoeffPlus_eq (T : RigidTable) (j : ℕ) :
    T.tiltCoeffPlus j =
      ((T.unitFoot .B - T.unitFoot .D) * (T.unitFoot .A ^ j - T.unitFoot .C ^ j) -
          (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B ^ j - T.unitFoot .D ^ j)) /
        (2 * Complex.I *
          ((star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im : ℂ)) :=
  rfl

theorem RigidTable.tiltCoeffMinus_eq (T : RigidTable) (j : ℕ) :
    T.tiltCoeffMinus j =
      ((T.unitFoot .B - T.unitFoot .D) * star (T.unitFoot .A ^ j - T.unitFoot .C ^ j) -
          (T.unitFoot .A - T.unitFoot .C) * star (T.unitFoot .B ^ j - T.unitFoot .D ^ j)) /
        (2 * Complex.I *
          ((star (T.unitFoot .A - T.unitFoot .C) * (T.unitFoot .B - T.unitFoot .D)).im : ℂ)) :=
  rfl

theorem RigidTable.xiPlus_eq (T : RigidTable) (k : ℕ) :
    T.xiPlus k = T.modeMultiplier ((k : ℤ) - 1) / star (T.modeMultiplier 2) := rfl

theorem RigidTable.xiMinus_eq (T : RigidTable) (k : ℕ) :
    T.xiMinus k = star (T.modeMultiplier ((k : ℤ) + 1)) / star (T.modeMultiplier 2) := rfl

theorem RigidTable.cexS_eq (T : RigidTable) (k : ℕ) :
    T.cexS k = T.modeMultiplier (2 * (k : ℤ) + 2) * star (T.xiPlus k) ^ 2 +
      2 * T.modeMultiplier (2 * (k : ℤ)) * star (T.xiPlus k) * T.xiMinus k +
      T.modeMultiplier (2 * (k : ℤ) - 2) * T.xiMinus k ^ 2 := rfl

theorem RigidTable.cexKappa_eq (T : RigidTable) (k : ℕ) (b : ℂ) :
    T.cexKappa k b = (1 / 8) * (b * T.cexS k).re := rfl

theorem RigidTable.cexAk_eq (T : RigidTable) (k : ℕ) :
    T.cexAk k = ((k : ℂ) / 4) * (2 * T.modeMultiplier ((k : ℤ) - 2) * T.xiPlus k * T.xiMinus k +
      star (T.modeMultiplier ((k : ℤ) - 2)) * star (T.xiMinus k) ^ 2) := rfl

theorem RigidTable.cexW2k_eq (T : RigidTable) (k : ℕ) (b : ℂ) :
    T.cexW2k k b = (b / 4) *
      (((‖T.xiPlus k‖ ^ 2 + ‖T.xiMinus k‖ ^ 2 : ℝ) : ℂ) * T.modeMultiplier (2 * (k : ℤ)) +
        T.xiPlus k * T.xiMinus k * T.modeMultiplier (2 * (k : ℤ) - 2) +
        star (T.xiPlus k) * star (T.xiMinus k) * T.modeMultiplier (2 * (k : ℤ) + 2)) := rfl

theorem RigidTable.cexW3k_eq (T : RigidTable) (k : ℕ) :
    T.cexW3k k = ((k : ℂ) / 4) * T.modeMultiplier ((k : ℤ) - 2) * T.xiPlus k ^ 2 := rfl

theorem RigidTable.cexW4k_eq (T : RigidTable) (k : ℕ) (b : ℂ) :
    T.cexW4k k b = (b / 8) * (T.xiPlus k ^ 2 * T.modeMultiplier (2 * (k : ℤ) - 2) +
      2 * T.xiPlus k * star (T.xiMinus k) * T.modeMultiplier (2 * (k : ℤ)) +
      star (T.xiMinus k) ^ 2 * T.modeMultiplier (2 * (k : ℤ) + 2)) := rfl

end Papers.arxiv_2004_09260
