module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07960.WeightedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2009_07960.Defs
public import Papers.arxiv_2009_07960.Linearization
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Basic

/-!
# Evans Function and Linear Stability of `m`-Spike Travelling Waves

This module formalizes the Evans matrices `M(z)` and `D`, the Evans function
`E(z) = det(D - M(z))`, exponential perturbation modes in `C_η(ℝ, ℂ^m)`, the linear stability
analysis of `m`-spike travelling waves (Definition D.3, Lemma D.4, and Appendix D,
`da-jd-kw-SIREV.tex:2431-2561`, of Avitabile, Davis, and Wedgwood, `arXiv:2009.07960v2`), and the
Hopf bifurcation problem (Problem E.2, `da-jd-kw-SIREV.tex:2619-2627`).

## Main declarations

- `strip`: vertical complex strip `𝔻_{a,b} = { z ∈ ℂ | a ≤ Re z ≤ b }`.
- `evansMatrix`, `evansDiag`, `evansFun`: Evans matrix `M(z)`, real diagonal matrix `D`, and
  Evans function `E(z) = det(D - M(z))` (eq. (D.7)).
- `expMode`, `realExpMode`, `constMode`: complex exponential modes `Φ e^{λ x}`, real-valued
  conjugate-pair modes `Φ e^{λ x} + Φ* e^{λ* x}`, and constant translational modes in
  `ExpWeightedMap η (Fin m → ℂ)`.
- `IsLinearlyStableTo`, `IsAsymptoticallyLinearlyStableTo`, `IsLinearlyStableFamily`,
  `IsAsymptoticallyLinearlyStableFamily`: literal single-perturbation and family notions of
  linear and asymptotic linear stability (Definition D.3).
- `linearVMOp_expMode`, `twStability_part1`: conjugacy symmetry of `M`, `D`, `E`, the eigenvalue
  identity `(L(Φ e^{λ x}))(x) = e^{λ x} (D - M(λ)) Φ`, and kernel mode existence (Lemma D.4
  Part 1).
- `evansFun_zero`, `twStability_part2`: translational zero mode `E(0) = 0` and neutral linear
  stability without asymptotic decay (Lemma D.4 Part 2).
- `realExpMode_bound_and_tendsto`, `twStability_part3_complex`,
  `twStability_part3_real_of_im_zero`, `twStability_part3_real_ray_of_phase`,
  `exists_rotated_eigenvector_nonvanishing_phase`: exponential decay bounds and sharp repaired
  asymptotic linear stability statements for left-half-plane roots (Lemma D.4 Part 3).
- `IsHopfPoint`, `IsHopfPoint.evansFun_neg_mul_I`: Hopf bifurcation equations (Problem E.2) and
  conjugate imaginary root property.
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology

/-! ### Vertical strip `𝔻_{a,b}`, Evans matrices `M(z)`, `D`, and Evans function `E(z)` -/

/-- Vertical strip `{ z ∈ ℂ | a ≤ z.re ∧ z.re ≤ b }`. -/
def strip (a b : ℝ) : Set ℂ :=
  { z : ℂ | a ≤ z.re ∧ z.re ≤ b }

lemma strip_def (a b : ℝ) : strip a b = { z : ℂ | a ≤ z.re ∧ z.re ≤ b } := by
  unfold strip; rfl

@[simp]
lemma mem_strip_iff (a b : ℝ) (z : ℂ) : z ∈ strip a b ↔ a ≤ z.re ∧ z.re ≤ b := by
  rw [strip_def]; rfl

lemma mem_strip_star_iff {a b : ℝ} {z : ℂ} : star z ∈ strip a b ↔ z ∈ strip a b := by
  simp [mem_strip_iff]

lemma mem_strip_of_mem_strip_zero {η : ℝ} (hη : 0 ≤ η) {z : ℂ} (hz : z ∈ strip (-η) 0) :
    z ∈ strip (-η) η := by
  rw [mem_strip_iff] at hz ⊢; exact ⟨hz.1, hz.2.trans hη⟩

/-- Evans matrix `M(z) ∈ ℂ^{m × m}` associated with an `m`-spike travelling wave `(c, T)`. -/
noncomputable def evansMatrix {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ (Real.exp (T j - T i) : ℂ) *
    ((if j < i then (1 : ℂ) else 0) +
      ∫ y in Set.Ioi (c * (T j - T i)),
        Complex.exp (-(z + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
          ((w y * psiKernel p c T i j y : ℝ) : ℂ))

lemma evansMatrix_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) :
    evansMatrix w p c T z = fun i j ↦ (Real.exp (T j - T i) : ℂ) *
      ((if j < i then (1 : ℂ) else 0) +
        ∫ y in Set.Ioi (c * (T j - T i)),
          Complex.exp (-(z + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
            ((w y * psiKernel p c T i j y : ℝ) : ℂ)) := by
  unfold evansMatrix; rfl

@[simp]
lemma evansMatrix_apply {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) (i j : Fin m) :
    evansMatrix w p c T z i j = (Real.exp (T j - T i) : ℂ) *
      ((if j < i then (1 : ℂ) else 0) +
        ∫ y in Set.Ioi (c * (T j - T i)),
          Complex.exp (-(z + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
            ((w y * psiKernel p c T i j y : ℝ) : ℂ)) := by
  rw [evansMatrix_def]

/-- Every entry of `M(0)` is real. -/
lemma evansMatrix_zero_eq_ofReal {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (i j : Fin m) :
    evansMatrix w p c T 0 i j = ((Real.exp (T j - T i) *
      ((if j < i then (1 : ℝ) else 0) +
        ∫ y in Set.Ioi (c * (T j - T i)),
          Real.exp (-(y / c)) * w y * psiKernel p c T i j y) : ℝ) : ℂ) := by
  rw [evansMatrix_apply, Complex.ofReal_mul, Complex.ofReal_add]; congr 1; congr 1
  · split_ifs <;> simp
  · have hcongr :
        (∫ y in Set.Ioi (c * (T j - T i)),
          Complex.exp (-(0 + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
            ((w y * psiKernel p c T i j y : ℝ) : ℂ)) =
        ∫ y in Set.Ioi (c * (T j - T i)),
          ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      have hexp : Complex.exp (-(0 + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) =
          ((Real.exp (-(y / c)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; simp [div_eq_inv_mul, mul_comm]
      rw [hexp, ← Complex.ofReal_mul]; congr 1; ring
    rw [hcongr]; exact integral_ofReal

/-- Diagonal Evans matrix `D = diag(D_1, ..., D_m)` with `D_i = ∑_k M_{ik}(0)`. -/
noncomputable def evansDiag {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i ↦ ∑ k : Fin m, evansMatrix w p c T 0 i k

lemma evansDiag_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) :
    evansDiag w p c T = Matrix.diagonal fun i ↦ ∑ k : Fin m, evansMatrix w p c T 0 i k := by
  unfold evansDiag; rfl

@[simp]
lemma evansDiag_apply {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (i j : Fin m) :
    evansDiag w p c T i j = if i = j then ∑ k : Fin m, evansMatrix w p c T 0 i k else 0 := by
  rw [evansDiag_def, Matrix.diagonal_apply]

/-- The diagonal Evans matrix `D` has purely real entries. -/
lemma evansDiag_eq_ofReal {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) :
    ∃ D₀ : Matrix (Fin m) (Fin m) ℝ, evansDiag w p c T = D₀.map Complex.ofReal := by
  refine ⟨Matrix.diagonal fun i ↦ ∑ k : Fin m, Real.exp (T k - T i) *
      ((if k < i then (1 : ℝ) else 0) +
        ∫ y in Set.Ioi (c * (T k - T i)),
          Real.exp (-(y / c)) * w y * psiKernel p c T i k y), ?_⟩
  ext i j; simp only [evansDiag_apply, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ evansMatrix_zero_eq_ofReal w p c T i k
  · simp

/-- Evans function `E(z) = det(D - M(z))` for an `m`-spike travelling wave. -/
noncomputable def evansFun {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) : ℂ :=
  (evansDiag w p c T - evansMatrix w p c T z).det

lemma evansFun_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) :
    evansFun w p c T z = (evansDiag w p c T - evansMatrix w p c T z).det := by
  unfold evansFun; rfl

/-! ### Exponential and translational perturbation modes in `C_η(ℝ, ℂ^m)` -/

private lemma exp_re_mul_le_exp_mul_abs {η : ℝ} {lam : ℂ} (hlam : lam ∈ strip (-η) η) (x : ℝ) :
    Real.exp (lam.re * x) ≤ Real.exp (η * |x|) := by
  rw [mem_strip_iff] at hlam; refine Real.exp_le_exp.mpr ?_
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_right hlam.2 hx
  · rw [abs_of_nonpos hx, mul_neg]; nlinarith [hlam.1]

private lemma exp_neg_mul_norm_smul_exp_le {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ}
    (hlam : lam ∈ strip (-η) η) (x : ℝ) :
    Real.exp (-η * |x|) * ‖Complex.exp (lam * (x : ℂ)) • Φ‖ ≤ ‖Φ‖ := by
  rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have hexp := exp_re_mul_le_exp_mul_abs hlam x
  have hcan : Real.exp (-η * |x|) * Real.exp (η * |x|) = 1 := by
    rw [← Real.exp_add, show -η * |x| + η * |x| = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-η * |x|)).le) (norm_nonneg Φ)
  linarith [show Real.exp (-η * |x|) * Real.exp (η * |x|) * ‖Φ‖ = ‖Φ‖ by
    linear_combination ‖Φ‖ * hcan]

/-- Exponential perturbation mode `x ↦ e^{λ x} Φ` in `C_η(ℝ, ℂ^m)` for `λ ∈ 𝔻_{-η,η}`. -/
noncomputable def expMode {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η) :
    ExpWeightedMap η (Fin m → ℂ) :=
  ExpWeightedMap.mkOfBound (fun x : ℝ ↦ Complex.exp (lam * (x : ℂ)) • Φ)
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const)) ‖Φ‖ (exp_neg_mul_norm_smul_exp_le Φ hlam)

@[simp]
lemma expMode_apply {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η)
    (x : ℝ) : expMode Φ hlam x = Complex.exp (lam * (x : ℂ)) • Φ := by
  unfold expMode; rw [ExpWeightedMap.mkOfBound_apply]

lemma norm_expMode_le {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η) :
    ‖expMode Φ hlam‖ ≤ ‖Φ‖ :=
  ExpWeightedMap.norm_le.mpr fun x ↦ by
    rw [expMode_apply]; exact exp_neg_mul_norm_smul_exp_le Φ hlam x

/-- Real-valued conjugate-pair exponential perturbation `x ↦ Φ e^{λ x} + Φ* e^{λ* x}` in
`C_η(ℝ, ℂ^m)`. -/
noncomputable def realExpMode {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ}
    (hlam : lam ∈ strip (-η) η) : ExpWeightedMap η (Fin m → ℂ) :=
  expMode Φ hlam + expMode (star Φ) (mem_strip_star_iff.mpr hlam)

@[simp]
lemma realExpMode_apply {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η)
    (x : ℝ) :
    realExpMode Φ hlam x =
      Complex.exp (lam * (x : ℂ)) • Φ + Complex.exp (star lam * (x : ℂ)) • star Φ := by
  unfold realExpMode; rw [ExpWeightedMap.add_apply, expMode_apply, expMode_apply]

/-- Every coordinate of `realExpMode Φ hlam x` equals `2 Re(Φ_i e^{λ x})`. -/
lemma realExpMode_eq_two_re {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η)
    (x : ℝ) (i : Fin m) :
    realExpMode Φ hlam x i = ((2 * (Φ i * Complex.exp (lam * (x : ℂ))).re : ℝ) : ℂ) := by
  rw [realExpMode_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, smul_eq_mul]
  have hstar : Complex.exp (star lam * (x : ℂ)) * star (Φ i) =
      star (Φ i * Complex.exp (lam * (x : ℂ))) := by
    rw [star_mul, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, mul_comm]
  rw [mul_comm (Complex.exp (lam * (x : ℂ))) (Φ i), hstar]
  simpa [two_mul] using Complex.add_conj (Φ i * Complex.exp (lam * (x : ℂ)))

lemma norm_realExpMode_apply_le {m : ℕ} {η : ℝ} (Φ : Fin m → ℂ) {lam : ℂ}
    (hlam : lam ∈ strip (-η) η) (x : ℝ) (i : Fin m) :
    ‖realExpMode Φ hlam x i‖ ≤ 2 * ‖Φ‖ * Real.exp (lam.re * x) := by
  rw [realExpMode_eq_two_re, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre := Complex.abs_re_le_norm (Φ i * Complex.exp (lam * (x : ℂ)))
  have hnorm : ‖Φ i * Complex.exp (lam * (x : ℂ))‖ ≤ ‖Φ‖ * Real.exp (lam.re * x) := by
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm Φ i) (Real.exp_pos _).le
  linarith

lemma smul_realExpMode {m : ℕ} {η : ℝ} (s : ℝ) (Φ : Fin m → ℂ) {lam : ℂ}
    (hlam : lam ∈ strip (-η) η) :
    (s : ℝ) • realExpMode Φ hlam = realExpMode ((s : ℂ) • Φ) hlam := by
  ext x i
  simp only [ExpWeightedMap.smul_apply, Pi.smul_apply, realExpMode_apply,
    Pi.add_apply, Pi.star_apply, smul_eq_mul, Complex.real_smul, Complex.star_def,
    map_mul, Complex.conj_ofReal]
  ring

/-- Constant translational perturbation `x ↦ (κ, ..., κ)` in `C_η(ℝ, ℂ^m)` for `η ≥ 0`. -/
noncomputable def constMode {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (κ : ℝ) :
    ExpWeightedMap η (Fin m → ℂ) :=
  expMode (lam := (0 : ℂ)) (fun _ : Fin m ↦ (κ : ℂ))
    (by rw [mem_strip_iff]; exact ⟨neg_nonpos.mpr hη, hη⟩)

@[simp]
lemma constMode_apply {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (κ : ℝ) (x : ℝ) (i : Fin m) :
    constMode hη κ x i = (κ : ℂ) := by
  unfold constMode; simp [expMode_apply]

/-! ### Linear and asymptotic linear stability definitions (Definition D.3) -/

/-- Literal single-perturbation linear stability of a travelling wave `(c, T)` with respect to
`φ ∈ C_η(ℝ, ℂ^m)`. -/
def IsLinearlyStableTo {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) : Prop :=
  linearVMOp h hc T φ = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ i : Fin m, ‖φ (-c * T i) i‖ < δ → ∀ x : ℝ, -c * T i < x → ‖φ x i‖ < ε

lemma isLinearlyStableTo_iff {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) :
    IsLinearlyStableTo h hc T φ ↔
      linearVMOp h hc T φ = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ i : Fin m, ‖φ (-c * T i) i‖ < δ →
          ∀ x : ℝ, -c * T i < x → ‖φ x i‖ < ε := by
  unfold IsLinearlyStableTo; rfl

/-- Literal single-perturbation asymptotic linear stability of `(c, T)` with respect to `φ`. -/
def IsAsymptoticallyLinearlyStableTo {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) : Prop :=
  IsLinearlyStableTo h hc T φ ∧ Tendsto (fun x : ℝ ↦ ‖φ x‖) atTop (𝓝 0)

lemma isAsymptoticallyLinearlyStableTo_iff {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) :
    IsAsymptoticallyLinearlyStableTo h hc T φ ↔
      IsLinearlyStableTo h hc T φ ∧ Tendsto (fun x : ℝ ↦ ‖φ x‖) atTop (𝓝 0) := by
  unfold IsAsymptoticallyLinearlyStableTo; rfl

/-- Uniform linear stability of a travelling wave `(c, T)` across a family `P` of perturbations
in `C_η(ℝ, ℂ^m)`. -/
def IsLinearlyStableFamily {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (P : Set (ExpWeightedMap η (Fin m → ℂ))) :
    Prop :=
  (∀ φ ∈ P, linearVMOp h hc T φ = 0) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ φ ∈ P, ∀ i : Fin m, ‖φ (-c * T i) i‖ < δ →
      ∀ x : ℝ, -c * T i < x → ‖φ x i‖ < ε

lemma isLinearlyStableFamily_iff {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (P : Set (ExpWeightedMap η (Fin m → ℂ))) :
    IsLinearlyStableFamily h hc T P ↔
      (∀ φ ∈ P, linearVMOp h hc T φ = 0) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ φ ∈ P, ∀ i : Fin m, ‖φ (-c * T i) i‖ < δ →
          ∀ x : ℝ, -c * T i < x → ‖φ x i‖ < ε := by
  unfold IsLinearlyStableFamily; rfl

lemma IsLinearlyStableFamily.to_mem {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} {h : CouplingHyp w p η}
    {c : ℝ} {hc : 0 < c} {T : Fin m → ℝ} {P : Set (ExpWeightedMap η (Fin m → ℂ))}
    (hP : IsLinearlyStableFamily h hc T P) {φ : ExpWeightedMap η (Fin m → ℂ)}
    (hφ : φ ∈ P) : IsLinearlyStableTo h hc T φ := by
  rw [isLinearlyStableFamily_iff] at hP; rw [isLinearlyStableTo_iff]
  exact ⟨hP.1 φ hφ, fun ε hε ↦ let ⟨δ, hδ, hstab⟩ := hP.2 ε hε; ⟨δ, hδ, hstab φ hφ⟩⟩

/-- Uniform asymptotic linear stability of `(c, T)` across a family `P` of perturbations. -/
def IsAsymptoticallyLinearlyStableFamily {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (P : Set (ExpWeightedMap η (Fin m → ℂ))) :
    Prop :=
  IsLinearlyStableFamily h hc T P ∧ ∀ φ ∈ P, Tendsto (fun x : ℝ ↦ ‖φ x‖) atTop (𝓝 0)

lemma isAsymptoticallyLinearlyStableFamily_iff {m : ℕ} {w p : ℝ → ℝ} {η : ℝ}
    (h : CouplingHyp w p η) {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ)
    (P : Set (ExpWeightedMap η (Fin m → ℂ))) :
    IsAsymptoticallyLinearlyStableFamily h hc T P ↔
      IsLinearlyStableFamily h hc T P ∧ ∀ φ ∈ P, Tendsto (fun x : ℝ ↦ ‖φ x‖) atTop (𝓝 0) := by
  unfold IsAsymptoticallyLinearlyStableFamily; rfl

lemma IsAsymptoticallyLinearlyStableFamily.to_mem {m : ℕ} {w p : ℝ → ℝ} {η : ℝ}
    {h : CouplingHyp w p η} {c : ℝ} {hc : 0 < c} {T : Fin m → ℝ}
    {P : Set (ExpWeightedMap η (Fin m → ℂ))}
    (hP : IsAsymptoticallyLinearlyStableFamily h hc T P)
    {φ : ExpWeightedMap η (Fin m → ℂ)} (hφ : φ ∈ P) :
    IsAsymptoticallyLinearlyStableTo h hc T φ := by
  rw [isAsymptoticallyLinearlyStableFamily_iff] at hP; rw [isAsymptoticallyLinearlyStableTo_iff]
  exact ⟨hP.1.to_mem hφ, hP.2 φ hφ⟩

/-! ### Conjugation symmetry and exponential eigenvalue identity (Lemma D.4 Part 1) -/

/-- Entrywise complex conjugation symmetry `M(z*) = M(z)*`. -/
lemma evansMatrix_conj {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) :
    evansMatrix w p c T (star z) = (evansMatrix w p c T z).map star := by
  ext i j
  simp only [evansMatrix_apply, Matrix.map_apply, Complex.star_def, map_mul, map_add,
    Complex.conj_ofReal]
  congr 1; congr 1
  · split_ifs <;> simp
  · symm; refine (integral_conj (X := ℝ) (𝕜 := ℂ)).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, map_neg, map_add,
      Complex.conj_ofReal, Complex.conj_ofReal]

/-- The diagonal Evans matrix `D` is invariant under entrywise complex conjugation. -/
lemma evansDiag_conj {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) :
    (evansDiag w p c T).map star = evansDiag w p c T := by
  ext i j; simp only [Matrix.map_apply, evansDiag_apply]
  split_ifs with hij
  · rw [Complex.star_def, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [evansMatrix_zero_eq_ofReal, Complex.conj_ofReal]
  · simp

/-- Conjugacy symmetry of the Evans function `E(z*) = E(z)*`. -/
lemma evansFun_conj {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (z : ℂ) :
    evansFun w p c T (star z) = star (evansFun w p c T z) := by
  rw [evansFun_def, evansFun_def, evansMatrix_conj]
  have hsub : evansDiag w p c T - (evansMatrix w p c T z).map star =
      (evansDiag w p c T - evansMatrix w p c T z).map (starRingEnd ℂ) := by
    ext i j; have hd := congr_fun (congr_fun (evansDiag_conj w p c T) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply] at hd ⊢
    nth_rw 1 [← hd]; rw [Complex.star_def, map_sub]
  rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

private lemma integrableOn_evans_integrand {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ}
    (h : CouplingHyp w p η) (hc : 0 < c) (T : Fin m → ℝ) {z : ℂ} (hz : z ∈ strip (-η) η)
    (i j : Fin m) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-(z + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
        ((w y * psiKernel p c T i j y : ℝ) : ℂ)) (Set.Ioi (c * (T j - T i))) volume := by
  rcases exists_psiKernel_uniform_bound h hc T with ⟨K, hK0, hK⟩
  refine (h.exp_abs_mul_abs_w_integrable.const_mul K).integrableOn.mono' ?_ ?_
  · have hreal : ContinuousOn (fun y : ℝ ↦ w y * psiKernel p c T i j y)
        (Set.Ioi (c * (T j - T i))) :=
      h.w_cont.continuousOn.mul ((continuousOn_psiKernel h hc T i j).mono Set.Ioi_subset_Ici_self)
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hreal)).aestronglyMeasurable
          measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : c * (T j - T i) ≤ y := (Set.mem_Ioi.mp hy).le
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hre : (-(z + ((1 / c : ℝ) : ℂ)) * (y : ℂ)).re = -(y / c) + (-z).re * y := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, Complex.add_im, mul_zero, sub_zero]; ring
    rw [hre, Real.exp_add]
    have hz_star : -z ∈ strip (-η) η := by
      rw [mem_strip_iff] at hz ⊢; simp only [Complex.neg_re]
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hexp_z := exp_re_mul_le_exp_mul_abs hz_star y
    have hpsi := hK i j y hy0
    rw [show Real.exp (-(y / c)) * Real.exp ((-z).re * y) * (|w y| * |psiKernel p c T i j y|) =
        (Real.exp (-(y / c)) * |psiKernel p c T i j y|) * (Real.exp ((-z).re * y) * |w y|) by ring]
    exact mul_le_mul hpsi (mul_le_mul_of_nonneg_right hexp_z (abs_nonneg (w y))) (by positivity) hK0

/-- Fundamental eigenvalue identity `(L(Φ e^{λ x}))(x) = e^{λ x} (D - M(λ)) Φ`. -/
theorem linearVMOp_expMode {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) (Φ : Fin m → ℂ) {lam : ℂ} (hlam : lam ∈ strip (-η) η) (x : ℝ) :
    linearVMOp h hc T (expMode Φ hlam) x =
      Complex.exp (lam * (x : ℂ)) •
        ((evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ) := by
  ext i; rw [linearVMOp_apply, linearVMFun_def]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    evansDiag_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  have hdiag : (∑ j : Fin m,
      (if i = j then (∑ k : Fin m, evansMatrix w p c T 0 i k) * Φ j else 0)) =
      ∑ j : Fin m, evansMatrix w p c T 0 i j * Φ i := by
    rw [Finset.sum_eq_single i]
    · simp [Finset.sum_mul]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag, (Finset.sum_sub_distrib _ _).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero_strip : (0 : ℂ) ∈ strip (-η) η := by rw [mem_strip_iff]; simp [h.eta_pos.le]
  have hint0 := integrableOn_evans_integrand h hc T hzero_strip i j
  have hintl := integrableOn_evans_integrand h hc T hlam i j
  have hexp_split : ∀ y : ℝ,
      ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
        (expMode Φ hlam x i - expMode Φ hlam (x - y) j) =
      Complex.exp (lam * (x : ℂ)) *
        ((Complex.exp (-(0 + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
            ((w y * psiKernel p c T i j y : ℝ) : ℂ)) * Φ i -
          (Complex.exp (-(lam + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
            ((w y * psiKernel p c T i j y : ℝ) : ℂ)) * Φ j) := fun y ↦ by
    simp only [expMode_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_exp]
    have h1 : Complex.exp (-(0 + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) =
        Complex.exp ((-(y / c) : ℝ) : ℂ) := by congr 1; simp [div_eq_inv_mul]
    have h2 : Complex.exp (lam * (x : ℂ)) * Complex.exp (-(lam + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) =
        Complex.exp ((-(y / c) : ℝ) : ℂ) * Complex.exp (lam * ((x : ℂ) - (y : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp [div_eq_inv_mul]; ring
    rw [h1]; calc
      Complex.exp ((-(y / c) : ℝ) : ℂ) * (w y : ℂ) * (psiKernel p c T i j y : ℂ) *
          (Complex.exp (lam * (x : ℂ)) * Φ i - Complex.exp (lam * ((x : ℂ) - (y : ℂ))) * Φ j)
          = Complex.exp (lam * (x : ℂ)) *
              (Complex.exp ((-(y / c) : ℝ) : ℂ) *
                ((w y : ℂ) * (psiKernel p c T i j y : ℂ)) * Φ i) -
            (Complex.exp (lam * (x : ℂ)) *
              Complex.exp (-(lam + ((1 / c : ℝ) : ℂ)) * (y : ℂ))) *
              ((w y : ℂ) * (psiKernel p c T i j y : ℂ)) * Φ j := by rw [h2]; ring
      _ = Complex.exp (lam * (x : ℂ)) *
            ((Complex.exp ((-(y / c) : ℝ) : ℂ) *
                ((w y : ℂ) * (psiKernel p c T i j y : ℂ))) * Φ i -
              (Complex.exp (-(lam + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
                ((w y : ℂ) * (psiKernel p c T i j y : ℂ))) * Φ j) := by ring
  have hint_eq :
      (∫ y in Set.Ioi (c * (T j - T i)),
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
          (expMode Φ hlam x i - expMode Φ hlam (x - y) j)) =
      Complex.exp (lam * (x : ℂ)) *
        ((∫ y in Set.Ioi (c * (T j - T i)),
            Complex.exp (-(0 + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
              ((w y * psiKernel p c T i j y : ℝ) : ℂ)) * Φ i -
          (∫ y in Set.Ioi (c * (T j - T i)),
            Complex.exp (-(lam + ((1 / c : ℝ) : ℂ)) * (y : ℂ)) *
              ((w y * psiKernel p c T i j y : ℝ) : ℂ)) * Φ j) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp_split), integral_const_mul,
      integral_sub (hint0.mul_const (Φ i)) (hintl.mul_const (Φ j)),
      integral_mul_const, integral_mul_const]
  rw [hint_eq, evansMatrix_apply, evansMatrix_apply]
  have hfirst : (if j < i then expMode Φ hlam x i - expMode Φ hlam x j else 0) =
      Complex.exp (lam * (x : ℂ)) *
        ((if j < i then (1 : ℂ) else 0) * Φ i - (if j < i then (1 : ℂ) else 0) * Φ j) := by
    split_ifs <;> simp [expMode_apply, mul_sub]
  rw [hfirst]; ring

private lemma mulVec_conj_eq_zero {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (lam : ℂ)
    {Φ : Fin m → ℂ} (hker : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0) :
    (evansDiag w p c T - evansMatrix w p c T (star lam)).mulVec (star Φ) = 0 := by
  ext i; have hi := congr_fun hker i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.zero_apply] at hi ⊢
  have hconj : star (∑ j : Fin m,
      (evansDiag w p c T i j - evansMatrix w p c T lam i j) * Φ j) = 0 := by rw [hi, star_zero]
  rw [star_sum] at hconj; refine Eq.trans ?_ hconj
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : star (evansDiag w p c T i j) = evansDiag w p c T i j := by
    simpa [Matrix.map_apply] using congr_fun (congr_fun (evansDiag_conj w p c T) i) j
  rw [star_mul', star_sub, evansMatrix_conj, Matrix.map_apply, hd]; rfl

/-- Part 1 of the travelling-wave stability lemma (Lemma D.4): if `λ ∈ 𝔻_{-η,η}` is a
root of `E`, then `λ*` is also a root of `E` and there is a nonzero eigenvector
`Φ ∈ ker(D - M(λ))` such that `Φ e^{λ x}, Φ* e^{λ* x} ∈ ker L`. -/
theorem twStability_part1 {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) η) (he : evansFun w p c T lam = 0) :
    evansFun w p c T (star lam) = 0 ∧
      ∃ Φ : Fin m → ℂ, Φ ≠ 0 ∧
        (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0 ∧
        linearVMOp h hc T (expMode Φ hlam) = 0 ∧
        linearVMOp h hc T (expMode (star Φ) (mem_strip_star_iff.mpr hlam)) = 0 := by
  refine ⟨by rw [evansFun_conj, he, star_zero], ?_⟩
  rw [evansFun_def, ← Matrix.exists_mulVec_eq_zero_iff] at he
  rcases he with ⟨Φ, hΦ_ne, hker⟩
  refine ⟨Φ, hΦ_ne, hker, ?_, ?_⟩
  · ext x i; rw [linearVMOp_expMode, hker, smul_zero, ExpWeightedMap.zero_apply]
  · ext x i
    rw [linearVMOp_expMode, mulVec_conj_eq_zero w p c T lam hker, smul_zero,
      ExpWeightedMap.zero_apply]

/-! ### Translational zero mode (Lemma D.4 Part 2) -/

/-- `0` is always a root of the Evans function `E` for `m > 0`, with constant eigenvector
`(1, ..., 1)`. -/
theorem evansFun_zero {m : ℕ} (hm : 0 < m) (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) :
    evansFun w p c T 0 = 0 := by
  rw [evansFun_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ : Fin m ↦ (1 : ℂ), fun h0 ↦ by simpa using congr_fun h0 ⟨0, hm⟩, funext fun i ↦ ?_⟩
  simp [Matrix.mulVec, dotProduct, evansDiag_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq (Finset.univ : Finset (Fin m)) i]

/-- Part 2 of the travelling-wave stability lemma (Lemma D.4): `E(0) = 0` and `(c, T)` is
linearly stable (uniformly across `κ ∈ ℝ`), but not asymptotically linearly stable, to nonzero
constant translational perturbations `x ↦ (κ, ..., κ)`. -/
theorem twStability_part2 {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (hm : 0 < m) (T : Fin m → ℝ) :
    evansFun w p c T 0 = 0 ∧
      IsLinearlyStableFamily h hc T { constMode h.eta_pos.le κ | κ : ℝ } ∧
      ∀ κ : ℝ, κ ≠ 0 →
        IsLinearlyStableTo h hc T (constMode h.eta_pos.le κ) ∧
        ¬ IsAsymptoticallyLinearlyStableTo h hc T (constMode h.eta_pos.le κ) := by
  have hker_const : ∀ κ : ℝ, linearVMOp h hc T (constMode h.eta_pos.le κ) = 0 := fun κ ↦ by
    ext x i; unfold constMode; rw [linearVMOp_expMode]
    have hvec : (evansDiag w p c T - evansMatrix w p c T 0).mulVec (fun _ : Fin m ↦ (κ : ℂ)) =
        0 := by
      ext j; simp [Matrix.mulVec, dotProduct, evansDiag_apply, Finset.sum_sub_distrib,
        Finset.sum_ite_eq (Finset.univ : Finset (Fin m)) j, ← Finset.sum_mul]
    rw [hvec, smul_zero, ExpWeightedMap.zero_apply]
  have hfam : IsLinearlyStableFamily h hc T { constMode h.eta_pos.le κ | κ : ℝ } := by
    rw [isLinearlyStableFamily_iff]
    refine ⟨by rintro _ ⟨κ, rfl⟩; exact hker_const κ, fun ε hε ↦ ⟨ε, hε, ?_⟩⟩
    rintro _ ⟨κ, rfl⟩ i hinit x _; simpa using hinit
  refine ⟨evansFun_zero hm w p c T, hfam, fun κ hκ ↦ ⟨hfam.to_mem ⟨κ, rfl⟩, ?_⟩⟩
  let φ₀ : ExpWeightedMap η (Fin m → ℂ) := constMode h.eta_pos.le κ
  change ¬ IsAsymptoticallyLinearlyStableTo h hc T φ₀
  rw [isAsymptoticallyLinearlyStableTo_iff]; rintro ⟨_, htend⟩
  have hnorm_const : (fun x : ℝ ↦ ‖φ₀ x‖) = fun _ : ℝ ↦ |κ| := by
    ext x; refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg κ)).mpr fun i ↦ by simp [φ₀, Complex.norm_real]
    · simpa [φ₀, Complex.norm_real] using norm_le_pi_norm (φ₀ x) ⟨0, hm⟩
  rw [hnorm_const] at htend
  exact abs_ne_zero.mpr hκ (tendsto_nhds_unique htend tendsto_const_nhds).symm

/-! ### Left-half-plane roots and repaired asymptotic stability (Lemma D.4 Part 3) -/

private lemma linearVMOp_realExpMode_eq_zero {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ}
    (h : CouplingHyp w p η) (hc : 0 < c) (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) η)
    {Φ : Fin m → ℂ} (hker : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0) :
    linearVMOp h hc T (realExpMode Φ hlam) = 0 := by
  unfold realExpMode; rw [map_add]
  have h1 : linearVMOp h hc T (expMode Φ hlam) = 0 := by
    ext x i; rw [linearVMOp_expMode, hker, smul_zero, ExpWeightedMap.zero_apply]
  have h2 : linearVMOp h hc T (expMode (star Φ) (mem_strip_star_iff.mpr hlam)) = 0 := by
    ext x i; rw [linearVMOp_expMode, mulVec_conj_eq_zero w p c T lam hker, smul_zero,
      ExpWeightedMap.zero_apply]
  rw [h1, h2, add_zero]

/-- Exponential decay bound (eq. (D.8)) and amplitude stability for real-valued
conjugate-pair modes `Φ e^{λ x} + Φ* e^{λ* x}` when `λ ∈ 𝔻_{-η,0}` has `Re λ < 0`. -/
theorem realExpMode_bound_and_tendsto {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η)
    (hc : 0 < c) (hm : 0 < m) (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) 0)
    (hre : lam.re < 0) {Φ : Fin m → ℂ}
    (hker : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0) :
    let hlam_strip := mem_strip_of_mem_strip_zero h.eta_pos.le hlam
    let K := 2 * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ Real.exp (-c * T j * lam.re))
    linearVMOp h hc T (realExpMode Φ hlam_strip) = 0 ∧
      (∀ (i : Fin m) (x : ℝ), -c * T i ≤ x →
        ‖realExpMode Φ hlam_strip x i‖ ≤ 2 * ‖Φ‖ * Real.exp (lam.re * x) ∧
        2 * ‖Φ‖ * Real.exp (lam.re * x) ≤ K * ‖Φ‖) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ Ψ : Fin m → ℂ, ‖Ψ‖ < δ →
        ∀ (i : Fin m) (x : ℝ), -c * T i < x → ‖realExpMode Ψ hlam_strip x i‖ < ε) ∧
      Tendsto (fun x : ℝ ↦ ‖realExpMode Φ hlam_strip x‖) atTop (𝓝 0) := by
  intro hlam_strip K
  have hK_pos : 0 < K := by
    have h0 := Finset.le_sup' (f := fun j ↦ Real.exp (-c * T j * lam.re))
      (Finset.mem_univ ⟨0, hm⟩)
    have hexp0 : 0 < Real.exp (-c * T ⟨0, hm⟩ * lam.re) := Real.exp_pos _
    dsimp only [K]; linarith
  have hbound : ∀ (Ψ : Fin m → ℂ) (i : Fin m) (x : ℝ), -c * T i ≤ x →
      ‖realExpMode Ψ hlam_strip x i‖ ≤ 2 * ‖Ψ‖ * Real.exp (lam.re * x) ∧
        2 * ‖Ψ‖ * Real.exp (lam.re * x) ≤ K * ‖Ψ‖ := fun Ψ i x hx ↦ by
    refine ⟨norm_realExpMode_apply_le Ψ hlam_strip x i, ?_⟩
    have hexp_le : Real.exp (lam.re * x) ≤ Real.exp (-c * T i * lam.re) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsup := Finset.le_sup' (f := fun j ↦ Real.exp (-c * T j * lam.re)) (Finset.mem_univ i)
    have hK_ge : 2 * Real.exp (lam.re * x) ≤ K := by dsimp only [K]; linarith
    have hmul := mul_le_mul_of_nonneg_right hK_ge (norm_nonneg Ψ)
    linarith [show 2 * ‖Ψ‖ * Real.exp (lam.re * x) = 2 * Real.exp (lam.re * x) * ‖Ψ‖ by ring]
  refine ⟨linearVMOp_realExpMode_eq_zero h hc T hlam_strip hker, hbound Φ, ?_, ?_⟩
  · intro ε hε; refine ⟨ε / K, div_pos hε hK_pos, fun Ψ hΨ i x hx ↦ ?_⟩
    have hle := (hbound Ψ i x hx.le).1.trans (hbound Ψ i x hx.le).2
    have hlt : K * ‖Ψ‖ < K * (ε / K) := mul_lt_mul_of_pos_left hΨ hK_pos
    rw [mul_div_cancel₀ _ hK_pos.ne'] at hlt; exact hle.trans_lt hlt
  · refine squeeze_zero (g := fun x : ℝ ↦ 2 * ‖Φ‖ * Real.exp (lam.re * x))
      (fun _ ↦ norm_nonneg _) (fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
        norm_realExpMode_apply_le Φ hlam_strip x i) ?_
    have ht : Tendsto (fun x : ℝ ↦ lam.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hre tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * ‖Φ‖)

/-- Sharp Part 3 (complex eigenmodes): for any root `λ ∈ 𝔻_{-η,0}` with `Re λ < 0`, `(c, T)` is
asymptotically linearly stable across the complex kernel eigenmode family
`{ Φ e^{λ x} | Φ ∈ ker(D - M(λ)) }` with `δ = ε`. -/
theorem twStability_part3_complex {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η)
    (hc : 0 < c) (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) 0) (hre : lam.re < 0) :
    let hlam_strip := mem_strip_of_mem_strip_zero h.eta_pos.le hlam
    IsAsymptoticallyLinearlyStableFamily h hc T
      { expMode Φ hlam_strip |
        (Φ : Fin m → ℂ) (_ : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0) } := by
  intro hlam_strip
  rw [isAsymptoticallyLinearlyStableFamily_iff, isLinearlyStableFamily_iff]
  refine ⟨⟨?_, fun ε hε ↦ ⟨ε, hε, ?_⟩⟩, ?_⟩
  · rintro _ ⟨Φ, hker, rfl⟩; ext x i
    rw [linearVMOp_expMode, hker, smul_zero, ExpWeightedMap.zero_apply]
  · rintro _ ⟨Φ, _, rfl⟩ i hinit x hx
    simp only [expMode_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hinit ⊢
    have hexp : Real.exp (lam.re * x) ≤ Real.exp (lam.re * (-c * T i)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg (Φ i))).trans_lt hinit
  · rintro _ ⟨Φ, _, rfl⟩
    refine squeeze_zero (g := fun x : ℝ ↦ ‖Φ‖ * Real.exp (lam.re * x))
      (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      simp only [expMode_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm Φ i) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · have ht : Tendsto (fun x : ℝ ↦ lam.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hre tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ‖Φ‖

/-- Sharp Part 3 (real negative eigenvalues): for any real root `λ ∈ [-η, 0)` (`Im λ = 0`),
`(c, T)` is asymptotically linearly stable across `{ Φ e^{λ x} + Φ* e^{λ* x} | Φ ∈ ker(D - M(λ)) }`
with `δ = ε`. -/
theorem twStability_part3_real_of_im_zero {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η)
    (hc : 0 < c) (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) 0) (hre : lam.re < 0)
    (him : lam.im = 0) :
    let hlam_strip := mem_strip_of_mem_strip_zero h.eta_pos.le hlam
    IsAsymptoticallyLinearlyStableFamily h hc T
      { realExpMode Φ hlam_strip |
        (Φ : Fin m → ℂ) (_ : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0) } := by
  intro hlam_strip
  have hstar_lam : star lam = lam := Complex.ext rfl (by simp [him])
  rw [isAsymptoticallyLinearlyStableFamily_iff, isLinearlyStableFamily_iff]
  refine ⟨⟨by rintro _ ⟨Φ, hker, rfl⟩; exact linearVMOp_realExpMode_eq_zero h hc T hlam_strip hker,
    fun ε hε ↦ ⟨ε, hε, ?_⟩⟩, ?_⟩
  · rintro _ ⟨Φ, _, rfl⟩ i hinit x hx
    have hval : ∀ t : ℝ, ‖realExpMode Φ hlam_strip t i‖ =
        Real.exp (lam.re * t) * ‖Φ i + star (Φ i)‖ := fun t ↦ by
      simp only [realExpMode_apply, hstar_lam, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, ← mul_add, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hval (-c * T i)] at hinit; rw [hval x]
    have hexp : Real.exp (lam.re * x) ≤ Real.exp (lam.re * (-c * T i)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_lt hinit
  · rintro _ ⟨Φ, _, rfl⟩
    refine squeeze_zero (g := fun x : ℝ ↦ 2 * ‖Φ‖ * Real.exp (lam.re * x))
      (fun _ ↦ norm_nonneg _) (fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
        norm_realExpMode_apply_le Φ hlam_strip x i) ?_
    have ht : Tendsto (fun x : ℝ ↦ lam.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hre tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * ‖Φ‖)

/-- Sharp Part 3 (oscillatory eigenmode rays): for any root `λ ∈ 𝔻_{-η,0}` with `Re λ < 0` and
any `Φ ∈ ker(D - M(λ))` whose initial phase `Re(Φ_i e^{-λ c T_i})` does not vanish on nonzero
coordinates, `(c, T)` is asymptotically linearly stable along the real ray
`{ s • (Φ e^{λ x} + Φ* e^{λ* x}) | s ∈ ℝ }`. -/
theorem twStability_part3_real_ray_of_phase {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ}
    (h : CouplingHyp w p η) (hc : 0 < c) (T : Fin m → ℝ) {lam : ℂ} (hlam : lam ∈ strip (-η) 0)
    (hre : lam.re < 0) {Φ : Fin m → ℂ}
    (hker : (evansDiag w p c T - evansMatrix w p c T lam).mulVec Φ = 0)
    (hphase : ∀ i : Fin m, Φ i ≠ 0 →
      (Φ i * Complex.exp (-lam * ((c * T i : ℝ) : ℂ))).re ≠ 0) :
    let hlam_strip := mem_strip_of_mem_strip_zero h.eta_pos.le hlam
    IsAsymptoticallyLinearlyStableFamily h hc T
      { (s : ℝ) • realExpMode Φ hlam_strip | s : ℝ } := by
  intro hlam_strip
  rw [isAsymptoticallyLinearlyStableFamily_iff, isLinearlyStableFamily_iff]
  refine ⟨⟨by rintro _ ⟨s, rfl⟩; rw [← algebraMap_smul ℂ s, map_smul,
      linearVMOp_realExpMode_eq_zero h hc T hlam_strip hker, smul_zero], ?_⟩, ?_⟩
  · intro ε hε
    let a : Fin m → ℝ := fun i ↦ |2 * (Φ i * Complex.exp (-lam * ((c * T i : ℝ) : ℂ))).re|
    let b : Fin m → ℝ := fun i ↦ 2 * ‖Φ i‖ * Real.exp (-c * T i * lam.re)
    let r : Fin m → ℝ := fun i ↦ if Φ i = 0 then 1 else b i / a i
    let R : ℝ := 1 + ∑ i : Fin m, r i
    have hr_nonneg : ∀ i : Fin m, 0 ≤ r i := fun i ↦ by
      dsimp only [r]; split_ifs with hΦi
      · exact zero_le_one
      · exact div_nonneg (by dsimp only [b]; positivity)
          (abs_pos.mpr (mul_ne_zero two_ne_zero (hphase i hΦi))).le
    have hR_pos : 0 < R := by
      have : 0 ≤ ∑ i : Fin m, r i := Finset.sum_nonneg fun i _ ↦ hr_nonneg i
      dsimp only [R]; linarith
    refine ⟨ε / R, div_pos hε hR_pos, ?_⟩
    rintro _ ⟨s, rfl⟩ i hinit x hx
    simp only [ExpWeightedMap.smul_apply, Pi.smul_apply, Complex.real_smul] at hinit ⊢
    by_cases hΦi : Φ i = 0
    · have hzero : realExpMode Φ hlam_strip x i = 0 := by
        rw [realExpMode_eq_two_re, hΦi]; simp
      rw [hzero, mul_zero, norm_zero]; exact hε
    · have ha_pos : 0 < a i := abs_pos.mpr (mul_ne_zero two_ne_zero (hphase i hΦi))
      have hinit_eq : ‖(s : ℂ) * realExpMode Φ hlam_strip (-c * T i) i‖ = |s| * a i := by
        rw [realExpMode_eq_two_re, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul]; congr 1; dsimp only [a]; congr 2
        simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring_nf
      rw [hinit_eq] at hinit
      have hr_le_R : b i / a i ≤ R := by
        have hri := Finset.single_le_sum (fun j _ ↦ hr_nonneg j) (Finset.mem_univ i)
        dsimp only [R, r] at hri ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hΦi] at hri; linarith
      have hx_norm : ‖(s : ℂ) * realExpMode Φ hlam_strip x i‖ ≤ |s| * b i := by
        rw [realExpMode_eq_two_re, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hre_le : |(Φ i * Complex.exp (lam * (x : ℂ))).re| ≤
            ‖Φ i‖ * Real.exp (lam.re * x) :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero])
        have hexp_le : Real.exp (lam.re * x) ≤ Real.exp (-c * T i * lam.re) :=
          Real.exp_le_exp.mpr (by nlinarith)
        dsimp only [b]; nlinarith [norm_nonneg (Φ i)]
      have hs_lt : |s| < ε / (R * a i) := by
        rw [lt_div_iff₀ (mul_pos hR_pos ha_pos)]
        have h1 : |s| * a i * R < (ε / R) * R := mul_lt_mul_of_pos_right hinit hR_pos
        rw [div_mul_cancel₀ _ hR_pos.ne'] at h1
        linarith [show |s| * (R * a i) = |s| * a i * R by ring]
      have hbi_le : b i ≤ R * a i := (div_le_iff₀ ha_pos).mp hr_le_R
      calc
        ‖(s : ℂ) * realExpMode Φ hlam_strip x i‖ ≤ |s| * b i := hx_norm
        _ ≤ |s| * (R * a i) := mul_le_mul_of_nonneg_left hbi_le (abs_nonneg s)
        _ < (ε / (R * a i)) * (R * a i) :=
            mul_lt_mul_of_pos_right hs_lt (mul_pos hR_pos ha_pos)
        _ = ε := div_mul_cancel₀ _ (mul_pos hR_pos ha_pos).ne'
  · rintro _ ⟨s, rfl⟩
    refine squeeze_zero (g := fun x : ℝ ↦ |s| * (2 * ‖Φ‖) * Real.exp (lam.re * x))
      (fun _ ↦ norm_nonneg _) (fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simp only [ExpWeightedMap.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        have h1 := norm_realExpMode_apply_le Φ hlam_strip x i; nlinarith [abs_nonneg s]) ?_
    have ht : Tendsto (fun x : ℝ ↦ lam.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hre tendsto_id
    simpa [mul_assoc] using (Real.tendsto_exp_atBot.comp ht).const_mul (|s| * (2 * ‖Φ‖))

/-- Every nonzero complex vector `Φ₀ : Fin m → ℂ` admits a unit-modulus phase rotation
`Φ = e^{i θ} Φ₀` whose initial phases `Re(Φ_i e^{-λ c T_i})` are nonzero on every nonzero
coordinate. -/
theorem exists_rotated_eigenvector_nonvanishing_phase {m : ℕ} (lam : ℂ) (c : ℝ) (T : Fin m → ℝ)
    {Φ₀ : Fin m → ℂ} (hΦ₀ : Φ₀ ≠ 0) :
    ∃ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) • Φ₀ ≠ 0 ∧
      ∀ i : Fin m, (Complex.exp ((θ : ℂ) * Complex.I) • Φ₀) i ≠ 0 →
        ((Complex.exp ((θ : ℂ) * Complex.I) • Φ₀) i *
          Complex.exp (-lam * ((c * T i : ℝ) : ℂ))).re ≠ 0 := by
  let z : Fin m → ℂ := fun i ↦ Φ₀ i * Complex.exp (-lam * ((c * T i : ℝ) : ℂ))
  let bad : Fin m → Set ℝ := fun i ↦
    { θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) | (Complex.exp ((θ : ℂ) * Complex.I) * z i).re = 0 }
  have hsub : ∀ i : Fin m, Φ₀ i ≠ 0 → (bad i).Subsingleton := by
    intro i hΦi θ₁ hθ₁ θ₂ hθ₂
    have hz_ne : z i ≠ 0 := mul_ne_zero hΦi (Complex.exp_ne_zero _)
    have hre1 : Real.cos θ₁ * (z i).re - Real.sin θ₁ * (z i).im = 0 := by
      have := hθ₁.2; rw [Complex.exp_mul_I] at this
      simpa [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this
    have hre2 : Real.cos θ₂ * (z i).re - Real.sin θ₂ * (z i).im = 0 := by
      have := hθ₂.2; rw [Complex.exp_mul_I] at this
      simpa [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im] using this
    have hcos1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ₁.1.1, Real.pi_pos], hθ₁.1.2⟩
    have hcos2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ₂.1.1, Real.pi_pos], hθ₂.1.2⟩
    have hre_ne : (z i).re ≠ 0 := fun hzr ↦ by
      rw [hzr, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hre1
      rcases hre1 with hsin | hzi
      · linarith [Real.sin_pos_of_pos_of_lt_pi hθ₁.1.1 (by linarith [hθ₁.1.2, Real.pi_pos])]
      · exact hz_ne (Complex.ext hzr hzi)
    have htan : Real.tan θ₁ = Real.tan θ₂ := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos1.ne' hcos2.ne']
      refine mul_right_cancel₀ hre_ne ?_
      linear_combination Real.sin θ₁ * hre2 - Real.sin θ₂ * hre1
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [hθ₁.1.1, Real.pi_pos], hθ₁.1.2⟩
      ⟨by linarith [hθ₂.1.1, Real.pi_pos], hθ₂.1.2⟩ htan
  have hfin : (⋃ (i : Fin m) (_ : Φ₀ i ≠ 0), bad i).Finite :=
    Set.finite_iUnion fun i ↦ Set.finite_iUnion fun hΦi ↦ (hsub i hΦi).finite
  have hinf : (Set.Ioo (0 : ℝ) (Real.pi / 2) \ ⋃ (i : Fin m) (_ : Φ₀ i ≠ 0), bad i).Infinite :=
    (Set.Ioo_infinite (half_pos Real.pi_pos)).sdiff hfin
  rcases hinf.nonempty with ⟨θ, hθ_mem, hθ_not_bad⟩
  refine ⟨θ, fun hzero ↦ hΦ₀ (funext fun i ↦ ?_), fun i hi hre0 ↦ ?_⟩
  · have hi := congr_fun hzero i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero,
      Complex.exp_ne_zero, false_or] at hi
    exact hi
  · have hΦi : Φ₀ i ≠ 0 := fun h0 ↦ hi (by simp [Pi.smul_apply, h0])
    apply hθ_not_bad
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hΦi, ⟨hθ_mem, ?_⟩⟩⟩
    have hassoc : Complex.exp ((θ : ℂ) * Complex.I) * z i =
        (Complex.exp ((θ : ℂ) * Complex.I) • Φ₀) i *
          Complex.exp (-lam * ((c * T i : ℝ) : ℂ)) := by
      simp [z, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hassoc]; exact hre0

/-! ### Hopf bifurcation problem (Problem E.2) -/

/-- Hopf bifurcation problem (Problem E.2): a parameter tuple `(c, T, β_HB, ω_HB)` with `c > 0`,
`T_0 = 0`, `T_0 < ⋯ < T_{m-1}`, left-limit threshold crossings `ν((c T_i)^-; c, T, β_HB) = 1`,
and a purely imaginary root `E(i ω_HB; c, T, β_HB) = 0`. -/
def IsHopfPoint (w : ℝ → ℝ) (pFamily : ℝ → ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) (βHB ωHB : ℝ) : Prop :=
  0 < c ∧
  StrictMono T ∧
  T ⟨0, hm⟩ = 0 ∧
  (∀ i : Fin m,
    Tendsto (fun μ : ℝ ↦ nuProfile w (pFamily βHB) I c T (c * T i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
  evansFun w (pFamily βHB) c T ((ωHB : ℂ) * Complex.I) = 0

lemma isHopfPoint_iff (w : ℝ → ℝ) (pFamily : ℝ → ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) (βHB ωHB : ℝ) :
    IsHopfPoint w pFamily I hm c T βHB ωHB ↔
      0 < c ∧ StrictMono T ∧ T ⟨0, hm⟩ = 0 ∧
      (∀ i : Fin m,
        Tendsto (fun μ : ℝ ↦ nuProfile w (pFamily βHB) I c T (c * T i - μ))
          (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
      evansFun w (pFamily βHB) c T ((ωHB : ℂ) * Complex.I) = 0 := by
  unfold IsHopfPoint; rfl

/-- At a Hopf bifurcation point `(c, T, β_HB, ω_HB)`, the conjugate `-i ω_HB` is also a root
of the Evans function `E`. -/
theorem IsHopfPoint.evansFun_neg_mul_I {w : ℝ → ℝ} {pFamily : ℝ → ℝ → ℝ} {I : ℝ} {m : ℕ}
    {hm : 0 < m} {c : ℝ} {T : Fin m → ℝ} {βHB ωHB : ℝ}
    (hH : IsHopfPoint w pFamily I hm c T βHB ωHB) :
    evansFun w (pFamily βHB) c T (((-ωHB : ℝ) : ℂ) * Complex.I) = 0 := by
  rw [isHopfPoint_iff] at hH
  have hconj : (((-ωHB : ℝ) : ℂ) * Complex.I) = star ((ωHB : ℂ) * Complex.I) := by
    simp [mul_comm]
  rw [hconj, evansFun_conj, hH.2.2.2.2, star_zero]

end Papers.arxiv_2009_07960
