/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, Robin Delabays, "System Size
   Identification from Sinusoidal Probing in Diffusive Complex Networks", arXiv:2009.03824 (v1),
   https://arxiv.org/abs/2009.03824, DOI: https://doi.org/10.1088/2632-072X/abebd3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_03824.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sinusoidal Probing Responses, Spectral Bounds, and System Size Estimators

Formalization of Section 3.1 of Tyloo and Delabays (`arXiv:2009.03824v1`), deriving the
closed-form modal response (Equation (7)), the zero-mode separation (Equation (8)), the
Moore–Penrose pseudoinverse asymptotic trajectory (Equations (9)–(10)) with explicit
algebraic-connectivity transient and frequency error bounds, the amplitude–phase form
(Equations (11)–(12)), the period-average system size estimator (Equation (13)) and its
convergence bound, the peak-to-peak amplitude estimator (Equation (14), Section 3.1 Remark) and
its low-frequency limit `ω₀ → 0⁺`, and stroboscopic equilibrium recovery (Equation (15)) at
integer multiples of the probing period.

## Main declarations

- **Modal integral & closed-form probing response (Equations (6)–(7))**:
  `integral_exp_mul_sin`, `linearModalResponse_probingSignal`.
- **Zero-mode separation (Equation (8))**: `sinusoidalResponse_eq_zeroMode_add`,
  `existsUnique_laplacian_eigenvalue_zero`, `symmEigenvector_zeroMode_prod`.
- **Spectral pseudoinverse & asymptotic approximation (Equations (9)–(10))**:
  `isHermitian_pinv_apply_eq_sum`, `abs_sinusoidalResponse_sub_asymptoticResponse_le`.
- **Amplitude–phase representation (Equations (11)–(12))**:
  `asymptoticResponse_eq_sin_phaseGeneral`, `asymptoticResponse_eq_sin_phase_of_pos`,
  `isHermitian_laplacian_pinv_diag_pos`, `asymptoticResponse_eq_sin_phase_diag`.
- **System size estimators (Equations (13)–(14))**:
  `periodAverage_asymptoticResponse`, `sizeEstimate_periodAverage_asymptoticResponse`,
  `abs_periodAverage_sinusoidalResponse_sub_le`, `altSizeEstimate_asymptoticResponse`,
  `altSizeEstimate_asymptoticResponse_le`, `tendsto_altSizeEstimate_nhdsWithin_zero`.
- **Stroboscopic equilibrium recovery (Equation (15))**: `stroboscopic_asymptoticResponse`,
  `stroboscopic_absoluteState`.

## Source correspondence

Corresponds to `N_inference.tex` (`arXiv:2009.03824v1`), Section 3.1 (Equations (6)–(15) and the
Section 3.1 Remark). See `README.md` (`## Formalization Notes`) for the weight-balance condition,
single-argument `arctan` branch analysis, and symmetric weighted-Laplacian regime.
-/

public section

open scoped Matrix BigOperators
open PaperLib

namespace Papers.arxiv_2009_03824

/-! ### 1. Exponential-Sinusoidal Integral & Closed-Form Response (Equation (7)) -/

private theorem hasDerivAt_exp_mul (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (Real.exp (c * s) * c) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).exp

private theorem hasDerivAt_sin_mul (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) (Real.cos (c * s) * c) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).sin

private theorem hasDerivAt_cos_mul (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (c * x)) (-Real.sin (c * s) * c) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).cos

private theorem hasDerivAt_exp_mul_sin_antideriv (lam ω₀ s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        (Real.exp (lam * x) * (lam * Real.sin (ω₀ * x) - ω₀ * Real.cos (ω₀ * x)) + ω₀) /
          (lam ^ 2 + ω₀ ^ 2))
      (((Real.exp (lam * s) * lam) * (lam * Real.sin (ω₀ * s) - ω₀ * Real.cos (ω₀ * s)) +
        Real.exp (lam * s) *
          (lam * (Real.cos (ω₀ * s) * ω₀) - ω₀ * (-Real.sin (ω₀ * s) * ω₀))) /
        (lam ^ 2 + ω₀ ^ 2))
      s :=
  (((hasDerivAt_exp_mul lam s).mul
    (((hasDerivAt_sin_mul ω₀ s).const_mul lam).sub
      ((hasDerivAt_cos_mul ω₀ s).const_mul ω₀))).add_const ω₀).div_const _

/-- Fundamental modal integral `∫_0^t e^{λ s} sin(ω₀ s) ds` for `λ^2 + ω₀^2 ≠ 0`. -/
theorem integral_exp_mul_sin {lam ω₀ : ℝ} (hdenom : lam ^ 2 + ω₀ ^ 2 ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * Real.sin (ω₀ * s) =
      (Real.exp (lam * t) * (lam * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) + ω₀) /
        (lam ^ 2 + ω₀ ^ 2) := by
  let F : ℝ → ℝ := fun x ↦
    (Real.exp (lam * x) * (lam * Real.sin (ω₀ * x) - ω₀ * Real.cos (ω₀ * x)) + ω₀) /
      (lam ^ 2 + ω₀ ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (lam * s) * Real.sin (ω₀ * s)) s := by
    intro s _
    convert hasDerivAt_exp_mul_sin_antideriv lam ω₀ s using 1
    field_simp [hdenom]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s) * Real.sin (ω₀ * s))
      MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    simp
  rw [hF0, sub_zero]

/-- Closed-form linear modal response to single-node sinusoidal probing `b_{i₀}(t) = b₀ sin(ω₀ t)`
(Equations (6)–(7)). -/
theorem linearModalResponse_probingSignal {V : Type*} [Fintype V] [DecidableEq V]
    (ev : V → ℝ) (u v : V → V → ℝ) (i₀ : V) (b₀ : ℝ) {ω₀ : ℝ} (hω : ω₀ ≠ 0)
    (j : V) (t : ℝ) :
    linearModalResponse ev u v (probingSignal i₀ b₀ ω₀) j t =
      sinusoidalResponse ev u v b₀ ω₀ i₀ j t := by
  rw [linearModalResponse_def, sinusoidalResponse_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [modalCoeff_def]
  have hsum : ∀ s : ℝ,
      (∑ k : V, v α k * probingSignal i₀ b₀ ω₀ k s) = v α i₀ * (b₀ * Real.sin (ω₀ * s)) := by
    intro s
    rw [Finset.sum_eq_single i₀]
    · rw [probingSignal_self]
    · intro k _ hk
      rw [probingSignal_of_ne hk, mul_zero]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  simp_rw [hsum]
  have hfac :
      (∫ s in (0 : ℝ)..t, Real.exp (ev α * s) * (v α i₀ * (b₀ * Real.sin (ω₀ * s)))) =
        (v α i₀ * b₀) * ∫ s in (0 : ℝ)..t, Real.exp (ev α * s) * Real.sin (ω₀ * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hdenom : ev α ^ 2 + ω₀ ^ 2 ≠ 0 := by
    have hω2 : 0 < ω₀ ^ 2 := sq_pos_of_ne_zero hω
    have hev2 : 0 ≤ ev α ^ 2 := sq_nonneg (ev α)
    linarith
  rw [hfac, integral_exp_mul_sin hdenom t]
  have hexp : Real.exp (-(ev α * t)) * Real.exp (ev α * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : -ev α * t = -(ev α * t) := neg_mul (ev α) t
  calc
    Real.exp (-ev α * t) *
        ((v α i₀ * b₀) *
          ((Real.exp (ev α * t) * (ev α * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) + ω₀) /
            (ev α ^ 2 + ω₀ ^ 2))) * u α j
      = ((Real.exp (-(ev α * t)) * Real.exp (ev α * t)) *
          (v α i₀ * u α j * b₀) * (ev α * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) +
          Real.exp (-ev α * t) * (v α i₀ * u α j * b₀ * ω₀)) / (ev α ^ 2 + ω₀ ^ 2) := by
        rw [← hneg]
        ring
    _ = (v α i₀ * u α j * b₀) / (ev α ^ 2 + ω₀ ^ 2) *
          (ev α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-ev α * t) - ω₀ * Real.cos (ω₀ * t)) := by
        rw [hexp, one_mul]
        ring

/-! ### 2. Zero-Mode Separation (Equation (8)) -/

/-- Isolation of the zero-eigenvalue mode `α₀` (`λ_{α₀} = 0`, `v_{α₀,i} u_{α₀,j} = 1 / n`) in
`sinusoidalResponse` (Equation (8)). -/
theorem sinusoidalResponse_eq_zeroMode_add {V : Type*} [Fintype V] [DecidableEq V]
    {ev : V → ℝ} {u v : V → V → ℝ} {b₀ ω₀ : ℝ} (hω : ω₀ ≠ 0) {α₀ : V}
    (hev₀ : ev α₀ = 0) {i j : V}
    (hprod₀ : v α₀ i * u α₀ j = 1 / (Fintype.card V : ℝ))
    (t : ℝ) :
    sinusoidalResponse ev u v b₀ ω₀ i j t =
      b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
        ∑ α ∈ Finset.univ.erase α₀, (v α i * u α j * b₀) / (ev α ^ 2 + ω₀ ^ 2) *
          (ev α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-ev α * t) - ω₀ * Real.cos (ω₀ * t)) := by
  rw [sinusoidalResponse_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀)]
  congr 1
  rw [hev₀, hprod₀]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_mul,
    neg_zero, Real.exp_zero, mul_one]
  field_simp [hω]

/-- For a connected weighted graph `X`, `X.laplacian` has a unique zero eigenvalue index. -/
theorem existsUnique_laplacian_eigenvalue_zero {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected)
    (hJ : X.laplacian.IsHermitian) :
    ∃! α₀ : V, hJ.eigenvalues α₀ = 0 := by
  have hmult : X.laplacian.charpoly.rootMultiplicity 0 = 1 :=
    X.rootMultiplicity_zero_charpoly_laplacian_eq_one hconn
  rw [← Polynomial.count_roots, hJ.roots_charpoly_eq_eigenvalues, Multiset.count_map] at hmult
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, eq_comm (a := (0 : ℝ))] at hmult
  rw [← Finset.filter_val, Finset.card_val] at hmult
  obtain ⟨α₀, hα₀⟩ := Finset.card_eq_one.mp hmult
  refine ⟨α₀, ?_, ?_⟩
  · have hmem : α₀ ∈ Finset.univ.filter (fun α : V ↦ hJ.eigenvalues α = 0) := by
      rw [hα₀]; exact Finset.mem_singleton_self α₀
    exact (Finset.mem_filter.mp hmem).2
  · intro α hα
    have hmem : α ∈ Finset.univ.filter (fun β : V ↦ hJ.eigenvalues β = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
    rw [hα₀] at hmem
    exact Finset.mem_singleton.mp hmem

/-- For a connected weighted graph `X` on a nonempty vertex set, any zero-eigenvalue orthonormal
eigenvector `symmEigenvector hJ α₀` is constant with `u_{α₀,i} u_{α₀,j} = 1 / |V|`. -/
theorem symmEigenvector_zeroMode_prod {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected)
    (hJ : X.laplacian.IsHermitian) {α₀ : V} (hα₀ : hJ.eigenvalues α₀ = 0) (i j : V) :
    symmEigenvector hJ α₀ i * symmEigenvector hJ α₀ j = 1 / (Fintype.card V : ℝ) := by
  let u : V → ℝ := symmEigenvector hJ α₀
  have hu_eq : u = ⇑(hJ.eigenvectorBasis α₀) := funext fun k ↦ symmEigenvector_def hJ α₀ k
  have heig : X.laplacian *ᵥ u = 0 := by
    rw [hu_eq, hJ.mulVec_eigenvectorBasis α₀, hα₀, zero_smul]
  have hquad : u ⬝ᵥ (X.laplacian *ᵥ u) = 0 := by
    rw [heig, dotProduct_zero]
  have hconst : ∀ a b : V, u a = u b := (X.laplacian_quad_eq_zero_iff_const hconn u).mp hquad
  have hnorm : ∑ k : V, u k ^ 2 = 1 := by
    have hn : ‖hJ.eigenvectorBasis α₀‖ ^ 2 = 1 := by
      rw [hJ.eigenvectorBasis.orthonormal.1 α₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Real.norm_eq_abs, sq_abs, hu_eq] using hn
  have hsum_const : ∑ k : V, u k ^ 2 = (Fintype.card V : ℝ) * u i ^ 2 := by
    have hterm : ∀ k : V, u k ^ 2 = u i ^ 2 := fun k ↦ by rw [hconst k i]
    simp [hterm]
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : u i ^ 2 = 1 / (Fintype.card V : ℝ) := by
    rw [hsum_const] at hnorm
    field_simp [hcard_ne]
    linarith
  change u i * u j = 1 / (Fintype.card V : ℝ)
  rw [hconst j i, ← sq, hsq]

/-! ### 3. Spectral Moore–Penrose Pseudoinverse & Asymptotic Bound (Equations (9)–(10)) -/

private lemma symmEigenvector_sum_sq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (i : V) :
    ∑ α : V, symmEigenvector hJ α i ^ 2 = 1 := by
  let U : Matrix V V ℝ := (hJ.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hJ.eigenvectorUnitary
  have hii := congrArg (fun M : Matrix V V ℝ ↦ M i i) hUU
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, RCLike.star_def,
    conj_trivial, U, Matrix.IsHermitian.eigenvectorUnitary_apply] at hii
  simpa only [symmEigenvector_def, sq] using hii

private lemma sum_abs_symmEigenvector_mul_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (S : Finset V) (i j : V) :
    ∑ α ∈ S, |symmEigenvector hJ α i| * |symmEigenvector hJ α j| ≤ 1 := by
  calc
    ∑ α ∈ S, |symmEigenvector hJ α i| * |symmEigenvector hJ α j|
      ≤ ∑ α : V, |symmEigenvector hJ α i| * |symmEigenvector hJ α j| :=
        Finset.sum_le_univ_sum_of_nonneg fun α ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ ∑ α : V, (symmEigenvector hJ α i ^ 2 + symmEigenvector hJ α j ^ 2) / 2 := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have hsq : 0 ≤ (|symmEigenvector hJ α i| - |symmEigenvector hJ α j|) ^ 2 := sq_nonneg _
        rw [← sq_abs (symmEigenvector hJ α i), ← sq_abs (symmEigenvector hJ α j)]
        linarith
    _ = ((∑ α : V, symmEigenvector hJ α i ^ 2) + (∑ α : V, symmEigenvector hJ α j ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ = 1 := by
        rw [symmEigenvector_sum_sq_eq_one hJ i, symmEigenvector_sum_sq_eq_one hJ j]
        norm_num

/-- Spectral expansion of the Moore–Penrose pseudoinverse `J.pinv` of a real symmetric matrix `J`:
`J^†_{ij} = ∑_{λ_α ≠ 0} (u_{α,i} u_{α,j}) / λ_α`. -/
theorem isHermitian_pinv_apply_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (i j : V) :
    J.pinv i j =
      ∑ α ∈ Finset.univ.filter (fun α ↦ hJ.eigenvalues α ≠ 0),
        (symmEigenvector hJ α i * symmEigenvector hJ α j) / hJ.eigenvalues α := by
  let U : Matrix V V ℝ := (hJ.eigenvectorUnitary : Matrix V V ℝ)
  let dInv : V → ℝ := fun α ↦ if hJ.eigenvalues α = 0 then 0 else (hJ.eigenvalues α)⁻¹
  let D : Matrix V V ℝ := Matrix.diagonal hJ.eigenvalues
  let Dp : Matrix V V ℝ := Matrix.diagonal dInv
  let G : Matrix V V ℝ := U * Dp * star U
  have hJ_spec : J = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hJ.spectral_theorem
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self hJ.eigenvectorUnitary
  have hDDpD : D * Dp * D = D := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : hJ.eigenvalues a = 0
      · simp [D, Dp, dInv, ha]
      · simp [D, Dp, dInv, ha]
    · simp [D, Dp, hab]
  have hDpDDp : Dp * D * Dp = Dp := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : hJ.eigenvalues a = 0
      · simp [D, Dp, dInv, ha]
      · simp [D, Dp, dInv, ha]
    · simp [D, Dp, hab]
  have hDDp_herm : (D * Dp).IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [D, Dp]
    · simp [D, Dp, hab, Ne.symm hab]
  have hDpD_herm : (Dp * D).IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [D, Dp]
    · simp [D, Dp, hab, Ne.symm hab]
  have hJG : J * G = U * (D * Dp) * star U := by
    calc
      J * G = (U * D * star U) * (U * Dp * star U) := by rw [hJ_spec]
      _ = U * (D * (star U * U) * Dp) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dp) * star U := by rw [hU_star, Matrix.mul_one]
  have hGJ : G * J = U * (Dp * D) * star U := by
    calc
      G * J = (U * Dp * star U) * (U * D * star U) := by rw [hJ_spec]
      _ = U * (Dp * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Dp * D) * star U := by rw [hU_star, Matrix.mul_one]
  have hMP : Matrix.IsMoorePenroseInverse J G := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        J * G * J = (U * (D * Dp) * star U) * (U * D * star U) := by rw [hJG, hJ_spec]
        _ = U * (D * Dp * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * Dp * D) * star U := by rw [hU_star, Matrix.mul_one]
        _ = J := by rw [hDDpD, hJ_spec]
    · calc
        G * J * G = (U * (Dp * D) * star U) * (U * Dp * star U) := by rw [hGJ]
        _ = U * (Dp * D * (star U * U) * Dp) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Dp * D * Dp) * star U := by rw [hU_star, Matrix.mul_one]
        _ = G := by rw [hDpDDp]
    · rw [hJG, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hDDp_herm.eq]
      simp only [Matrix.mul_assoc]
    · rw [hGJ, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hDpD_herm.eq]
      simp only [Matrix.mul_assoc]
  have hpinv : J.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  rw [hpinv]
  simp only [G, Dp, U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.star_def,
    conj_trivial, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.IsHermitian.eigenvectorUnitary_apply, ← symmEigenvector_def]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : hJ.eigenvalues α = 0
  · simp [dInv, hα]
  · simp only [dInv, hα, ne_eq, not_false_eq_true, ↓reduceIte, div_eq_mul_inv]
    ring

/-- Quantitative error bound between the exact sinusoidal response (Equation (7)) and the
asymptotic pseudoinverse approximation (Equations (9)–(10)) in terms of algebraic connectivity `λ₂`:
`|δ_j^i(t) - δ̃_j^i(t)| ≤ |b₀| (ω₀^2 / (λ₂ (λ₂^2 + ω₀^2)) + ω₀ (e^{-λ₂ t} + 1) / (λ₂^2 + ω₀^2))`. -/
theorem abs_sinusoidalResponse_sub_asymptoticResponse_le {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hJ : X.laplacian.IsHermitian) (b₀ : ℝ) {ω₀ : ℝ} (hω : 0 < ω₀) (i j : V)
    {t : ℝ} (ht : 0 ≤ t) :
    let lam₂ := X.algebraicConnectivity
    |sinusoidalResponse hJ.eigenvalues (symmEigenvector hJ) (symmEigenvector hJ) b₀ ω₀ i j t -
        asymptoticResponse X.laplacian b₀ ω₀ i j t| ≤
      |b₀| *
        (ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
          ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2)) := by
  dsimp only
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let lam₂ := X.algebraicConnectivity
  have hlam₂_pos : 0 < lam₂ := X.algebraicConnectivity_pos hconn hcard
  have hlam₂_sq_pos : 0 < lam₂ ^ 2 + ω₀ ^ 2 := by positivity
  have hlam₂_denom_pos : 0 < lam₂ * (lam₂ ^ 2 + ω₀ ^ 2) := mul_pos hlam₂_pos hlam₂_sq_pos
  obtain ⟨α₀, hα₀, hα₀_uniq⟩ := existsUnique_laplacian_eigenvalue_zero X hconn hJ
  have hprod₀ := symmEigenvector_zeroMode_prod X hconn hJ hα₀ i j
  have hfilter_eq :
      Finset.univ.filter (fun α : V ↦ hJ.eigenvalues α ≠ 0) = Finset.univ.erase α₀ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
    exact ⟨fun hne₀ hEq ↦ hne₀ (hEq ▸ hα₀), fun hneα hEq0 ↦ hneα (hα₀_uniq α hEq0)⟩
  rw [sinusoidalResponse_eq_zeroMode_add hω.ne' hα₀ hprod₀ t, asymptoticResponse_def,
    isHermitian_pinv_apply_eq_sum hJ i j, hfilter_eq]
  set u := symmEigenvector hJ
  set lam := hJ.eigenvalues
  set M : ℝ :=
    ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
      ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2)
  have hdiff_eq :
      b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
        ∑ α ∈ Finset.univ.erase α₀, (u α i * u α j * b₀) / (lam α ^ 2 + ω₀ ^ 2) *
          (lam α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam α * t) - ω₀ * Real.cos (ω₀ * t)) -
        (b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
          (∑ α ∈ Finset.univ.erase α₀, (u α i * u α j) / lam α) * b₀ * Real.sin (ω₀ * t)) =
      ∑ α ∈ Finset.univ.erase α₀,
        (u α i * u α j * b₀) *
          (-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
            ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2)) := by
    rw [Finset.sum_mul, Finset.sum_mul, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hlam_ne : lam α ≠ 0 := fun h0 ↦ hα_ne (hα₀_uniq α h0)
    have hsq_ne : lam α ^ 2 + ω₀ ^ 2 ≠ 0 := by positivity
    field_simp [hlam_ne, hsq_ne]
    ring
  rw [hdiff_eq]
  have hterm_le : ∀ α ∈ Finset.univ.erase α₀,
      |(u α i * u α j * b₀) *
          (-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
            ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2))| ≤
        (|b₀| * M) * (|u α i| * |u α j|) := by
    intro α hα
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hlam_ne : lam α ≠ 0 := fun h0 ↦ hα_ne (hα₀_uniq α h0)
    have hlam_ge : lam₂ ≤ lam α := X.algebraicConnectivity_le_of_eigenvalue_ne_zero hlam_ne
    have hlam_pos : 0 < lam α := lt_of_lt_of_le hlam₂_pos hlam_ge
    have hsq_ge : lam₂ ^ 2 + ω₀ ^ 2 ≤ lam α ^ 2 + ω₀ ^ 2 := by nlinarith
    have hsq_pos : 0 < lam α ^ 2 + ω₀ ^ 2 := lt_of_lt_of_le hlam₂_sq_pos hsq_ge
    have hdenom_ge : lam₂ * (lam₂ ^ 2 + ω₀ ^ 2) ≤ lam α * (lam α ^ 2 + ω₀ ^ 2) :=
      mul_le_mul hlam_ge hsq_ge hlam₂_sq_pos.le hlam_pos.le
    have hdenom_pos : 0 < lam α * (lam α ^ 2 + ω₀ ^ 2) := mul_pos hlam_pos hsq_pos
    have hexp_le : Real.exp (-lam α * t) ≤ Real.exp (-lam₂ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hbr_le :
        |-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
            ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2)| ≤ M := by
      have htri1 := abs_add_le
        (-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t))
        (ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2))
      have hterm1 :
          |-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t)| ≤
            ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) := by
        rw [abs_mul, abs_neg, abs_of_pos (div_pos (sq_pos_of_ne_zero hω.ne') hdenom_pos)]
        calc
          ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2)) * |Real.sin (ω₀ * t)|
            ≤ ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                (div_nonneg (sq_nonneg _) hdenom_pos.le)
          _ = ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2)) := mul_one _
          _ ≤ ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) hlam₂_denom_pos hdenom_ge
      have hterm2 :
          |ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2)| ≤
            ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos hω, abs_of_pos hsq_pos]
        have hsub_le : |Real.exp (-lam α * t) - Real.cos (ω₀ * t)| ≤ Real.exp (-lam₂ * t) + 1 := by
          calc
            |Real.exp (-lam α * t) - Real.cos (ω₀ * t)|
              ≤ |Real.exp (-lam α * t)| + |Real.cos (ω₀ * t)| := abs_sub _ _
            _ = Real.exp (-lam α * t) + |Real.cos (ω₀ * t)| := by
                rw [abs_of_pos (Real.exp_pos _)]
            _ ≤ Real.exp (-lam₂ * t) + 1 := add_le_add hexp_le (Real.abs_cos_le_one _)
        calc
          ω₀ * |Real.exp (-lam α * t) - Real.cos (ω₀ * t)| / (lam α ^ 2 + ω₀ ^ 2)
            ≤ ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam α ^ 2 + ω₀ ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsub_le hω.le) hsq_pos.le
          _ ≤ ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg hω.le (by positivity)) hlam₂_sq_pos hsq_ge
      exact htri1.trans (add_le_add hterm1 hterm2)
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |u α i| * |u α j| * |b₀| *
          |-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
            ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2)|
        ≤ |u α i| * |u α j| * |b₀| * M :=
          mul_le_mul_of_nonneg_left hbr_le (by positivity)
      _ = (|b₀| * M) * (|u α i| * |u α j|) := by ring
  have hM_nonneg : 0 ≤ M := by positivity
  calc
    |∑ α ∈ Finset.univ.erase α₀,
        (u α i * u α j * b₀) *
          (-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
            ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2))|
      ≤ ∑ α ∈ Finset.univ.erase α₀,
          |(u α i * u α j * b₀) *
            (-(ω₀ ^ 2 / (lam α * (lam α ^ 2 + ω₀ ^ 2))) * Real.sin (ω₀ * t) +
              ω₀ * (Real.exp (-lam α * t) - Real.cos (ω₀ * t)) / (lam α ^ 2 + ω₀ ^ 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.univ.erase α₀, (|b₀| * M) * (|u α i| * |u α j|) :=
        Finset.sum_le_sum hterm_le
    _ = (|b₀| * M) * ∑ α ∈ Finset.univ.erase α₀, |u α i| * |u α j| := by
        rw [← Finset.mul_sum]
    _ ≤ (|b₀| * M) * 1 :=
        mul_le_mul_of_nonneg_left
          (sum_abs_symmEigenvector_mul_le_one hJ (Finset.univ.erase α₀) i j)
          (mul_nonneg (abs_nonneg _) hM_nonneg)
    _ = |b₀| * M := mul_one _

/-! ### 4. Amplitude–Phase Representation (Equations (11)–(12)) -/

/-- Sign-unrestricted amplitude–phase representation of `asymptoticResponse` (Equations (11)–(12)):
`δ̃_j^i(t) = b₀ / (n ω₀) + C_{ij} sin(ω₀ t - φ^{gen}_{ij})`, valid for all `J^†_{ij} ∈ ℝ`. -/
theorem asymptoticResponse_eq_sin_phaseGeneral {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ : ℝ) {ω₀ : ℝ} (hω : ω₀ ≠ 0) (i j : V) (t : ℝ) :
    asymptoticResponse J b₀ ω₀ i j t =
      b₀ / ((Fintype.card V : ℝ) * ω₀) +
        responseAmplitude J b₀ ω₀ i j *
          Real.sin (ω₀ * t - responsePhaseGeneral J ω₀ i j) := by
  have hne : Nonempty V := ⟨i⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [asymptoticResponse_def, responseAmplitude_def, responsePhaseGeneral_def]
  set x : ℝ := J.pinv i j * (Fintype.card V : ℝ) * ω₀
  set r : ℝ := Real.sqrt (x ^ 2 + 1)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsin :
      Real.sin (ω₀ * t - (Real.pi / 2 - Real.arctan x)) =
        x / r * Real.sin (ω₀ * t) - 1 / r * Real.cos (ω₀ * t) := by
    rw [Real.sin_sub, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan,
      Real.cos_arctan]
    have h1x : 1 + x ^ 2 = x ^ 2 + 1 := add_comm 1 (x ^ 2)
    simp only [r, h1x]
    ring
  rw [hsin]
  have hcancel : r * (x / r * Real.sin (ω₀ * t) - 1 / r * Real.cos (ω₀ * t)) =
      x * Real.sin (ω₀ * t) - Real.cos (ω₀ * t) := by
    field_simp [hr_ne]
  calc
    b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
        J.pinv i j * b₀ * Real.sin (ω₀ * t)
      = b₀ / ((Fintype.card V : ℝ) * ω₀) +
          b₀ / ((Fintype.card V : ℝ) * ω₀) * (x * Real.sin (ω₀ * t) - Real.cos (ω₀ * t)) := by
        dsimp only [x]
        field_simp [hn_ne, hω]
        ring
    _ = b₀ / ((Fintype.card V : ℝ) * ω₀) +
          b₀ / ((Fintype.card V : ℝ) * ω₀) * r *
            (x / r * Real.sin (ω₀ * t) - 1 / r * Real.cos (ω₀ * t)) := by
        rw [← hcancel]
        ring

/-- Paper amplitude–phase formula (Equations (11)–(12)) using `responsePhase` when
`0 < J^†_{ij} n ω₀`. -/
theorem asymptoticResponse_eq_sin_phase_of_pos {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ ω₀ : ℝ) (i j : V)
    (hpos : 0 < J.pinv i j * (Fintype.card V : ℝ) * ω₀) (t : ℝ) :
    asymptoticResponse J b₀ ω₀ i j t =
      b₀ / ((Fintype.card V : ℝ) * ω₀) +
        responseAmplitude J b₀ ω₀ i j *
          Real.sin (ω₀ * t - responsePhase J ω₀ i j) := by
  have hω : ω₀ ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hphase : responsePhase J ω₀ i j = responsePhaseGeneral J ω₀ i j := by
    rw [responsePhase_def, responsePhaseGeneral_def, Real.arctan_inv_of_pos hpos]
  rw [hphase]
  exact asymptoticResponse_eq_sin_phaseGeneral J b₀ hω i j t

/-- For a connected weighted graph `X` on at least two vertices, every diagonal entry of the
Laplacian Moore–Penrose pseudoinverse is strictly positive: `0 < X.laplacian.pinv i i`. -/
theorem isHermitian_laplacian_pinv_diag_pos {V : Type*} [Fintype V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hJ : X.laplacian.IsHermitian) (i : V) :
    0 < X.laplacian.pinv i i := by
  classical
  have hne : Nonempty V := ⟨i⟩
  let lam₂ := X.algebraicConnectivity
  have hlam₂_pos : 0 < lam₂ := X.algebraicConnectivity_pos hconn hcard
  obtain ⟨α₀, hα₀, hα₀_uniq⟩ := existsUnique_laplacian_eigenvalue_zero X hconn hJ
  have hprod₀ := symmEigenvector_zeroMode_prod X hconn hJ hα₀ i i
  rw [isHermitian_pinv_apply_eq_sum hJ i i]
  simp_rw [← sq]
  set S := Finset.univ.filter (fun α : V ↦ hJ.eigenvalues α ≠ 0)
  have hnonneg : ∀ α ∈ S, 0 ≤ symmEigenvector hJ α i ^ 2 / hJ.eigenvalues α := by
    intro α hα
    have hlam_ne : hJ.eigenvalues α ≠ 0 := (Finset.mem_filter.mp hα).2
    have hlam_pos : 0 < hJ.eigenvalues α :=
      lt_of_lt_of_le hlam₂_pos (X.algebraicConnectivity_le_of_eigenvalue_ne_zero hlam_ne)
    exact div_nonneg (sq_nonneg _) hlam_pos.le
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) (fun hzero ↦ ?_)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
  have hu_sq_zero : ∀ α ∈ Finset.univ.erase α₀, symmEigenvector hJ α i ^ 2 = 0 := by
    intro α hα
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hlam_ne : hJ.eigenvalues α ≠ 0 := fun h0 ↦ hα_ne (hα₀_uniq α h0)
    have hmem : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hlam_ne⟩
    have hlam_pos : 0 < hJ.eigenvalues α :=
      lt_of_lt_of_le hlam₂_pos (X.algebraicConnectivity_le_of_eigenvalue_ne_zero hlam_ne)
    exact (div_eq_zero_iff.mp (hall_zero α hmem)).resolve_right hlam_pos.ne'
  have hsum1 := symmEigenvector_sum_sq_eq_one hJ i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀),
    Finset.sum_eq_zero hu_sq_zero, add_zero, sq, hprod₀] at hsum1
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_one_real : (Fintype.card V : ℝ) = (1 : ℕ) := by
    push_cast
    field_simp [hcard_ne] at hsum1
    linarith
  have hcard_one : Fintype.card V = 1 := Nat.cast_injective hcard_one_real
  omega

/-- Co-located (`i = j`) amplitude–phase decomposition (Equations (11)–(12)) using `responsePhase`
on a connected weighted graph with at least two vertices and `0 < ω₀`. -/
theorem asymptoticResponse_eq_sin_phase_diag {V : Type*} [Fintype V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hJ : X.laplacian.IsHermitian) (b₀ : ℝ) {ω₀ : ℝ} (hω : 0 < ω₀) (i : V) (t : ℝ) :
    asymptoticResponse X.laplacian b₀ ω₀ i i t =
      b₀ / ((Fintype.card V : ℝ) * ω₀) +
        responseAmplitude X.laplacian b₀ ω₀ i i *
          Real.sin (ω₀ * t - responsePhase X.laplacian ω₀ i i) := by
  have hdiag : 0 < X.laplacian.pinv i i :=
    isHermitian_laplacian_pinv_diag_pos X hconn hcard hJ i
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < X.laplacian.pinv i i * (Fintype.card V : ℝ) * ω₀ :=
    mul_pos (mul_pos hdiag hn_pos) hω
  exact asymptoticResponse_eq_sin_phase_of_pos X.laplacian b₀ ω₀ i i hpos t

/-! ### 5. System Size Estimators (Equations (13)–(14)) -/

private theorem integral_cos_mul_period {ω₀ : ℝ} (hω : ω₀ ≠ 0) (t₀ : ℝ) (k : ℕ) :
    ∫ t in t₀..(t₀ + 2 * Real.pi * (k : ℝ) / ω₀), Real.cos (ω₀ * t) = 0 := by
  let F : ℝ → ℝ := fun t ↦ Real.sin (ω₀ * t) / ω₀
  have hderiv : ∀ t ∈ Set.uIcc t₀ (t₀ + 2 * Real.pi * (k : ℝ) / ω₀),
      HasDerivAt F (Real.cos (ω₀ * t)) t := by
    intro t _
    simpa [F, mul_div_cancel_right₀ _ hω] using (hasDerivAt_sin_mul ω₀ t).div_const ω₀
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω₀ * t)) MeasureTheory.volume t₀
      (t₀ + 2 * Real.pi * (k : ℝ) / ω₀) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have harg : ω₀ * (t₀ + 2 * Real.pi * (k : ℝ) / ω₀) = ω₀ * t₀ + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hω]
  rw [harg, Real.sin_add_nat_mul_two_pi, sub_self]

private theorem integral_sin_mul_period {ω₀ : ℝ} (hω : ω₀ ≠ 0) (t₀ : ℝ) (k : ℕ) :
    ∫ t in t₀..(t₀ + 2 * Real.pi * (k : ℝ) / ω₀), Real.sin (ω₀ * t) = 0 := by
  let F : ℝ → ℝ := fun t ↦ -Real.cos (ω₀ * t) / ω₀
  have hderiv : ∀ t ∈ Set.uIcc t₀ (t₀ + 2 * Real.pi * (k : ℝ) / ω₀),
      HasDerivAt F (Real.sin (ω₀ * t)) t := by
    intro t _
    convert (hasDerivAt_cos_mul ω₀ t).neg.div_const ω₀ using 1
    field_simp [hω]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (ω₀ * t)) MeasureTheory.volume t₀
      (t₀ + 2 * Real.pi * (k : ℝ) / ω₀) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have harg : ω₀ * (t₀ + 2 * Real.pi * (k : ℝ) / ω₀) = ω₀ * t₀ + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hω]
  rw [harg, Real.cos_add_nat_mul_two_pi, sub_self]

private theorem integral_exp_neg_mul {lam : ℝ} (hlam : lam ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-lam * t) = (Real.exp (-lam * a) - Real.exp (-lam * b)) / lam := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-lam * t) / lam
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-lam * t)) t := by
    intro t _
    convert (hasDerivAt_exp_mul (-lam) t).neg.div_const lam using 1
    field_simp [hlam]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t)) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private theorem continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hcont_s : Continuous (fun t ↦ ∑ i ∈ s, f i t) :=
      continuous_finset_sum_fun s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add
      ((hf x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      (hcont_s.intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The average of `asymptoticResponse` over any `k ≥ 1` full probing periods `T = 2 π k / ω₀`
equals `b₀ / (n ω₀)` (Section 3.1). -/
theorem periodAverage_asymptoticResponse {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ : ℝ) {ω₀ : ℝ} (hω : 0 < ω₀) {k : ℕ} (hk : 1 ≤ k)
    (i j : V) (t₀ : ℝ) :
    periodAverage (asymptoticResponse J b₀ ω₀ i j) t₀ (2 * Real.pi * (k : ℝ) / ω₀) =
      b₀ / ((Fintype.card V : ℝ) * ω₀) := by
  rw [periodAverage_def]
  set T : ℝ := 2 * Real.pi * (k : ℝ) / ω₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : T ≠ 0 := by positivity
  set c : ℝ := b₀ / ((Fintype.card V : ℝ) * ω₀)
  set d : ℝ := J.pinv i j * b₀
  have hsplit :
      (∫ t in t₀..(t₀ + T), asymptoticResponse J b₀ ω₀ i j t) =
        (∫ t in t₀..(t₀ + T), (c - c * Real.cos (ω₀ * t))) +
          ∫ t in t₀..(t₀ + T), d * Real.sin (ω₀ * t) := by
    have hfun : asymptoticResponse J b₀ ω₀ i j =
        fun t ↦ (c - c * Real.cos (ω₀ * t)) + d * Real.sin (ω₀ * t) := by
      ext t
      rw [asymptoticResponse_def]
      dsimp only [c, d]
      ring
    rw [hfun, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hint1 : (∫ t in t₀..(t₀ + T), (c - c * Real.cos (ω₀ * t))) = c * T := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_const_mul, integral_cos_mul_period hω.ne' t₀ k, mul_zero,
      sub_zero, mul_comm T c]
  have hint2 : (∫ t in t₀..(t₀ + T), d * Real.sin (ω₀ * t)) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_period hω.ne' t₀ k, mul_zero]
  rw [hsplit, hint1, hint2, add_zero, mul_comm c T, inv_mul_cancel_left₀ hT_ne]

/-- Applying the primary estimator `sizeEstimate` (Equation (13)) to the period-averaged
asymptotic response recovers the exact network size `|V|`. -/
theorem sizeEstimate_periodAverage_asymptoticResponse {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {b₀ ω₀ : ℝ} (hb₀ : b₀ ≠ 0) (hω : 0 < ω₀) {k : ℕ} (hk : 1 ≤ k)
    (i j : V) (t₀ : ℝ) :
    sizeEstimate b₀ ω₀
        (periodAverage (asymptoticResponse J b₀ ω₀ i j) t₀ (2 * Real.pi * (k : ℝ) / ω₀)) =
      (Fintype.card V : ℝ) := by
  have hne : Nonempty V := ⟨i⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [periodAverage_asymptoticResponse J b₀ hω hk i j t₀, sizeEstimate_def]
  field_simp [hb₀, hω.ne', hn_ne]

/-- Exponential-in-`t₀` and `1 / k` convergence bound for the period-averaged exact sinusoidal
response (Equations (8), (13)):
`|periodAverage (δ_j^i) t₀ (2 π k / ω₀) - b₀ / (n ω₀)| ≤`
`|b₀| ω₀^2 e^{-λ₂ t₀} / (2 π k λ₂ (λ₂^2 + ω₀^2))`. -/
theorem abs_periodAverage_sinusoidalResponse_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hJ : X.laplacian.IsHermitian) (b₀ : ℝ) {ω₀ : ℝ} (hω : 0 < ω₀)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {k : ℕ} (hk : 1 ≤ k) (i j : V) :
    let lam₂ := X.algebraicConnectivity
    |periodAverage
          (sinusoidalResponse hJ.eigenvalues (symmEigenvector hJ) (symmEigenvector hJ) b₀ ω₀ i j)
          t₀ (2 * Real.pi * (k : ℝ) / ω₀) -
        b₀ / ((Fintype.card V : ℝ) * ω₀)| ≤
      |b₀| * ω₀ ^ 2 * Real.exp (-lam₂ * t₀) /
        (2 * Real.pi * (k : ℝ) * lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) := by
  dsimp only
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let lam₂ := X.algebraicConnectivity
  have hlam₂_pos : 0 < lam₂ := X.algebraicConnectivity_pos hconn hcard
  have hlam₂_sq_pos : 0 < lam₂ ^ 2 + ω₀ ^ 2 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set T : ℝ := 2 * Real.pi * (k : ℝ) / ω₀
  have hT_pos : 0 < T := by positivity
  obtain ⟨α₀, hα₀, hα₀_uniq⟩ := existsUnique_laplacian_eigenvalue_zero X hconn hJ
  have hprod₀ := symmEigenvector_zeroMode_prod X hconn hJ hα₀ i j
  set u := symmEigenvector hJ
  set lam := hJ.eigenvalues
  set c : ℝ := b₀ / ((Fintype.card V : ℝ) * ω₀)
  have hfun_eq :
      sinusoidalResponse lam u u b₀ ω₀ i j =
        fun t ↦ c * (1 - Real.cos (ω₀ * t)) +
          ∑ α ∈ Finset.univ.erase α₀, (u α i * u α j * b₀) / (lam α ^ 2 + ω₀ ^ 2) *
            (lam α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam α * t) - ω₀ * Real.cos (ω₀ * t)) := by
    ext t
    exact sinusoidalResponse_eq_zeroMode_add hω.ne' hα₀ hprod₀ t
  have hint_zero : T⁻¹ * (∫ t in t₀..(t₀ + T), c * (1 - Real.cos (ω₀ * t))) = c := by
    have h1 : (∫ t in t₀..(t₀ + T), c * (1 - Real.cos (ω₀ * t))) = c * T := by
      have hsub : (fun t : ℝ ↦ c * (1 - Real.cos (ω₀ * t))) =
          fun t : ℝ ↦ c - c * Real.cos (ω₀ * t) := by
        ext t; ring
      rw [hsub, intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
        intervalIntegral.integral_const_mul, integral_cos_mul_period hω.ne' t₀ k, mul_zero,
        sub_zero, mul_comm T c]
    rw [h1, mul_comm c T, inv_mul_cancel_left₀ hT_pos.ne']
  have hint_modes :
      (∫ t in t₀..(t₀ + T),
          ∑ α ∈ Finset.univ.erase α₀, (u α i * u α j * b₀) / (lam α ^ 2 + ω₀ ^ 2) *
            (lam α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam α * t) - ω₀ * Real.cos (ω₀ * t))) =
        ∑ α ∈ Finset.univ.erase α₀,
          (u α i * u α j * b₀ * ω₀) / (lam α ^ 2 + ω₀ ^ 2) *
            ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α) := by
    rw [intervalIntegral_finset_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hlam_ne : lam α ≠ 0 := fun h0 ↦ hα_ne (hα₀_uniq α h0)
    rw [intervalIntegral.integral_const_mul]
    have hmode_int :
        (∫ t in t₀..(t₀ + T),
            (lam α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam α * t) - ω₀ * Real.cos (ω₀ * t))) =
          ω₀ * ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α) := by
      rw [intervalIntegral.integral_sub
        (IntervalIntegrable.add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _))
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_sin_mul_period hω.ne' t₀ k,
        intervalIntegral.integral_const_mul, integral_exp_neg_mul hlam_ne t₀ (t₀ + T),
        intervalIntegral.integral_const_mul, integral_cos_mul_period hω.ne' t₀ k]
      ring
    rw [hmode_int]
    ring
  rw [periodAverage_def, hfun_eq, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    mul_add, hint_zero, add_sub_cancel_left, hint_modes, Finset.mul_sum]
  set B : ℝ :=
    |b₀| * ω₀ ^ 2 * Real.exp (-lam₂ * t₀) /
      (2 * Real.pi * (k : ℝ) * lam₂ * (lam₂ ^ 2 + ω₀ ^ 2))
  have hB_nonneg : 0 ≤ B := by positivity
  have hterm_le : ∀ α ∈ Finset.univ.erase α₀,
      |T⁻¹ * ((u α i * u α j * b₀ * ω₀) / (lam α ^ 2 + ω₀ ^ 2) *
          ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α))| ≤
        B * (|u α i| * |u α j|) := by
    intro α hα
    have hα_ne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hlam_ne : lam α ≠ 0 := fun h0 ↦ hα_ne (hα₀_uniq α h0)
    have hlam_ge : lam₂ ≤ lam α := X.algebraicConnectivity_le_of_eigenvalue_ne_zero hlam_ne
    have hlam_pos : 0 < lam α := lt_of_lt_of_le hlam₂_pos hlam_ge
    have hsq_ge : lam₂ ^ 2 + ω₀ ^ 2 ≤ lam α ^ 2 + ω₀ ^ 2 := by nlinarith
    have hsq_pos : 0 < lam α ^ 2 + ω₀ ^ 2 := lt_of_lt_of_le hlam₂_sq_pos hsq_ge
    have hdiff_nonneg : 0 ≤ Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have hdiff_le :
        Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T)) ≤ Real.exp (-lam₂ * t₀) := by
      have hexp1 : Real.exp (-lam α * t₀) ≤ Real.exp (-lam₂ * t₀) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp2 : 0 ≤ Real.exp (-lam α * (t₀ + T)) := (Real.exp_pos _).le
      linarith
    have hrew :
        T⁻¹ * ((u α i * u α j * b₀ * ω₀) / (lam α ^ 2 + ω₀ ^ 2) *
            ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α)) =
          (u α i * u α j) *
            (b₀ * ω₀ ^ 2 * (Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) /
              (2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2))) := by
      dsimp only [T]
      field_simp [hω.ne', hk_pos.ne', hlam_pos.ne', hsq_pos.ne']
    rw [hrew, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_ne_zero hω.ne'),
      abs_of_nonneg hdiff_nonneg,
      abs_of_pos (show 0 < 2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2) by positivity)]
    have hdenom_le :
        2 * Real.pi * (k : ℝ) * lam₂ * (lam₂ ^ 2 + ω₀ ^ 2) ≤
          2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2) := by
      have h1 : 2 * Real.pi * (k : ℝ) * lam₂ ≤ 2 * Real.pi * (k : ℝ) * lam α :=
        mul_le_mul_of_nonneg_left hlam_ge (by positivity)
      exact mul_le_mul h1 hsq_ge hlam₂_sq_pos.le (by positivity)
    have hfrac_le :
        |b₀| * ω₀ ^ 2 * (Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) /
            (2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2)) ≤ B := by
      calc
        |b₀| * ω₀ ^ 2 * (Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) /
            (2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2))
          ≤ |b₀| * ω₀ ^ 2 * Real.exp (-lam₂ * t₀) /
              (2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (by positivity)
        _ ≤ B := div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
    calc
      |u α i| * |u α j| *
          (|b₀| * ω₀ ^ 2 * (Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) /
            (2 * Real.pi * (k : ℝ) * lam α * (lam α ^ 2 + ω₀ ^ 2)))
        ≤ |u α i| * |u α j| * B := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = B * (|u α i| * |u α j|) := mul_comm _ _
  calc
    |∑ α ∈ Finset.univ.erase α₀,
        T⁻¹ * ((u α i * u α j * b₀ * ω₀) / (lam α ^ 2 + ω₀ ^ 2) *
          ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α))|
      ≤ ∑ α ∈ Finset.univ.erase α₀,
          |T⁻¹ * ((u α i * u α j * b₀ * ω₀) / (lam α ^ 2 + ω₀ ^ 2) *
            ((Real.exp (-lam α * t₀) - Real.exp (-lam α * (t₀ + T))) / lam α))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.univ.erase α₀, B * (|u α i| * |u α j|) := Finset.sum_le_sum hterm_le
    _ = B * ∑ α ∈ Finset.univ.erase α₀, |u α i| * |u α j| := by rw [← Finset.mul_sum]
    _ ≤ B * 1 :=
        mul_le_mul_of_nonneg_left
          (sum_abs_symmEigenvector_mul_le_one hJ (Finset.univ.erase α₀) i j) hB_nonneg
    _ = B := mul_one B

/-- Exact peak-to-peak amplitude estimator `altSizeEstimate` (Equation (14), Section 3.1 Remark)
evaluated at the asymptotic span `2 C_{ij}`:
`n̂_{alt} = n / √((J^†_{ij} n ω₀)^2 + 1)`. -/
theorem altSizeEstimate_asymptoticResponse {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {b₀ ω₀ : ℝ} (hb₀ : b₀ ≠ 0) (hω : ω₀ ≠ 0) (i j : V) :
    altSizeEstimate b₀ ω₀ (2 * responseAmplitude J b₀ ω₀ i j) =
      (Fintype.card V : ℝ) /
        Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) := by
  have hne : Nonempty V := ⟨i⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [altSizeEstimate_def, responseAmplitude_def]
  have hsqrt_ne : Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hb₀, hω, hn_ne, hsqrt_ne]

/-- The peak-to-peak amplitude estimator `altSizeEstimate` never overestimates the true system
size `|V|`. -/
theorem altSizeEstimate_asymptoticResponse_le {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {b₀ ω₀ : ℝ} (hb₀ : b₀ ≠ 0) (hω : ω₀ ≠ 0) (i j : V) :
    altSizeEstimate b₀ ω₀ (2 * responseAmplitude J b₀ ω₀ i j) ≤ (Fintype.card V : ℝ) := by
  rw [altSizeEstimate_asymptoticResponse J hb₀ hω i j]
  have hge_one : (1 : ℝ) ≤ Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact div_le_self (Nat.cast_nonneg _) hge_one

/-- Low-frequency consistency of the peak-to-peak estimator (Equation (14), Section 3.1 Remark):
as `ω₀ → 0⁺`, `altSizeEstimate b₀ ω₀ (2 * responseAmplitude J b₀ ω₀ i j) → |V|`. -/
theorem tendsto_altSizeEstimate_nhdsWithin_zero {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {b₀ : ℝ} (hb₀ : b₀ ≠ 0) (i j : V) :
    Filter.Tendsto
      (fun ω₀ : ℝ ↦ altSizeEstimate b₀ ω₀ (2 * responseAmplitude J b₀ ω₀ i j))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Fintype.card V : ℝ)) := by
  have hev :
      (fun ω₀ : ℝ ↦ altSizeEstimate b₀ ω₀ (2 * responseAmplitude J b₀ ω₀ i j)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun ω₀ : ℝ ↦
        (Fintype.card V : ℝ) /
          Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with ω₀ (hω : 0 < ω₀)
    exact altSizeEstimate_asymptoticResponse J hb₀ hω.ne' i j
  rw [Filter.tendsto_congr' hev]
  let g : ℝ → ℝ := fun ω₀ ↦
    (Fintype.card V : ℝ) / Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1)
  have hcont : Continuous g := by
    refine Continuous.div continuous_const ?_ fun ω₀ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    fun_prop
  have hg0 : g 0 = (Fintype.card V : ℝ) := by
    simp [g]
  have ht : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  simpa only [hg0] using ht

/-! ### 6. Stroboscopic Equilibrium Recovery (Equation (15)) -/

/-- The asymptotic trajectory deviation vanishes at stroboscopic sampling instants
`t = 2 π k / ω₀` (`k ∈ ℤ`, Section 3.1). -/
theorem stroboscopic_asymptoticResponse {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ : ℝ) {ω₀ : ℝ} (hω : ω₀ ≠ 0) (i j : V) (k : ℤ) :
    asymptoticResponse J b₀ ω₀ i j (2 * Real.pi * (k : ℝ) / ω₀) = 0 := by
  rw [asymptoticResponse_def]
  have harg : ω₀ * (2 * Real.pi * (k : ℝ) / ω₀) = (k : ℝ) * (2 * Real.pi) := by
    field_simp [hω]
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 k
  rw [harg, hcos, hsin]
  ring

/-- Stroboscopic recovery of the unperturbed equilibrium coordinate `x^*_j` from the observed
absolute state `x_j(t) = δ̃_j^i(t) + x^*_j` at times `t = 2 π k / ω₀` (Equation (15)). -/
theorem stroboscopic_absoluteState {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ : ℝ) {ω₀ : ℝ} (hω : ω₀ ≠ 0) (i j : V) (k : ℤ)
    (xStar_j : ℝ) :
    absoluteState (asymptoticResponse J b₀ ω₀ i j (2 * Real.pi * (k : ℝ) / ω₀)) xStar_j =
      xStar_j := by
  rw [absoluteState_def, stroboscopic_asymptoticResponse J b₀ hω i j k, zero_add]

end Papers.arxiv_2009_03824
