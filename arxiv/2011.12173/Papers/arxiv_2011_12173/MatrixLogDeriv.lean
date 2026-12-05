module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2011_12173.MatrixLogResolvent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Parametric Trace-Log Differentiation for Positive Definite Matrix Curves

This module proves entrywise matrix-inverse differentiation and the first and second trace-log
derivative identities along smooth positive definite curves `Z : ℝ → Matrix ι ι ℂ`, using
compact `[0, 1]` resolvent integrals from `MatrixLogResolvent.lean`.

## Main results

* `hasDerivAt_matrix_inv_entry`: `(M⁻¹)' = -M⁻¹ M' M⁻¹` entrywise for differentiable positive
  definite matrix curves.
* `trace_mul_cfc_log_eq_integral`: compact `[0, 1]` resolvent formula for `Re tr(A * log Z)`.
* `hasDerivAt_trace_mul_log`: `d/dt Re tr(Z(t) log Z(t)) = Re tr(Z'(t) (log Z(t) + I))`.
* `hasDerivAt_trace_mul_log_add_one`: derivative of `t ↦ Re tr(A(t) (log Z(t) + I))`.
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Interval

/-- Entrywise derivative of `s ↦ (M s)⁻¹` along a differentiable curve of positive definite
matrices: `(M⁻¹)' = -M⁻¹ M' M⁻¹`. -/
theorem hasDerivAt_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M M' : ℝ → Matrix ι ι ℂ) (t₀ : ℝ)
    (hM_pd : ∀ t, (M t).PosDef)
    (hM_deriv : ∀ t i j, HasDerivAt (fun s ↦ M s i j) (M' t i j) t)
    (i j : ι) :
    HasDerivAt (fun s ↦ (M s)⁻¹ i j) ((-(M t₀)⁻¹ * M' t₀ * (M t₀)⁻¹) i j) t₀ := by
  have hdet_diff (t : ℝ) : DifferentiableAt ℝ (fun s ↦ (M s).det) t := by
    have heq : (fun s ↦ (M s).det) = fun s ↦ ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℤ) • ∏ k : ι, M s (σ k) k := by
      ext s; exact Matrix.det_apply (M s)
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
    exact DifferentiableAt.fun_finsetProd fun k _ ↦ (hM_deriv t (σ k) k).differentiableAt
  have hadj_diff (t : ℝ) (a b : ι) : DifferentiableAt ℝ (fun s ↦ (M s).adjugate a b) t := by
    have heq : (fun s ↦ (M s).adjugate a b) = fun s ↦
        ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ k : ι,
          (if σ k = b then if k = a then (1 : ℂ) else 0 else M s (σ k) k) := by
      ext s
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp only [Matrix.updateRow_apply, Pi.single_apply]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
    refine DifferentiableAt.fun_finsetProd fun k _ ↦ ?_
    by_cases hkb : σ k = b
    · simp only [hkb, ↓reduceIte]; exact differentiableAt_const _
    · simp only [hkb, ↓reduceIte]; exact (hM_deriv t (σ k) k).differentiableAt
  have hinv_diff (a b : ι) : DifferentiableAt ℝ (fun s ↦ (M s)⁻¹ a b) t₀ := by
    have heq : (fun s ↦ (M s)⁻¹ a b) = fun s ↦ ((M s).det)⁻¹ * (M s).adjugate a b := by
      ext s
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    have hdet_ne : (M t₀).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M t₀)).mp (hM_pd t₀).isUnit)
    exact ((hdet_diff t₀).inv hdet_ne).mul (hadj_diff t₀ a b)
  let D : Matrix ι ι ℂ := Matrix.of fun a b ↦ deriv (fun s ↦ (M s)⁻¹ a b) t₀
  have hD_deriv (a b : ι) : HasDerivAt (fun s ↦ (M s)⁻¹ a b) (D a b) t₀ :=
    (hinv_diff a b).hasDerivAt
  have hprod_eq (s : ℝ) : M s * (M s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (M s) ((Matrix.isUnit_iff_isUnit_det (M s)).mp (hM_pd s).isUnit)
  have hzero : M' t₀ * (M t₀)⁻¹ + M t₀ * D = 0 := by
    ext a b
    have hconst : (fun s ↦ (M s * (M s)⁻¹) a b) = fun _ ↦ (1 : Matrix ι ι ℂ) a b := by
      ext s; rw [hprod_eq s]
    have hd1 : HasDerivAt (fun s ↦ (M s * (M s)⁻¹) a b) 0 t₀ := by
      rw [hconst]; exact hasDerivAt_const t₀ _
    have hd2 : HasDerivAt (fun s ↦ (M s * (M s)⁻¹) a b)
        ((M' t₀ * (M t₀)⁻¹ + M t₀ * D) a b) t₀ := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun k _ ↦ (hM_deriv t₀ a k).mul (hD_deriv k b)
    exact hd2.unique hd1
  have hD_eq : D = -(M t₀)⁻¹ * M' t₀ * (M t₀)⁻¹ := by
    have hleft := congrArg ((M t₀)⁻¹ * ·) hzero
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (M t₀)⁻¹ (M t₀) D,
      Matrix.nonsing_inv_mul (M t₀) ((Matrix.isUnit_iff_isUnit_det (M t₀)).mp (hM_pd t₀).isUnit),
      Matrix.one_mul, ← Matrix.mul_assoc] at hleft
    rw [Matrix.neg_mul, Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_right hleft
  rw [← hD_eq]
  exact hD_deriv i j

/-- Slice a jointly continuous map on `ℝ × s` at a fixed first coordinate `t`. -/
private theorem continuousOn_uncurry_right {E : Type*} [TopologicalSpace E]
    {f : ℝ × ℝ → E} {s : Set ℝ} (hf : ContinuousOn f (Set.univ ×ˢ s)) (t : ℝ) :
    ContinuousOn (fun u ↦ f (t, u)) s :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨Set.mem_univ t, hu⟩

/-- Continuity of `((1 - u) • Z t + u • 1)⁻¹ i j` jointly in `(t, u) ∈ ℝ × [0, 1]`. -/
private theorem continuousOn_convex_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : ℝ → Matrix ι ι ℂ) (hZ_pd : ∀ t, (Z t).PosDef)
    (hZ_cont : ∀ i j, Continuous (fun t ↦ Z t i j)) (i j : ι) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (((1 - p.2) • Z p.1 + p.2 • (1 : Matrix ι ι ℂ))⁻¹) i j)
      (Set.univ ×ˢ Icc 0 1) := by
  let M (p : ℝ × ℝ) : Matrix ι ι ℂ := (1 - p.2) • Z p.1 + p.2 • (1 : Matrix ι ι ℂ)
  have hM_cont (a b : ι) : Continuous (fun p : ℝ × ℝ ↦ M p a b) := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
      ((hZ_cont a b).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hdet_cont : Continuous (fun p : ℝ × ℝ ↦ (M p).det) := by
    have heq : (fun p ↦ (M p).det) = fun p ↦ ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℤ) • ∏ k : ι, M p (σ k) k := by
      ext p; exact Matrix.det_apply (M p)
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦
      (continuous_finsetProd _ fun k _ ↦ hM_cont (σ k) k).const_smul _
  have hadj_cont : Continuous (fun p : ℝ × ℝ ↦ (M p).adjugate i j) := by
    have heq : (fun p ↦ (M p).adjugate i j) = fun p ↦
        ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ k : ι,
          (if σ k = j then if k = i then (1 : ℂ) else 0 else M p (σ k) k) := by
      ext p
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp only [Matrix.updateRow_apply, Pi.single_apply]
    rw [heq]
    refine continuous_finsetSum _ fun σ _ ↦
      (continuous_finsetProd _ fun k _ ↦ ?_).const_smul _
    by_cases hkj : σ k = j
    · simp only [hkj, ↓reduceIte]; exact continuous_const
    · simp only [hkj, ↓reduceIte]; exact hM_cont (σ k) k
  have heq : (fun p : ℝ × ℝ ↦ (M p)⁻¹ i j) = fun p ↦ ((M p).det)⁻¹ * (M p).adjugate i j := by
    ext p; simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  refine (hdet_cont.continuousOn.inv₀ fun p hp ↦ ?_).mul hadj_cont.continuousOn
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M p)).mp
    (posDef_convex_one (hZ_pd p.1) hp.2).isUnit)

/-- Compact `[0, 1]` integral formula for `cfc Real.log Z` of a positive definite matrix `Z`:
`Re tr(A * log Z) = ∫₀¹ Re tr(A * (Z - 1) * ((1 - u) • Z + u • 1)⁻¹) du`. -/
theorem trace_mul_cfc_log_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {Z : Matrix ι ι ℂ} (hZ : Z.PosDef) :
    (A * cfc Real.log Z).trace.re =
      ∫ u in (0 : ℝ)..1,
        (A * (Z - 1) * ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re := by
  let U := hZ.isHermitian.eigenvectorUnitary
  let d := hZ.isHermitian.eigenvalues
  let B : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)
  have hLHS : (A * cfc Real.log Z).trace.re = ∑ k : ι, (B k k).re * Real.log (d k) := by
    have hcfc : cfc Real.log Z = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k ↦ (Real.log (d k) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ :=
      hZ.isHermitian.cfc_eq Real.log
    rw [hcfc]
    have htr : (A * ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (Real.log (d k) : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ)).trace =
        (B * Matrix.diagonal (fun k ↦ (Real.log (d k) : ℂ))).trace := by
      simp only [B, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ)ᴴ]
      simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (A * (Z - 1) * ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re =
        ∑ k : ι, (B k k).re * ((d k - 1) / ((1 - u) * d k + u)) := by
    have hZspec : Z = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := hZ.isHermitian.spectral_theorem
    have h1 : (1 : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * 1 * (U : Matrix ι ι ℂ)ᴴ := by
      rw [Matrix.mul_one, unitary_mul_conjTranspose U]
    have hZsub : Z - 1 = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ ((d k - 1 : ℝ) : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := by
      conv_lhs => rw [hZspec, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_sub]
      by_cases hij : i = j <;> simp [hij]
    have hZu_inv : ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹ =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) *
          (U : Matrix ι ι ℂ)ᴴ := by
      conv_lhs => rw [hZspec]
      exact convex_one_inv_eq_spectral U hZ.eigenvalues_pos hu
    have htr : (A * (Z - 1) * ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹).trace =
        (B * Matrix.diagonal (fun k ↦ (((d k - 1) / ((1 - u) * d k + u) : ℝ) : ℂ))).trace := by
      rw [hZsub, hZu_inv]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ),
        unitary_conjTranspose_mul U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun k ↦ ((d k - 1 : ℝ) : ℂ) *
          (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) =
          Matrix.diagonal (fun k ↦ (((d k - 1) / ((1 - u) * d k + u) : ℝ) : ℂ)) := by
        congr 1; ext k; rw [Complex.ofReal_div, div_eq_mul_inv]
      rw [hdiag]
      simp only [B, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ)ᴴ]
      simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hcongr := intervalIntegral.integral_congr (μ := volume) fun u hu ↦
    hpt u (by rwa [Set.uIcc_of_le zero_le_one] at hu)
  have hpos_d (k : ι) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * d k + u := by
    have hk := hZ.eigenvalues_pos k
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · simpa using hk
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hk.le]
  have hi (k : ι) : IntervalIntegrable
      (fun u : ℝ ↦ (B k k).re * ((d k - 1) / ((1 - u) * d k + u))) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun u hu ↦
      (hpos_d k u hu).ne')).intervalIntegrable_of_Icc zero_le_one
  rw [hLHS, hcongr, intervalIntegral.integral_finsetSum fun k _ ↦ hi k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hneg : ∫ u in (0 : ℝ)..1, (d k - 1) / ((1 - u) * d k + u) = Real.log (d k) := by
    have h1 := integral_one_sub_div_convex (hZ.eigenvalues_pos k)
    have h2 : (fun u : ℝ ↦ (d k - 1) / ((1 - u) * d k + u)) =
        fun u ↦ -((1 - d k) / ((1 - u) * d k + u)) := by ext u; ring
    rw [h2, intervalIntegral.integral_neg, h1, neg_neg]
  rw [hneg]

/-- Compact `[0, 1]` integral identity `Re tr(A) = ∫₀¹ Re tr(A * Z * ((1-u)Z + uI)⁻²) du`. -/
private theorem trace_eq_integral_mul_convex_inv_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {Z : Matrix ι ι ℂ} (hZ : Z.PosDef) :
    A.trace.re = ∫ u in (0 : ℝ)..1,
      (A * Z * (((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹ *
        ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹)).trace.re := by
  let U := hZ.isHermitian.eigenvectorUnitary
  let d := hZ.isHermitian.eigenvalues
  let B : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)
  have hLHS : A.trace.re = ∑ k : ι, (B k k).re := by
    have htr : A.trace = B.trace := by
      simp only [B]
      rw [Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ), ← Matrix.mul_assoc,
        unitary_mul_conjTranspose U, Matrix.one_mul]
    rw [htr, Matrix.trace, Complex.re_sum]
    rfl
  have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (A * Z * (((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹ *
        ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹)).trace.re =
        ∑ k : ι, (B k k).re * (d k * (1 / ((1 - u) * d k + u) ^ 2)) := by
    have hZspec : Z = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := hZ.isHermitian.spectral_theorem
    have hZu_inv : ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹ =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) *
          (U : Matrix ι ι ℂ)ᴴ := by
      conv_lhs => rw [hZspec]
      exact convex_one_inv_eq_spectral U hZ.eigenvalues_pos hu
    have htr : (A * Z * (((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹ *
        ((1 - u) • Z + u • (1 : Matrix ι ι ℂ))⁻¹)).trace =
        (B * Matrix.diagonal (fun k ↦ ((d k * (1 / ((1 - u) * d k + u) ^ 2) : ℝ) : ℂ))).trace := by
      rw [hZu_inv, hZspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ),
        unitary_conjTranspose_mul U, Matrix.one_mul,
        ← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ),
        unitary_conjTranspose_mul U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun k ↦ (d k : ℂ) *
          (((1 - u) * d k + u : ℝ) : ℂ)⁻¹ * (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) =
          Matrix.diagonal (fun k ↦ ((d k * (1 / ((1 - u) * d k + u) ^ 2) : ℝ) : ℂ)) := by
        congr 1; ext k
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
          one_div, mul_assoc, ← inv_pow, sq]
      rw [hdiag]
      simp only [B, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ)ᴴ]
      simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hcongr := intervalIntegral.integral_congr (μ := volume) fun u hu ↦
    hpt u (by rwa [Set.uIcc_of_le zero_le_one] at hu)
  have hpos_d (k : ι) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * d k + u := by
    have hk := hZ.eigenvalues_pos k
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · simpa using hk
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hk.le]
  have hi (k : ι) : IntervalIntegrable
      (fun u : ℝ ↦ (B k k).re * (d k * (1 / ((1 - u) * d k + u) ^ 2))) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.div
      ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (1 - u) * d k + u) _).pow 2)
      fun u hu ↦ pow_ne_zero 2 (hpos_d k u hu).ne'))).intervalIntegrable_of_Icc zero_le_one
  rw [hLHS, hcongr, intervalIntegral.integral_finsetSum fun k _ ↦ hi k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_convex_sq (hZ.eigenvalues_pos k),
    mul_inv_cancel₀ (hZ.eigenvalues_pos k).ne', mul_one]

/-- Derivative of `t ↦ Re tr(Z(t) log Z(t))` along a smooth curve of positive definite matrices:
`d/dt Re tr(Z(t) log Z(t)) = Re tr(Z'(t) (log Z(t) + I))`. -/
theorem hasDerivAt_trace_mul_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z Z' : ℝ → Matrix ι ι ℂ) (t₀ : ℝ)
    (hZ_pd : ∀ t, (Z t).PosDef)
    (hZ_deriv : ∀ t i j, HasDerivAt (fun s ↦ Z s i j) (Z' t i j) t)
    (hZ'_cont : ∀ i j, Continuous (fun t ↦ Z' t i j)) :
    HasDerivAt (fun t ↦ (Z t * cfc Real.log (Z t)).trace.re)
      ((Z' t₀ * (cfc Real.log (Z t₀) + 1)).trace.re) t₀ := by
  let M (t u : ℝ) : Matrix ι ι ℂ := (1 - u) • Z t + u • (1 : Matrix ι ι ℂ)
  let F (t u : ℝ) : ℝ := (Z t * (Z t - 1) * (M t u)⁻¹).trace.re
  let F' (t u : ℝ) : ℝ :=
    (Z' t * ((Z t - 1) * (M t u)⁻¹ + Z t * ((M t u)⁻¹ * (M t u)⁻¹))).trace.re
  have hZ_cont (i j : ι) : Continuous (fun t ↦ Z t i j) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t i j).continuousAt
  have hM_inv_cont (i j : ι) : ContinuousOn (fun p : ℝ × ℝ ↦ (M p.1 p.2)⁻¹ i j)
      (Set.univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_convex_inv_entry Z hZ_pd hZ_cont i j
  have hF_eq (t : ℝ) : (Z t * cfc Real.log (Z t)).trace.re = ∫ u in (0 : ℝ)..1, F t u :=
    trace_mul_cfc_log_eq_integral (Z t) (hZ_pd t)
  have hinv_u (t : ℝ) (i j : ι) : ContinuousOn (fun u : ℝ ↦ (M t u)⁻¹ i j) (Icc (0 : ℝ) 1) :=
    continuousOn_uncurry_right (hM_inv_cont i j) t
  have hF_cont (t : ℝ) : ContinuousOn (F t) (Icc (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuousOn_const.mul (hinv_u t j i)
  have hF'_cont_joint : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sub_apply]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hZ'_cont i j).comp continuous_fst).continuousOn.mul ?_
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_finsetSum _ fun k _ ↦
        (((hZ_cont j k).comp continuous_fst).sub continuous_const).continuousOn.mul
          (hM_inv_cont k i)
    · exact continuousOn_finsetSum _ fun k _ ↦
        ((hZ_cont j k).comp continuous_fst).continuousOn.mul
          (continuousOn_finsetSum _ fun l _ ↦ (hM_inv_cont k l).mul (hM_inv_cont l i))
  have hF_diff (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      HasDerivAt (fun s ↦ F s u) (F' t u) t := by
    have hM_pd (s : ℝ) : (M s u).PosDef := posDef_convex_one (hZ_pd s) hu
    have hM_deriv (s : ℝ) (i j : ι) :
        HasDerivAt (fun r ↦ M r u i j) (((1 - u) • Z' s) i j) s := by
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      exact ((hZ_deriv s i j).const_mul ((1 - u : ℝ) : ℂ)).add_const _
    have hMinv_deriv (i j : ι) :
        HasDerivAt (fun s ↦ (M s u)⁻¹ i j)
          ((-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹) i j) t :=
      hasDerivAt_matrix_inv_entry (fun s ↦ M s u) (fun s ↦ (1 - u) • Z' s) t hM_pd hM_deriv i j
    have hmul_deriv (A A' B B' : ℝ → Matrix ι ι ℂ)
        (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
        (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' t i j) t) (i j : ι) :
        HasDerivAt (fun s ↦ (A s * B s) i j) ((A' t * B t + A t * B' t) i j) t := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)
    have hZsub_deriv (i j : ι) : HasDerivAt (fun s ↦ (Z s - 1) i j) (Z' t i j) t := by
      simpa only [Matrix.sub_apply] using (hZ_deriv t i j).sub_const ((1 : Matrix ι ι ℂ) i j)
    have hZZ_deriv := hmul_deriv Z Z' (fun s ↦ Z s - 1) Z' (hZ_deriv t) hZsub_deriv
    have hall_deriv := hmul_deriv (fun s ↦ Z s * (Z s - 1)) (fun s ↦ Z' s * (Z s - 1) + Z s * Z' s)
      (fun s ↦ (M s u)⁻¹) (fun s ↦ -(M s u)⁻¹ * ((1 - u) • Z' s) * (M s u)⁻¹) hZZ_deriv hMinv_deriv
    have htr_deriv : HasDerivAt (fun s ↦ (Z s * (Z s - 1) * (M s u)⁻¹).trace)
        (((Z' t * (Z t - 1) + Z t * Z' t) * (M t u)⁻¹ +
          Z t * (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹)).trace) t := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ hall_deriv i i
    have hre_deriv : HasDerivAt (fun s ↦ F s u)
        (((Z' t * (Z t - 1) + Z t * Z' t) * (M t u)⁻¹ +
          Z t * (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹)).trace.re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr_deriv
    have hcomm_Z_M : Z t * M t u = M t u * Z t := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hMM : M t u * (M t u)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pd t).isUnit)
    have hMM' : (M t u)⁻¹ * M t u = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pd t).isUnit)
    have hcomm_Z_Minv : (M t u)⁻¹ * Z t = Z t * (M t u)⁻¹ := by
      calc (M t u)⁻¹ * Z t = (M t u)⁻¹ * (Z t * (M t u * (M t u)⁻¹)) := by rw [hMM, Matrix.mul_one]
        _ = (M t u)⁻¹ * ((M t u * Z t) * (M t u)⁻¹) := by
              rw [← Matrix.mul_assoc (Z t) (M t u), hcomm_Z_M]
        _ = ((M t u)⁻¹ * M t u) * Z t * (M t u)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Z t * (M t u)⁻¹ := by rw [hMM', Matrix.one_mul]
    have hsub_id : M t u - (1 - u) • (Z t - 1) = (1 : Matrix ι ι ℂ) := by
      simp only [M, smul_sub, sub_smul, one_smul]
      abel
    have halg : ((Z' t * (Z t - 1) + Z t * Z' t) * (M t u)⁻¹ +
        Z t * (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹)).trace =
        (Z' t * ((Z t - 1) * (M t u)⁻¹ + Z t * ((M t u)⁻¹ * (M t u)⁻¹))).trace := by
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
      have ht1 : (Z' t * (Z t - 1) * (M t u)⁻¹).trace =
          (Z' t * ((Z t - 1) * (M t u)⁻¹)).trace := by rw [Matrix.mul_assoc]
      have ht2' : (Z t * Z' t * (M t u)⁻¹).trace = (Z' t * (Z t * (M t u)⁻¹)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Z t), Matrix.mul_assoc (Z' t), hcomm_Z_Minv]
      have ht3 : (Z t * (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹)).trace =
          -((Z' t * ((1 - u) • (Z t - 1) * Z t * ((M t u)⁻¹ * (M t u)⁻¹))).trace) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_smul, smul_neg]
        congr 2
        calc (Z t * (Z t - 1) * ((M t u)⁻¹ * Z' t * (M t u)⁻¹)).trace
            = ((Z t * (Z t - 1) * (M t u)⁻¹ * Z' t) * (M t u)⁻¹).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((M t u)⁻¹ * (Z t * (Z t - 1) * (M t u)⁻¹ * Z' t)).trace :=
              Matrix.trace_mul_comm _ (M t u)⁻¹
          _ = (((M t u)⁻¹ * (Z t * (Z t - 1)) * (M t u)⁻¹) * Z' t).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Z' t * ((M t u)⁻¹ * (Z t * (Z t - 1)) * (M t u)⁻¹)).trace :=
              Matrix.trace_mul_comm _ (Z' t)
          _ = (Z' t * ((Z t - 1) * Z t * ((M t u)⁻¹ * (M t u)⁻¹))).trace := by
              have hcomm2 : (M t u)⁻¹ * (Z t * (Z t - 1)) = (Z t - 1) * Z t * (M t u)⁻¹ := by
                have hzz : Z t * (Z t - 1) = (Z t - 1) * Z t := by
                  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
                rw [hzz, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, ← Matrix.mul_assoc,
                  hcomm_Z_Minv, Matrix.mul_assoc, hcomm_Z_Minv, ← Matrix.mul_assoc,
                  ← Matrix.sub_mul]
              rw [hcomm2, Matrix.mul_assoc]
      have hcomb : Z t * (M t u)⁻¹ - (1 - u) • (Z t - 1) * Z t * ((M t u)⁻¹ * (M t u)⁻¹) =
          Z t * ((M t u)⁻¹ * (M t u)⁻¹) := by
        have hstep1 : Z t * (M t u)⁻¹ = M t u * Z t * ((M t u)⁻¹ * (M t u)⁻¹) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (M t u) (Z t) (M t u)⁻¹, ← hcomm_Z_Minv,
            ← Matrix.mul_assoc (M t u) (M t u)⁻¹ (Z t), hMM, Matrix.one_mul, hcomm_Z_Minv]
        rw [hstep1, ← Matrix.sub_mul, ← Matrix.sub_mul, hsub_id, Matrix.one_mul]
      rw [ht1, ht2', ht3, add_assoc]
      congr 1
      rw [← sub_eq_add_neg, ← Matrix.trace_sub, ← Matrix.mul_sub, hcomb]
    convert hre_deriv using 1
    exact congrArg Complex.re halg.symm
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'_cont_joint.mono (Set.prod_mono (Set.subset_univ _) subset_rfl))
  have hball : Icc (t₀ - 1) (t₀ + 1) ∈ nhds t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF'_cont_t0 : ContinuousOn (F' t₀) (Icc (0 : ℝ) 1) :=
    continuousOn_uncurry_right hF'_cont_joint t₀
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := t₀) (F := F) (F' := F')
    (bound := fun _ ↦ C) hball
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      exact ((hF_cont t).intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable)
    ((hF_cont t₀).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [Set.uIoc_of_le zero_le_one]
      exact (hF'_cont_t0.intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu t ht ↦
      hC (t, u) ⟨ht, by rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu t _ ↦
      hF_diff u (by rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu) t)
  have heval : ∫ u in (0 : ℝ)..1, F' t₀ u = (Z' t₀ * (cfc Real.log (Z t₀) + 1)).trace.re := by
    have hsplit (u : ℝ) : F' t₀ u =
        (Z' t₀ * (Z t₀ - 1) * (M t₀ u)⁻¹).trace.re +
        (Z' t₀ * Z t₀ * ((M t₀ u)⁻¹ * (M t₀ u)⁻¹)).trace.re := by
      simp only [F', Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_assoc]
    have hcont1 : ContinuousOn (fun u ↦ (Z' t₀ * (Z t₀ - 1) * (M t₀ u)⁻¹).trace.re)
        (Icc (0 : ℝ) 1) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (hinv_u t₀ j i)
    have hcont2 : ContinuousOn
        (fun u ↦ (Z' t₀ * Z t₀ * ((M t₀ u)⁻¹ * (M t₀ u)⁻¹)).trace.re) (Icc (0 : ℝ) 1) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦
          (hinv_u t₀ j k).mul (hinv_u t₀ k i))
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc zero_le_one)
      (hcont2.intervalIntegrable_of_Icc zero_le_one),
      ← trace_mul_cfc_log_eq_integral (Z' t₀) (hZ_pd t₀),
      ← trace_eq_integral_mul_convex_inv_sq (Z' t₀) (hZ_pd t₀),
      Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re]
  rw [← heval]
  simpa only [← hF_eq] using hmain.2

/-- Derivative of `t ↦ Re tr(A(t) * (log Z(t) + 1))` along smooth curves `A` and `Z > 0`:
`d/dt Re tr(A(t)(log Z(t) + 1)) = Re tr(A'(t)(log Z(t) + 1)) + ∫₀¹ Re tr(A(t) M_u⁻¹ Z'(t) M_u⁻¹)`.
-/
theorem hasDerivAt_trace_mul_log_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A A' Z Z' : ℝ → Matrix ι ι ℂ) (t₀ : ℝ)
    (hZ_pd : ∀ t, (Z t).PosDef)
    (hA_deriv : ∀ t i j, HasDerivAt (fun s ↦ A s i j) (A' t i j) t)
    (hA'_cont : ∀ i j, Continuous (fun t ↦ A' t i j))
    (hZ_deriv : ∀ t i j, HasDerivAt (fun s ↦ Z s i j) (Z' t i j) t)
    (hZ'_cont : ∀ i j, Continuous (fun t ↦ Z' t i j)) :
    HasDerivAt (fun t ↦ (A t * (cfc Real.log (Z t) + 1)).trace.re)
      ((A' t₀ * (cfc Real.log (Z t₀) + 1)).trace.re +
        ∫ u in (0 : ℝ)..1,
          (A t₀ * ((1 - u) • Z t₀ + u • (1 : Matrix ι ι ℂ))⁻¹ * Z' t₀ *
            ((1 - u) • Z t₀ + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re) t₀ := by
  have htrA : HasDerivAt (fun t ↦ (A t).trace.re) ((A' t₀).trace.re) t₀ := by
    have hd : HasDerivAt (fun t ↦ (A t).trace) (A' t₀).trace t₀ := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ hA_deriv t₀ i i
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hd
  let M (t u : ℝ) : Matrix ι ι ℂ := (1 - u) • Z t + u • (1 : Matrix ι ι ℂ)
  let G (t u : ℝ) : ℝ := (A t * (Z t - 1) * (M t u)⁻¹).trace.re
  let G' (t u : ℝ) : ℝ :=
    (A' t * (Z t - 1) * (M t u)⁻¹).trace.re +
    (A t * (M t u)⁻¹ * Z' t * (M t u)⁻¹).trace.re
  have hA_cont (i j : ι) : Continuous (fun t ↦ A t i j) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hA_deriv t i j).continuousAt
  have hZ_cont (i j : ι) : Continuous (fun t ↦ Z t i j) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t i j).continuousAt
  have hM_inv_cont (i j : ι) : ContinuousOn (fun p : ℝ × ℝ ↦ (M p.1 p.2)⁻¹ i j)
      (Set.univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_convex_inv_entry Z hZ_pd hZ_cont i j
  have hG_eq (t : ℝ) : (A t * cfc Real.log (Z t)).trace.re = ∫ u in (0 : ℝ)..1, G t u :=
    trace_mul_cfc_log_eq_integral (A t) (hZ_pd t)
  have hinv_u (t : ℝ) (i j : ι) : ContinuousOn (fun u : ℝ ↦ (M t u)⁻¹ i j) (Icc (0 : ℝ) 1) :=
    continuousOn_uncurry_right (hM_inv_cont i j) t
  have hG_cont (t : ℝ) : ContinuousOn (G t) (Icc (0 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuousOn_const.mul (hinv_u t j i)
  have hG'_cont_joint : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add ?_ ?_
    · refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_finsetSum _ fun k _ ↦
          ((hA'_cont i k).comp continuous_fst).continuousOn.mul
            (((hZ_cont k j).comp continuous_fst).sub continuous_const).continuousOn).mul
          (hM_inv_cont j i)
    · refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_finsetSum _ fun l _ ↦
            ((hA_cont i l).comp continuous_fst).continuousOn.mul (hM_inv_cont l k)).mul
            ((hZ'_cont k j).comp continuous_fst).continuousOn).mul
          (hM_inv_cont j i)
  have hG_diff (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      HasDerivAt (fun s ↦ G s u) (G' t u) t := by
    have hM_pd (s : ℝ) : (M s u).PosDef := posDef_convex_one (hZ_pd s) hu
    have hM_deriv (s : ℝ) (i j : ι) :
        HasDerivAt (fun r ↦ M r u i j) (((1 - u) • Z' s) i j) s := by
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      exact ((hZ_deriv s i j).const_mul ((1 - u : ℝ) : ℂ)).add_const _
    have hMinv_deriv (i j : ι) :
        HasDerivAt (fun s ↦ (M s u)⁻¹ i j)
          ((-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹) i j) t :=
      hasDerivAt_matrix_inv_entry (fun s ↦ M s u) (fun s ↦ (1 - u) • Z' s) t hM_pd hM_deriv i j
    have hmul_deriv (P P' Q Q' : ℝ → Matrix ι ι ℂ)
        (hP : ∀ i j, HasDerivAt (fun s ↦ P s i j) (P' t i j) t)
        (hQ : ∀ i j, HasDerivAt (fun s ↦ Q s i j) (Q' t i j) t) (i j : ι) :
        HasDerivAt (fun s ↦ (P s * Q s) i j) ((P' t * Q t + P t * Q' t) i j) t := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun k _ ↦ (hP i k).fun_mul (hQ k j)
    have hZsub_deriv (i j : ι) : HasDerivAt (fun s ↦ (Z s - 1) i j) (Z' t i j) t := by
      simpa only [Matrix.sub_apply] using (hZ_deriv t i j).sub_const ((1 : Matrix ι ι ℂ) i j)
    have hQZ_deriv := hmul_deriv (fun s ↦ Z s - 1) Z' (fun s ↦ (M s u)⁻¹)
      (fun s ↦ -(M s u)⁻¹ * ((1 - u) • Z' s) * (M s u)⁻¹) hZsub_deriv hMinv_deriv
    have hMM : M t u * (M t u)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pd t).isUnit)
    have hMM' : (M t u)⁻¹ * M t u = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_pd t).isUnit)
    have hcomm_Z_M : Z t * M t u = M t u * Z t := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hcomm_Z_Minv : (M t u)⁻¹ * Z t = Z t * (M t u)⁻¹ := by
      calc (M t u)⁻¹ * Z t = (M t u)⁻¹ * (Z t * (M t u * (M t u)⁻¹)) := by rw [hMM, Matrix.mul_one]
        _ = (M t u)⁻¹ * ((M t u * Z t) * (M t u)⁻¹) := by
              rw [← Matrix.mul_assoc (Z t) (M t u), hcomm_Z_M]
        _ = ((M t u)⁻¹ * M t u) * Z t * (M t u)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Z t * (M t u)⁻¹ := by rw [hMM', Matrix.one_mul]
    have hsub_id : M t u - (1 - u) • (Z t - 1) = (1 : Matrix ι ι ℂ) := by
      simp only [M, smul_sub, sub_smul, one_smul]; abel
    have hQsimp : Z' t * (M t u)⁻¹ + (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹) =
        (M t u)⁻¹ * Z' t * (M t u)⁻¹ := by
      have hcomm_sub : (Z t - 1) * (M t u)⁻¹ = (M t u)⁻¹ * (Z t - 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm_Z_Minv]
      calc Z' t * (M t u)⁻¹ + (Z t - 1) * (-(M t u)⁻¹ * ((1 - u) • Z' t) * (M t u)⁻¹)
          = (M t u)⁻¹ * M t u * Z' t * (M t u)⁻¹ -
              (M t u)⁻¹ * ((1 - u) • (Z t - 1)) * Z' t * (M t u)⁻¹ := by
            rw [hMM', Matrix.one_mul]
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
              smul_neg, ← Matrix.mul_assoc]
            rw [hcomm_sub, ← sub_eq_add_neg]
        _ = (M t u)⁻¹ * (M t u - (1 - u) • (Z t - 1)) * Z' t * (M t u)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = (M t u)⁻¹ * Z' t * (M t u)⁻¹ := by rw [hsub_id, Matrix.mul_one]
    have hQZ_deriv' (i j : ι) :
        HasDerivAt (fun s ↦ ((Z s - 1) * (M s u)⁻¹) i j)
          (((M t u)⁻¹ * Z' t * (M t u)⁻¹) i j) t := by
      rw [← hQsimp]; exact hQZ_deriv i j
    have hall := hmul_deriv A A' (fun s ↦ (Z s - 1) * (M s u)⁻¹)
      (fun s ↦ (M s u)⁻¹ * Z' s * (M s u)⁻¹) (hA_deriv t) hQZ_deriv'
    have htr_d : HasDerivAt (fun s ↦ (A s * ((Z s - 1) * (M s u)⁻¹)).trace)
        ((A' t * ((Z t - 1) * (M t u)⁻¹) + A t * ((M t u)⁻¹ * Z' t * (M t u)⁻¹)).trace) t := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact HasDerivAt.fun_sum fun i _ ↦ hall i i
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr_d
    convert hre_d using 1
    · ext s; simp only [G, Function.comp_apply, Complex.reCLM_apply, Matrix.mul_assoc]
    · simp only [G', Matrix.trace_add, map_add, Complex.reCLM_apply, Matrix.mul_assoc]
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hG'_cont_joint.mono (Set.prod_mono (Set.subset_univ _) subset_rfl))
  have hball : Icc (t₀ - 1) (t₀ + 1) ∈ nhds t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hG'_cont_t0 : ContinuousOn (G' t₀) (Icc (0 : ℝ) 1) :=
    continuousOn_uncurry_right hG'_cont_joint t₀
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := t₀) (F := G) (F' := G')
    (bound := fun _ ↦ C) hball
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      exact ((hG_cont t).intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable)
    ((hG_cont t₀).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [Set.uIoc_of_le zero_le_one]
      exact (hG'_cont_t0.intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu t ht ↦
      hC (t, u) ⟨ht, by rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu t _ ↦
      hG_diff u (by rw [Set.uIoc_of_le zero_le_one] at hu; exact Ioc_subset_Icc_self hu) t)
  have heval : ∫ u in (0 : ℝ)..1, G' t₀ u =
      (A' t₀ * cfc Real.log (Z t₀)).trace.re +
      ∫ u in (0 : ℝ)..1, (A t₀ * (M t₀ u)⁻¹ * Z' t₀ * (M t₀ u)⁻¹).trace.re := by
    have hc1 : ContinuousOn (fun u ↦ (A' t₀ * (Z t₀ - 1) * (M t₀ u)⁻¹).trace.re)
        (Icc (0 : ℝ) 1) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (hinv_u t₀ j i)
    have hc2 : ContinuousOn
        (fun u ↦ (A t₀ * (M t₀ u)⁻¹ * Z' t₀ * (M t₀ u)⁻¹).trace.re) (Icc (0 : ℝ) 1) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.mul (hinv_u t₀ l k)).mul
            continuousOn_const).mul (hinv_u t₀ j i)
    simp only [G']
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one),
      ← trace_mul_cfc_log_eq_integral (A' t₀) (hZ_pd t₀)]
  have hcomb : HasDerivAt (fun t ↦ (A t * cfc Real.log (Z t)).trace.re + (A t).trace.re)
      (((A' t₀ * cfc Real.log (Z t₀)).trace.re +
        ∫ u in (0 : ℝ)..1, (A t₀ * (M t₀ u)⁻¹ * Z' t₀ * (M t₀ u)⁻¹).trace.re) +
        (A' t₀).trace.re) t₀ := by
    have hd1 : HasDerivAt (fun t ↦ (A t * cfc Real.log (Z t)).trace.re)
        ((A' t₀ * cfc Real.log (Z t₀)).trace.re +
          ∫ u in (0 : ℝ)..1, (A t₀ * (M t₀ u)⁻¹ * Z' t₀ * (M t₀ u)⁻¹).trace.re) t₀ := by
      rw [← heval]; simpa only [← hG_eq] using hmain.2
    exact hd1.fun_add htrA
  convert hcomb using 1
  · ext t; simp only [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re]
  · simp only [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re]; ring

end Papers.arxiv_2011_12173
