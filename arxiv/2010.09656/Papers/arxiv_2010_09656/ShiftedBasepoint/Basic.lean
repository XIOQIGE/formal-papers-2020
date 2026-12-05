module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shifted Base-Point Polynomials and Trace-Moment Majorization (`arXiv:2010.09656v5`)

Foundational definitions and analytic bounds for Section 10 and Appendix A of
Philip A. Etter and Lexing Ying, *Operator Shifting for Noisy Elliptic Systems*
(`arXiv:2010.09656v5`):

1. **Trace-moment majorization (Lemma 10.1, `inequalitylemma`, lines 1223–1229, proof Appendix A
   lines 1830–1872)**:
   `posSemidef_trace_pow_mul_ineq` and `inequalitylemma`, proved via scalar factorization,
   spectral decomposition, and product-measure integration.
2. **Shifted window functions and primitive/composite polynomials (`eq:windowfuncdefs`, lines
   1256–1265)**:
   `shiftedEta`, `shiftedWindowNum`, `shiftedWindowDenom`, `shiftedPrimmNum`, `shiftedPrimmDenom`,
   `shiftedGenPolyNum`, `shiftedGenPolyDenom`, `shiftedSubPoly`, monotonicity, tail bounds, and
   power-series limits.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2010_09656

/-! ### 1. Trace-Moment Majorization (`inequalitylemma`) -/

section InequalityLemma

private lemma scalar_pow_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {j k r : ℕ}
    (hrj : r ≤ j) (hjk : j ≤ k) :
    a ^ j * b ^ k + b ^ j * a ^ k ≤
      a ^ (j - r) * b ^ (k + r) + b ^ (j - r) * a ^ (k + r) := by
  have hj : (j - r) + r = j := Nat.sub_add_cancel hrj
  have hk : (j - r) + (k - j) + r = k := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel hrj, Nat.add_sub_of_le hjk]
  have hkr : (j - r) + (k - j) + r + r = k + r := by rw [hk]
  have haj : a ^ j = a ^ (j - r) * a ^ r := by rw [← pow_add, hj]
  have hbj : b ^ j = b ^ (j - r) * b ^ r := by rw [← pow_add, hj]
  have hak : a ^ k = a ^ (j - r) * a ^ (k - j) * a ^ r := by rw [← pow_add, ← pow_add, hk]
  have hbk : b ^ k = b ^ (j - r) * b ^ (k - j) * b ^ r := by rw [← pow_add, ← pow_add, hk]
  have hakr : a ^ (k + r) = a ^ (j - r) * a ^ (k - j) * a ^ r * a ^ r := by
    rw [← pow_add, ← pow_add, ← pow_add, hkr]
  have hbkr : b ^ (k + r) = b ^ (j - r) * b ^ (k - j) * b ^ r * b ^ r := by
    rw [← pow_add, ← pow_add, ← pow_add, hkr]
  have hfac :
      (a ^ (j - r) * b ^ (k + r) + b ^ (j - r) * a ^ (k + r)) -
        (a ^ j * b ^ k + b ^ j * a ^ k) =
      (a * b) ^ (j - r) * (a ^ (k - j) * a ^ r - b ^ (k - j) * b ^ r) * (a ^ r - b ^ r) := by
    rw [haj, hbj, hak, hbk, hakr, hbkr, mul_pow]; ring
  have hsign : 0 ≤ (a ^ (j - r) * b ^ (k + r) + b ^ (j - r) * a ^ (k + r)) -
      (a ^ j * b ^ k + b ^ j * a ^ k) := by
    rw [hfac]
    rcases le_total a b with hab | hba
    · have h1 : a ^ (k - j) * a ^ r ≤ b ^ (k - j) * b ^ r := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_left₀ ha hab _
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1))
        (sub_nonpos.mpr (pow_le_pow_left₀ ha hab _))
    · have h1 : b ^ (k - j) * b ^ r ≤ a ^ (k - j) * a ^ r := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_left₀ hb hba _
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1))
        (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _))
  linarith

lemma aeval_eq_spectral_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (p : Polynomial ℝ) :
    Polynomial.aeval X p =
      (hX.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun i ↦ p.eval (hX.eigenvalues i)) *
        star (hX.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hspec : X = U * diagonal hX.eigenvalues * star U := by
    have h0 := hX.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using h0
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, eval_add, ihp, ihq]
    have hd : diagonal (fun i ↦ p.eval (hX.eigenvalues i) + q.eval (hX.eigenvalues i)) =
        diagonal (fun i ↦ p.eval (hX.eigenvalues i)) +
          diagonal (fun i ↦ q.eval (hX.eigenvalues i)) := by
      ext i j; simp [diagonal_apply]; split_ifs <;> simp
    rw [hd, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    have hpow : X ^ n = U * diagonal (fun i ↦ hX.eigenvalues i ^ n) * star U := by
      induction n with
      | zero => simp [hU2]
      | succ m ih =>
        rw [pow_succ, ih]
        nth_rw 2 [hspec]
        calc (U * diagonal (fun i ↦ hX.eigenvalues i ^ m) * star U) *
              (U * diagonal hX.eigenvalues * star U)
            = U * (diagonal (fun i ↦ hX.eigenvalues i ^ m) *
                ((star U * U) * diagonal hX.eigenvalues)) * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun i ↦ hX.eigenvalues i ^ m) *
                diagonal hX.eigenvalues) * star U := by rw [hU1, Matrix.one_mul]
          _ = U * diagonal (fun i ↦ hX.eigenvalues i ^ (m + 1)) * star U := by
              rw [diagonal_mul_diagonal]
              have hpow1 : (fun i ↦ hX.eigenvalues i ^ m * hX.eigenvalues i) =
                  (fun i ↦ hX.eigenvalues i ^ (m + 1)) := by ext i; rw [pow_succ]
              rw [hpow1]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, aeval_C, aeval_X_pow, eval_mul, eval_C, eval_pow, eval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow]
    have hd : diagonal (fun i ↦ a * hX.eigenvalues i ^ n) =
        a • diagonal (fun i ↦ hX.eigenvalues i ^ n) := by
      ext i j; simp [diagonal_apply]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]

private lemma trace_transpose_mul_pow_mul_eq_sum_eigenvalues {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (S : Matrix ι κ ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ e : ℕ, (Sᵀ * P ^ e * S).trace = ∑ i, w i * (hP.1.eigenvalues i) ^ e := by
  let U : Matrix ι ι ℝ := hP.1.eigenvectorUnitary
  let M : Matrix ι κ ℝ := (star U) * S
  refine ⟨fun i ↦ ∑ l : κ, M i l ^ 2, fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    fun e ↦ ?_⟩
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpow : P ^ e = U * diagonal (fun i ↦ (hP.1.eigenvalues i) ^ e) * star U := by
    have h := aeval_eq_spectral_diagonal hP.1 (Polynomial.X ^ e)
    simpa only [map_pow, aeval_X, eval_pow, eval_X] using h
  have hM_tr : Mᵀ = Sᵀ * U := by
    simp only [M, transpose_mul, hU_star, transpose_transpose]
  have hconj : Sᵀ * P ^ e * S = Mᵀ * diagonal (fun i ↦ (hP.1.eigenvalues i) ^ e) * M := by
    rw [hpow]
    calc Sᵀ * (U * diagonal (fun i ↦ hP.1.eigenvalues i ^ e) * star U) * S
        = (Sᵀ * U) * diagonal (fun i ↦ hP.1.eigenvalues i ^ e) * ((star U) * S) := by
          simp only [Matrix.mul_assoc]
      _ = Mᵀ * diagonal (fun i ↦ hP.1.eigenvalues i ^ e) * M := by rw [hM_tr]
  rw [hconj, trace]
  simp only [diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Two-matrix trace-moment inequality for positive semidefinite matrices `P` and `Q`:
for `r ≤ j ≤ k` and any `S`,
`tr(Sᵀ P^j S) tr(Sᵀ Q^k S) + tr(Sᵀ Q^j S) tr(Sᵀ P^k S) ≤`
`tr(Sᵀ P^(j-r) S) tr(Sᵀ Q^(k+r) S) + tr(Sᵀ Q^(j-r) S) tr(Sᵀ P^(k+r) S)`. -/
theorem posSemidef_trace_pow_mul_ineq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (S : Matrix ι κ ℝ)
    {j k r : ℕ} (hrj : r ≤ j) (hjk : j ≤ k) :
    (Sᵀ * P ^ j * S).trace * (Sᵀ * Q ^ k * S).trace +
      (Sᵀ * Q ^ j * S).trace * (Sᵀ * P ^ k * S).trace ≤
    (Sᵀ * P ^ (j - r) * S).trace * (Sᵀ * Q ^ (k + r) * S).trace +
      (Sᵀ * Q ^ (j - r) * S).trace * (Sᵀ * P ^ (k + r) * S).trace := by
  obtain ⟨wP, hwP, htrP⟩ := trace_transpose_mul_pow_mul_eq_sum_eigenvalues hP S
  obtain ⟨wQ, hwQ, htrQ⟩ := trace_transpose_mul_pow_mul_eq_sum_eigenvalues hQ S
  have hprod : ∀ a b c d : ι → ℝ,
      (∑ i, a i) * (∑ l, b l) + (∑ l, c l) * (∑ i, d i) =
        ∑ i, ∑ l, (a i * b l + c l * d i) := fun a b c d ↦ by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [1]; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  rw [htrP, htrQ, htrQ, htrP, htrP, htrQ, htrQ, htrP, hprod, hprod]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
  have hsc := scalar_pow_ineq (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg l) hrj hjk
  have hmul := mul_le_mul_of_nonneg_left hsc (mul_nonneg (hwP i) (hwQ l))
  linarith

/-- For a random positive-semidefinite matrix `Xhat` over a probability space `(Ω, μ)`,
any matrix `S`, and exponents `r ≤ j ≤ k` with integrable trace moments,
`E[tr(Sᵀ Xhat^j S)] E[tr(Sᵀ Xhat^k S)] ≤`
`E[tr(Sᵀ Xhat^(j - r) S)] E[tr(Sᵀ Xhat^(k + r) S)]`. -/
theorem inequalitylemma {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Xhat : Ω → Matrix ι ι ℝ} (hX_psd : ∀ᵐ ω ∂μ, (Xhat ω).PosSemidef)
    (S : Matrix ι κ ℝ) {j k r : ℕ} (hrj : r ≤ j) (hjk : j ≤ k)
    (h_int : ∀ e ∈ ({j, k, j - r, k + r} : Finset ℕ),
      Integrable (fun ω ↦ (Sᵀ * (Xhat ω) ^ e * S).trace) μ) :
    (∫ ω, (Sᵀ * (Xhat ω) ^ j * S).trace ∂μ) * (∫ ω, (Sᵀ * (Xhat ω) ^ k * S).trace ∂μ) ≤
      (∫ ω, (Sᵀ * (Xhat ω) ^ (j - r) * S).trace ∂μ) *
        (∫ ω, (Sᵀ * (Xhat ω) ^ (k + r) * S).trace ∂μ) := by
  let f : ℕ → Ω → ℝ := fun e ω ↦ (Sᵀ * (Xhat ω) ^ e * S).trace
  have hj_int : Integrable (f j) μ := h_int j (by simp)
  have hk_int : Integrable (f k) μ := h_int k (by simp)
  have hjr_int : Integrable (f (j - r)) μ := h_int (j - r) (by simp)
  have hkr_int : Integrable (f (k + r)) μ := h_int (k + r) (by simp)
  have h_ae_prod : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
      (Xhat p.1).PosSemidef ∧ (Xhat p.2).PosSemidef :=
    (Measure.quasiMeasurePreserving_fst.ae hX_psd).and
      (Measure.quasiMeasurePreserving_snd.ae hX_psd)
  have h_le_ae : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
      f j p.1 * f k p.2 + f k p.1 * f j p.2 ≤
        f (j - r) p.1 * f (k + r) p.2 + f (k + r) p.1 * f (j - r) p.2 := by
    filter_upwards [h_ae_prod] with p hp
    have h := posSemidef_trace_pow_mul_ineq hp.1 hp.2 S hrj hjk
    linarith
  have h_mono :
      ∫ p : Ω × Ω, (f j p.1 * f k p.2 + f k p.1 * f j p.2) ∂(μ.prod μ) ≤
        ∫ p : Ω × Ω, (f (j - r) p.1 * f (k + r) p.2 + f (k + r) p.1 * f (j - r) p.2)
          ∂(μ.prod μ) :=
    integral_mono_ae ((hj_int.mul_prod hk_int).add (hk_int.mul_prod hj_int))
      ((hjr_int.mul_prod hkr_int).add (hkr_int.mul_prod hjr_int)) h_le_ae
  have hL : ∫ p : Ω × Ω, (f j p.1 * f k p.2 + f k p.1 * f j p.2) ∂(μ.prod μ) =
      (∫ ω, f j ω ∂μ) * (∫ ω, f k ω ∂μ) + (∫ ω, f k ω ∂μ) * (∫ ω, f j ω ∂μ) := by
    rw [integral_add (hj_int.mul_prod hk_int) (hk_int.mul_prod hj_int),
      integral_prod_mul, integral_prod_mul]
  have hR : ∫ p : Ω × Ω, (f (j - r) p.1 * f (k + r) p.2 + f (k + r) p.1 * f (j - r) p.2)
        ∂(μ.prod μ) =
      (∫ ω, f (j - r) ω ∂μ) * (∫ ω, f (k + r) ω ∂μ) +
        (∫ ω, f (k + r) ω ∂μ) * (∫ ω, f (j - r) ω ∂μ) := by
    rw [integral_add (hjr_int.mul_prod hkr_int) (hkr_int.mul_prod hjr_int),
      integral_prod_mul, integral_prod_mul]
  rw [hL, hR] at h_mono
  linarith

end InequalityLemma

/-! ### 2. Shifted Window Functions and Primitive Polynomials -/

section ShiftedPolynomials

/-- Transformed-mean parameter `η(α) = 1 - α⁻¹`. -/
def shiftedEta (α : ℝ) : ℝ := 1 - α⁻¹

lemma shiftedEta_def (α : ℝ) : shiftedEta α = 1 - α⁻¹ := rfl

lemma shiftedEta_nonneg {α : ℝ} (hα : 1 ≤ α) : 0 ≤ shiftedEta α :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ hα)

lemma shiftedEta_lt_one {α : ℝ} (hα : 0 < α) : shiftedEta α < 1 :=
  sub_lt_self _ (inv_pos.mpr hα)

lemma one_sub_shiftedEta (α : ℝ) : 1 - shiftedEta α = α⁻¹ := by rw [shiftedEta_def]; ring

/-- Shifted numerator window function `ω_α^N(k)`. -/
def shiftedWindowNum (α : ℝ) (N k : ℕ) : ℝ :=
  if k ≤ N then (k + 1 : ℝ) - ∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k) else 0

lemma shiftedWindowNum_def (α : ℝ) (N k : ℕ) :
    shiftedWindowNum α N k =
      if k ≤ N then (k + 1 : ℝ) - ∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k) else 0 := rfl

@[simp, grind =]
lemma shiftedWindowNum_of_gt {α : ℝ} {N k : ℕ} (hk : N < k) : shiftedWindowNum α N k = 0 := by
  rw [shiftedWindowNum_def, ite_eq_right_iff]; intro hle; omega

lemma shiftedWindowNum_of_le {α : ℝ} {N k : ℕ} (hk : k ≤ N) :
    shiftedWindowNum α N k = (k + 1 : ℝ) - ∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k) := by
  rw [shiftedWindowNum_def, ite_eq_left_iff]; intro hnot; exact absurd hk hnot

/-- Shifted denominator window function `ω_{α,*}^N(k)`. -/
def shiftedWindowDenom (N k : ℕ) : ℝ := if k ≤ N then (k + 1 : ℝ) else 0

lemma shiftedWindowDenom_def (N k : ℕ) :
    shiftedWindowDenom N k = if k ≤ N then (k + 1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma shiftedWindowDenom_of_gt {N k : ℕ} (hk : N < k) : shiftedWindowDenom N k = 0 := by
  rw [shiftedWindowDenom_def, ite_eq_right_iff]; intro hle; omega

lemma shiftedWindowDenom_of_le {N k : ℕ} (hk : k ≤ N) : shiftedWindowDenom N k = (k + 1 : ℝ) := by
  rw [shiftedWindowDenom_def, ite_eq_left_iff]; intro hnot; exact absurd hk hnot

private lemma sum_Icc_sub_eq_sum_range (f : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.Icc k N, f (j - k) = ∑ m ∈ Finset.range (N + 1 - k), f m := by
  refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro m hm; rw [Finset.mem_range] at hm; exact ⟨m + k, Finset.mem_Icc.mpr (by omega), by omega⟩

lemma shiftedWindowNum_eq_sub_add_tail {α : ℝ} (hα : α ≠ 0) {N k : ℕ} (hk : k ≤ N) :
    shiftedWindowNum α N k = (k + 1 - α) + α * shiftedEta α ^ (N + 1 - k) := by
  rw [shiftedWindowNum_of_le hk, sum_Icc_sub_eq_sum_range (fun m ↦ shiftedEta α ^ m) hk]
  have hgeom : α⁻¹ * ∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m =
      1 - shiftedEta α ^ (N + 1 - k) := by
    rw [← one_sub_shiftedEta α]; have h := geom_sum_mul (shiftedEta α) (N + 1 - k); linarith
  have hsum : ∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m =
      α * (1 - shiftedEta α ^ (N + 1 - k)) := by
    calc _ = α * (α⁻¹ * ∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
      _ = α * (1 - shiftedEta α ^ (N + 1 - k)) := by rw [hgeom]
  rw [hsum]; ring

/-- Shifted numerator primitive polynomial `Δ_α^k(x)`. -/
def shiftedPrimmNum (α : ℝ) (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (k + 1 : ℝ) * Polynomial.X ^ k -
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (shiftedEta α ^ j) * Polynomial.X ^ (k - j)

lemma shiftedPrimmNum_def (α : ℝ) (k : ℕ) :
    shiftedPrimmNum α k = Polynomial.C (k + 1 : ℝ) * Polynomial.X ^ k -
      ∑ j ∈ Finset.range (k + 1), Polynomial.C (shiftedEta α ^ j) * Polynomial.X ^ (k - j) := rfl

@[simp, grind =]
lemma shiftedPrimmNum_zero (α : ℝ) : shiftedPrimmNum α 0 = 0 := by simp [shiftedPrimmNum_def]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (k : ℕ) : (∑ m ∈ s, f m).coeff k = ∑ m ∈ s, (f m).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ k) f s

lemma shiftedPrimmNum_coeff (α : ℝ) (m k : ℕ) :
    (shiftedPrimmNum α m).coeff k =
      if k = m then (m + 1 : ℝ) - 1
      else if k < m then -(shiftedEta α ^ (m - k)) else 0 := by
  rw [shiftedPrimmNum_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    poly_finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj _; rw [Finset.mem_range] at hj; rw [ite_eq_right_iff]; intro h; omega
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hm
  · simp only [hkm, ↓reduceIte]
    by_cases hlt : k < m
    · simp only [hlt, ↓reduceIte, zero_sub]
      rw [Finset.sum_eq_single (m - k)]
      · simp [Nat.sub_sub_self hlt.le]
      · intro j hj _; rw [Finset.mem_range] at hj; rw [ite_eq_right_iff]; intro h; omega
      · intro hm; rw [Finset.mem_range] at hm; omega
    · simp only [hlt, ↓reduceIte, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [ite_eq_right_iff]; intro h; omega

/-- Shifted denominator primitive polynomial `Δ_{α,*}^k(x) = (k + 1) x^k`. -/
def shiftedPrimmDenom (k : ℕ) : Polynomial ℝ := Polynomial.C (k + 1 : ℝ) * Polynomial.X ^ k

lemma shiftedPrimmDenom_def (k : ℕ) :
    shiftedPrimmDenom k = Polynomial.C (k + 1 : ℝ) * Polynomial.X ^ k := rfl

@[simp, grind =]
lemma shiftedPrimmDenom_coeff (m k : ℕ) :
    (shiftedPrimmDenom m).coeff k = if k = m then (m + 1 : ℝ) else 0 := by
  rw [shiftedPrimmDenom_def, Polynomial.coeff_C_mul_X_pow]

@[simp, grind =]
lemma shiftedPrimmDenom_eval (m : ℕ) (x : ℝ) :
    (shiftedPrimmDenom m).eval x = (m + 1 : ℝ) * x ^ m := by simp [shiftedPrimmDenom_def]

/-- Shifted composite numerator polynomial `Ω_α^N = ∑_{k=0}^N Δ_α^k`. -/
def shiftedGenPolyNum (α : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), shiftedPrimmNum α k

lemma shiftedGenPolyNum_def (α : ℝ) (N : ℕ) :
    shiftedGenPolyNum α N = ∑ k ∈ Finset.range (N + 1), shiftedPrimmNum α k := rfl

/-- Shifted composite denominator polynomial `Ω_{α,*}^N = ∑_{k=0}^N Δ_{α,*}^k`. -/
def shiftedGenPolyDenom (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), shiftedPrimmDenom k

lemma shiftedGenPolyDenom_def (N : ℕ) :
    shiftedGenPolyDenom N = ∑ k ∈ Finset.range (N + 1), shiftedPrimmDenom k := rfl

/-- Tail subtraction polynomial `shiftedGenPolyDenom N - shiftedGenPolyNum α N`. -/
def shiftedSubPoly (α : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k)) * Polynomial.X ^ k

lemma shiftedSubPoly_def (α : ℝ) (N : ℕ) :
    shiftedSubPoly α N = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k)) * Polynomial.X ^ k := rfl

lemma shiftedGenPolyNum_coeff (α : ℝ) (N k : ℕ) :
    (shiftedGenPolyNum α N).coeff k = shiftedWindowNum α N k := by
  rw [shiftedGenPolyNum_def, poly_finset_sum_coeff]; simp_rw [shiftedPrimmNum_coeff]
  by_cases hk : k ≤ N
  · rw [shiftedWindowNum_of_le hk]
    have hsplit : Finset.range (N + 1) = insert k (Finset.Icc (k + 1) N ∪ Finset.range k) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
    have hd1 : k ∉ Finset.Icc (k + 1) N ∪ Finset.range k := by simp
    have hd2 : Disjoint (Finset.Icc (k + 1) N) (Finset.range k) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_range] at hm1 hm2; omega
    rw [hsplit, Finset.sum_insert hd1, Finset.sum_union hd2]
    have hlow : ∑ m ∈ Finset.range k, (if k = m then (m + 1 : ℝ) - 1
        else if k < m then -(shiftedEta α ^ (m - k)) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm; simp [show k ≠ m by omega, show ¬ (k < m) by omega]
    have hhigh : ∑ m ∈ Finset.Icc (k + 1) N, (if k = m then (m + 1 : ℝ) - 1
        else if k < m then -(shiftedEta α ^ (m - k)) else 0) =
        -∑ m ∈ Finset.Icc (k + 1) N, shiftedEta α ^ (m - k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; simp [show k ≠ m by omega, show k < m by omega]
    have hIcc : ∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k) =
        1 + ∑ j ∈ Finset.Icc (k + 1) N, shiftedEta α ^ (j - k) := by
      have hi : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hi, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
    simp only [↓reduceIte, hlow, hhigh, hIcc]; ring
  · rw [shiftedWindowNum_of_gt (lt_of_not_ge hk)]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; simp [show k ≠ m by omega, show ¬ (k < m) by omega]

lemma shiftedGenPolyDenom_coeff (N k : ℕ) :
    (shiftedGenPolyDenom N).coeff k = shiftedWindowDenom N k := by
  rw [shiftedGenPolyDenom_def, poly_finset_sum_coeff]; simp_rw [shiftedPrimmDenom_coeff]
  by_cases hk : k ≤ N
  · rw [shiftedWindowDenom_of_le hk, Finset.sum_eq_single k]
    · simp
    · intro m _ hne; rw [ite_eq_right_iff]; intro h; exact absurd h hne.symm
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [shiftedWindowDenom_of_gt (lt_of_not_ge hk)]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; rw [ite_eq_right_iff]; intro h; omega

private lemma poly_eq_sum_of_coeff_eq {p : Polynomial ℝ} {N : ℕ} {w : ℕ → ℝ}
    (h1 : ∀ k ≤ N, p.coeff k = w k) (h2 : ∀ k, N < k → p.coeff k = 0) :
    p = ∑ k ∈ Finset.range (N + 1), Polynomial.C (w k) * Polynomial.X ^ k := by
  ext k; rw [poly_finset_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · rw [h1 k hk, Finset.sum_eq_single k]
    · simp
    · intro m _ hne; rw [ite_eq_right_iff]; intro h; exact absurd h hne.symm
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [h2 k (lt_of_not_ge hk)]; symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; rw [ite_eq_right_iff]; intro h; omega

lemma shiftedGenPolyNum_eq_sum_window (α : ℝ) (N : ℕ) :
    shiftedGenPolyNum α N =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (shiftedWindowNum α N k) * Polynomial.X ^ k :=
  poly_eq_sum_of_coeff_eq (fun k _ ↦ by rw [shiftedGenPolyNum_coeff])
    (fun k hk ↦ by rw [shiftedGenPolyNum_coeff, shiftedWindowNum_of_gt hk])

lemma shiftedGenPolyDenom_eq_sum_window (N : ℕ) :
    shiftedGenPolyDenom N =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (shiftedWindowDenom N k) * Polynomial.X ^ k :=
  poly_eq_sum_of_coeff_eq (fun k _ ↦ by rw [shiftedGenPolyDenom_coeff])
    (fun k hk ↦ by rw [shiftedGenPolyDenom_coeff, shiftedWindowDenom_of_gt hk])

lemma shiftedGenPolyNum_eq_denom_sub (α : ℝ) (N : ℕ) :
    shiftedGenPolyNum α N = shiftedGenPolyDenom N - shiftedSubPoly α N := by
  rw [shiftedGenPolyNum_eq_sum_window, shiftedGenPolyDenom_eq_sum_window, shiftedSubPoly_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [shiftedWindowNum_of_le (by omega), shiftedWindowDenom_of_le (by omega), ← sub_mul, ← map_sub]

lemma shiftedSubPoly_succ (α : ℝ) (N : ℕ) :
    shiftedSubPoly α (N + 1) = shiftedSubPoly α N +
      ∑ k ∈ Finset.range (N + 2),
        Polynomial.C (shiftedEta α ^ (N + 1 - k)) * Polynomial.X ^ k := by
  rw [shiftedSubPoly_def, shiftedSubPoly_def, Finset.sum_range_succ,
    Finset.sum_range_succ (n := N + 1)]
  have h1 : ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (∑ j ∈ Finset.Icc k (N + 1), shiftedEta α ^ (j - k)) * Polynomial.X ^ k =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (∑ j ∈ Finset.Icc k N, shiftedEta α ^ (j - k)) * Polynomial.X ^ k +
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (shiftedEta α ^ (N + 1 - k)) * Polynomial.X ^ k := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hi : Finset.Icc k (N + 1) = insert (N + 1) (Finset.Icc k N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hi, Finset.sum_insert (by simp), map_add, add_mul, add_comm]
  rw [h1, Finset.Icc_self (N + 1), Finset.sum_singleton, Nat.sub_self, pow_zero]; ring

lemma shiftedSubPoly_eval_nonneg {α : ℝ} (hα : 1 ≤ α) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    0 ≤ (shiftedSubPoly α N).eval x := by
  rw [shiftedSubPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (shiftedEta_nonneg hα) _)
    (pow_nonneg hx _)

lemma shiftedSubPoly_eval_mono {α : ℝ} (hα : 1 ≤ α) {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun N ↦ (shiftedSubPoly α N).eval x) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [shiftedSubPoly_succ, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (N + 2), (Polynomial.evalRingHom x)
      (Polynomial.C (shiftedEta α ^ (N + 1 - k)) * Polynomial.X ^ k) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_nonneg (pow_nonneg (shiftedEta_nonneg hα) _) (pow_nonneg hx _)
  linarith

lemma shiftedGenPolyDenom_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    0 ≤ (shiftedGenPolyDenom N).eval x := by
  rw [shiftedGenPolyDenom_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, shiftedPrimmDenom_eval]; positivity

lemma shiftedGenPolyDenom_eval_mono {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun N ↦ (shiftedGenPolyDenom N).eval x) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [shiftedGenPolyDenom_def, shiftedGenPolyDenom_def]
  conv_rhs => rw [Finset.sum_range_succ, Polynomial.eval_add, shiftedPrimmDenom_eval]
  have h0 : 0 ≤ ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) := by positivity
  linarith

private lemma shiftedSubPoly_eval_eq_aux {α : ℝ} (hα : α ≠ 0) (x : ℝ) (N : ℕ) :
    (shiftedSubPoly α N).eval x = α * ∑ k ∈ Finset.range (N + 1), x ^ k -
      α * ∑ k ∈ Finset.range (N + 1), shiftedEta α ^ (N + 1 - k) * x ^ k := by
  rw [shiftedSubPoly_def, ← Polynomial.coe_evalRingHom, map_sum, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [sum_Icc_sub_eq_sum_range (fun m ↦ shiftedEta α ^ m) (by omega)]
  have hgeom : α⁻¹ * ∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m =
      1 - shiftedEta α ^ (N + 1 - k) := by
    rw [← one_sub_shiftedEta α]; have h := geom_sum_mul (shiftedEta α) (N + 1 - k); linarith
  calc (∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m) * x ^ k
      = α * (α⁻¹ * ∑ m ∈ Finset.range (N + 1 - k), shiftedEta α ^ m) * x ^ k := by
        rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    _ = α * (x ^ k - shiftedEta α ^ (N + 1 - k) * x ^ k) := by rw [hgeom]; ring

lemma shiftedSubPoly_eval_le {α : ℝ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (shiftedSubPoly α N).eval x ≤ α * (1 - x)⁻¹ := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hη0 : 0 ≤ shiftedEta α := shiftedEta_nonneg hα
  rw [shiftedSubPoly_eval_eq_aux hα0.ne', ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hα0.le
  have hle : ∑ k ∈ Finset.range (N + 1), (x ^ k - shiftedEta α ^ (N + 1 - k) * x ^ k) ≤
      ∑ k ∈ Finset.range (N + 1), x ^ k := Finset.sum_le_sum fun k _ ↦ by
    linarith [mul_nonneg (pow_nonneg hη0 (N + 1 - k)) (pow_nonneg hx0 k)]
  have hg := hasSum_geometric_of_lt_one hx0 hx1
  exact hle.trans ((hg.summable.sum_le_tsum _ fun _ _ ↦ pow_nonneg hx0 _).trans_eq hg.tsum_eq)

lemma shiftedGenPolyDenom_eval_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (shiftedGenPolyDenom N).eval x ≤ (1 - x)⁻¹ ^ 2 := by
  rw [shiftedGenPolyDenom_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, shiftedPrimmDenom_eval]
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hadd : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * x ^ k) ((1 - x)⁻¹ ^ 2) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm) using 1
    · ext k; ring
    · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'; field_simp; ring
  exact (hadd.summable.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ by positivity).trans_eq
    hadd.tsum_eq

private lemma tendsto_nat_add_one_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * r ^ (N + 1)) atTop (𝓝 0) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
  convert ht.comp (tendsto_add_atTop_nat 1) using 1; ext N; simp [Nat.cast_add]

lemma tendsto_shiftedSubPoly_eval {α : ℝ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N ↦ (shiftedSubPoly α N).eval x) atTop (𝓝 (α * (1 - x)⁻¹)) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hη0 : 0 ≤ shiftedEta α := shiftedEta_nonneg hα
  simp_rw [shiftedSubPoly_eval_eq_aux hα0.ne']
  have hmain : Tendsto (fun N ↦ α * ∑ k ∈ Finset.range (N + 1), x ^ k)
      atTop (𝓝 (α * (1 - x)⁻¹)) :=
    Tendsto.const_mul α ((hasSum_geometric_of_lt_one hx0 hx1).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1))
  let r : ℝ := max (shiftedEta α) x
  have hr0 : 0 ≤ r := le_max_of_le_left hη0
  have hr1 : r < 1 := max_lt (shiftedEta_lt_one hα0) hx1
  have htail : Tendsto
      (fun N ↦ α * ∑ k ∈ Finset.range (N + 1), shiftedEta α ^ (N + 1 - k) * x ^ k)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        Tendsto.const_mul α (tendsto_nat_add_one_mul_pow_zero hr0 hr1))
      (fun N ↦ mul_nonneg hα0.le (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (pow_nonneg hη0 _) (pow_nonneg hx0 _))) fun N ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ hα0.le
    calc ∑ k ∈ Finset.range (N + 1), shiftedEta α ^ (N + 1 - k) * x ^ k
        ≤ ∑ k ∈ Finset.range (N + 1), r ^ (N + 1 - k) * r ^ k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul (pow_le_pow_left₀ hη0 (le_max_left _ _) _)
            (pow_le_pow_left₀ hx0 (le_max_right _ _) _) (pow_nonneg hx0 _) (pow_nonneg hr0 _)
      _ = ∑ k ∈ Finset.range (N + 1), r ^ (N + 1) := Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = ((N : ℝ) + 1) * r ^ (N + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  simpa only [sub_zero] using hmain.sub htail

lemma tendsto_shiftedGenPolyDenom_eval {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N ↦ (shiftedGenPolyDenom N).eval x) atTop (𝓝 ((1 - x)⁻¹ ^ 2)) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hadd : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * x ^ k) ((1 - x)⁻¹ ^ 2) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm) using 1
    · ext k; ring
    · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (lt_of_abs_lt hx).ne'; field_simp; ring
  have heq : ∀ N : ℕ, (shiftedGenPolyDenom N).eval x =
      ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) * x ^ k := fun N ↦ by
    rw [shiftedGenPolyDenom_def, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, shiftedPrimmDenom_eval]
  simp_rw [heq]; exact hadd.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma tendsto_shiftedGenPolyNum_eval {α : ℝ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N ↦ (shiftedGenPolyNum α N).eval x) atTop
      (𝓝 ((1 - α * (1 - x)) / (1 - x) ^ 2)) := by
  simp_rw [shiftedGenPolyNum_eq_denom_sub, Polynomial.eval_sub]
  have hd := tendsto_shiftedGenPolyDenom_eval (by rwa [abs_of_nonneg hx0])
  have hs := tendsto_shiftedSubPoly_eval hα hx0 hx1
  have hlim : (1 - x)⁻¹ ^ 2 - α * (1 - x)⁻¹ = (1 - α * (1 - x)) / (1 - x) ^ 2 := by
    have hne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'; field_simp
  rw [← hlim]; exact hd.sub hs

lemma hasSum_shifted_series (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 - α) * x ^ k) ((1 - α * (1 - x)) / (1 - x) ^ 2) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  convert ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_norm_lt_one hnorm)).sub
    ((hasSum_geometric_of_norm_lt_one hnorm).mul_left α) using 1
  · ext k; ring
  · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (lt_of_abs_lt hx).ne'; field_simp; ring

end ShiftedPolynomials

end Papers.arxiv_2010_09656
