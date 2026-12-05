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

public import Papers.arxiv_2011_12173.MatrixLogDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point Matrix Entropy Inequality

This module proves the Ball–Carlen–Lieb / Müller-Hermes–Stilck França–Wolf two-point matrix
2-entropy inequality for arbitrary complex matrices `U, V ∈ M_ι(ℂ)`:

`Ent₂(diag(U + V, U - V)) ≤ Ent₂(U) + Ent₂(V) + 2 ‖V‖₂²`.

## Main results

* `matrixEntropy2_fromBlocks_add_sub_le`: unconditional two-point matrix 2-entropy inequality
  (proved first for Hermitian `U, V` via second-derivative comparison with a compact `[0, 1]`
  resolvent kernel and Step 2 bipartite log-mean bound, then extended to general `U, V` via
  Hermitian dilation).
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Interval

/-- Elementary scalar inequality: for all `x, y ∈ ℝ` and `δ > 0`,
`(x + y)² ∫₀¹ du / (((1-u)(x²+δ) + u)((1-u)(y²+δ) + u)) + log(x²+δ) + log(y²+δ) ≤
  2 log((x²+y²)/2 + δ) + 4`. -/
private theorem scalar_log_kernel_le (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (x + y) ^ 2 *
      (∫ u in (0 : ℝ)..1,
        (1 : ℝ) / (((1 - u) * (x ^ 2 + δ) + u) * ((1 - u) * (y ^ 2 + δ) + u))) +
      Real.log (x ^ 2 + δ) + Real.log (y ^ 2 + δ) ≤
      2 * Real.log ((x ^ 2 + y ^ 2) / 2 + δ) + 4 := by
  have hxp : 0 < x ^ 2 + δ := by positivity
  have hyp : 0 < y ^ 2 + δ := by positivity
  rw [integral_inv_convex_mul hxp hyp]
  by_cases hxy_sq : x ^ 2 + δ = y ^ 2 + δ
  · simp only [hxy_sq, ↓reduceIte]
    have havg : (x ^ 2 + y ^ 2) / 2 + δ = y ^ 2 + δ := by linarith
    rw [havg]
    have h4 : (x + y) ^ 2 ≤ 4 * (y ^ 2 + δ) := by
      have : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : (x + y) ^ 2 * (y ^ 2 + δ)⁻¹ ≤ 4 := by
      rw [mul_inv_le_iff₀ hyp]; linarith
    linarith
  · simp only [hxy_sq, ↓reduceIte]
    have hne : x ≠ y := by intro h; subst h; exact hxy_sq rfl
    have hdiff : (x ^ 2 + δ) - (y ^ 2 + δ) = (x - y) * (x + y) := by ring
    have hquot : (x + y) ^ 2 * ((Real.log (x ^ 2 + δ) - Real.log (y ^ 2 + δ)) /
        ((x ^ 2 + δ) - (y ^ 2 + δ))) + Real.log (x ^ 2 + δ) + Real.log (y ^ 2 + δ) =
        2 * ((x * Real.log (x ^ 2 + δ) - y * Real.log (y ^ 2 + δ)) / (x - y)) := by
      have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
      have hadd_ne : x + y ≠ 0 := by
        intro h; apply hxy_sq; have : x = -y := by linarith
        rw [this]; ring
      rw [hdiff]
      field_simp [hsub_ne, hadd_ne]
      ring
    rw [hquot]
    suffices hlt : ∀ a b : ℝ, b < a →
        (a * Real.log (a ^ 2 + δ) - b * Real.log (b ^ 2 + δ)) / (a - b) ≤
          Real.log ((a ^ 2 + b ^ 2) / 2 + δ) + 2 by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have h := hlt y x h1
        have hsym : (x * Real.log (x ^ 2 + δ) - y * Real.log (y ^ 2 + δ)) / (x - y) =
            (y * Real.log (y ^ 2 + δ) - x * Real.log (x ^ 2 + δ)) / (y - x) := by
          have : x - y = -(y - x) := by ring
          rw [this, div_neg, ← neg_div]; ring
        have havg : (y ^ 2 + x ^ 2) / 2 + δ = (x ^ 2 + y ^ 2) / 2 + δ := by ring
        rw [hsym, ← havg]; linarith
      · linarith [hlt x y h1]
    intro a b hba
    let M : ℝ := (a ^ 2 + b ^ 2) / 2 + δ
    have hM : 0 < M := by positivity
    let φ (s : ℝ) : ℝ := s * Real.log (s ^ 2 + δ)
    let ψ (s : ℝ) : ℝ := (Real.log M + 1 + δ / M) * s + s ^ 3 / (3 * M)
    have hderiv (s : ℝ) : HasDerivAt (fun r ↦ ψ r - φ r)
        ((Real.log M + 1 + δ / M + s ^ 2 / M) -
          (Real.log (s ^ 2 + δ) + 2 * s ^ 2 / (s ^ 2 + δ))) s := by
      have hψ : HasDerivAt ψ (Real.log M + 1 + δ / M + s ^ 2 / M) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (Real.log M + 1 + δ / M) * r)
            (Real.log M + 1 + δ / M) s := by
          simpa using (hasDerivAt_id' s).const_mul (Real.log M + 1 + δ / M)
        have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / (3 * M)) (s ^ 2 / M) s := by
          have hp := (hasDerivAt_pow 3 s).div_const (3 * M)
          convert hp using 1
          field_simp [hM.ne']; ring
        exact h1.fun_add h2
      have hφ : HasDerivAt φ (Real.log (s ^ 2 + δ) + 2 * s ^ 2 / (s ^ 2 + δ)) s := by
        have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 + δ) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).add_const δ
        have hlog := hsq.log (by positivity : s ^ 2 + δ ≠ 0)
        convert (hasDerivAt_id' s).fun_mul hlog using 1
        simp only [one_mul]; ring
      exact hψ.fun_sub hφ
    have hnn (s : ℝ) : 0 ≤ deriv (fun r ↦ ψ r - φ r) s := by
      rw [(hderiv s).deriv]
      have hsp : 0 < s ^ 2 + δ := by positivity
      have hlog_le : Real.log (s ^ 2 + δ) ≤ Real.log M + (s ^ 2 + δ) / M - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hsp hM)
        rw [Real.log_div hsp.ne' hM.ne'] at h
        linarith
      have hfrac : 2 * s ^ 2 / (s ^ 2 + δ) ≤ 2 := by
        rw [div_le_iff₀ hsp]; linarith
      have hadd : (s ^ 2 + δ) / M = s ^ 2 / M + δ / M := add_div _ _ _
      linarith
    have hmono : Monotone (fun r ↦ ψ r - φ r) :=
      monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt) hnn
    have hdiff_le : φ a - φ b ≤ ψ a - ψ b := by
      have := hmono hba.le
      linarith
    have hψ_eval : ψ a - ψ b =
        (a - b) * (Real.log M + 1 + (δ + (a ^ 2 + a * b + b ^ 2) / 3) / M) := by
      simp only [ψ]; field_simp [hM.ne']; ring
    have hcube : δ + (a ^ 2 + a * b + b ^ 2) / 3 ≤ M := by
      have : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      simp only [M]; linarith
    have hdiv_le : (δ + (a ^ 2 + a * b + b ^ 2) / 3) / M ≤ 1 := (div_le_one hM).mpr hcube
    rw [div_le_iff₀ (sub_pos.mpr hba)]
    calc φ a - φ b ≤ ψ a - ψ b := hdiff_le
      _ = (a - b) * (Real.log M + 1 + (δ + (a ^ 2 + a * b + b ^ 2) / 3) / M) := hψ_eval
      _ ≤ (a - b) * (Real.log M + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hba).le
      _ = (Real.log M + 2) * (a - b) := mul_comm _ _

/-- Cyclic trace invariance under conjugation by a unitary matrix. -/
private theorem trace_conj_unitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]

/-- Two-point matrix entropy inequality for Hermitian matrices `U, V`. -/
private theorem matrixEntropy2_fromBlocks_add_sub_le_hermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U V : Matrix ι ι ℂ} (hU : U.IsHermitian) (hV : V.IsHermitian) :
    matrixEntropy2 (Matrix.fromBlocks (U + V) 0 0 (U - V)) ≤
      matrixEntropy2 U + matrixEntropy2 V + 2 * l2NormSq V := by
  by_cases hV0 : l2NormSq V = 0
  · have hV_zero : V = 0 := by
      rw [l2NormSq_eq_sum] at hV0
      have hd : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      have hsum : ∑ i : ι, ∑ j : ι, ‖V i j‖ ^ 2 = 0 := (mul_eq_zero.mp hV0).resolve_left hd
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    subst hV_zero
    simp only [add_zero, sub_zero, matrixEntropy2_fromBlocks_diag, hV0, mul_zero]
    simp only [matrixEntropy2_eq_sub, l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
    ring_nf
    exact le_rfl
  have hv_pos : 0 < l2NormSq V := lt_of_le_of_ne (l2NormSq_nonneg V) (Ne.symm hV0)
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      (normTrace (((U + V) * (U + V) + δ • 1) * cfc Real.log ((U + V) * (U + V) + δ • 1)) +
        normTrace (((U - V) * (U - V) + δ • 1) * cfc Real.log ((U - V) * (U - V) + δ • 1))) / 2 ≤
      normTrace ((U * U + δ • 1) * cfc Real.log (U * U + δ • 1)) -
        (l2NormSq U + δ) * Real.log (l2NormSq U + δ) +
        matrixEntropy2 V +
        (l2NormSq U + δ + l2NormSq V) * Real.log (l2NormSq U + δ + l2NormSq V) +
        2 * l2NormSq V := by
    let C (t : ℝ) : Matrix ι ι ℂ := U + t • V
    let Z (t : ℝ) : Matrix ι ι ℂ := C t * C t + δ • (1 : Matrix ι ι ℂ)
    let Z' (t : ℝ) : Matrix ι ι ℂ := C t * V + V * C t
    let Z'' (_ : ℝ) : Matrix ι ι ℂ := (2 : ℝ) • (V * V)
    have hC_herm (t : ℝ) : (C t).IsHermitian :=
      hU.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hV.eq])
    have hZ_pd (t : ℝ) : (Z t).PosDef := by
      have h1 : (C t * C t).PosSemidef := by
        have hcc : C t * C t = (C t)ᴴ * C t := by rw [(hC_herm t).eq]
        rw [hcc]
        exact Matrix.posSemidef_conjTranspose_mul_self (C t)
      have h2 : (δ • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul hδ
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨h1.isHermitian.add h2.isHermitian, fun x hx ↦ ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add]
      have hx1 : 0 ≤ star x ⬝ᵥ (C t * C t) *ᵥ x :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 x
      have hx2 : 0 < star x ⬝ᵥ (δ • (1 : Matrix ι ι ℂ)) *ᵥ x :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp h2).2 hx
      exact add_pos_of_nonneg_of_pos hx1 hx2
    have hZ_deriv (t : ℝ) (i j : ι) : HasDerivAt (fun s ↦ Z s i j) (Z' t i j) t := by
      have hC_d (a b : ι) : HasDerivAt (fun s ↦ C s a b) (V a b) t := by
        simp only [C, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (V a b)).const_add (U a b)
      have hmul : HasDerivAt (fun s ↦ (C s * C s) i j) ((V * C t + C t * V) i j) t := by
        simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact HasDerivAt.fun_sum fun k _ ↦ (hC_d i k).fun_mul (hC_d k j)
      have hval : (V * C t + C t * V) i j = Z' t i j := by
        simp only [Z', Matrix.add_apply]; ring
      rw [← hval]
      exact hmul.add_const ((δ • (1 : Matrix ι ι ℂ)) i j)
    have hZ'_deriv (t : ℝ) (i j : ι) : HasDerivAt (fun s ↦ Z' s i j) (Z'' t i j) t := by
      have hC_d (a b : ι) : HasDerivAt (fun s ↦ C s a b) (V a b) t := by
        simp only [C, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (V a b)).const_add (U a b)
      have h1 : HasDerivAt (fun s ↦ (C s * V) i j) ((V * V) i j) t := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun k _ ↦ (hC_d i k).mul_const (V k j)
      have h2 : HasDerivAt (fun s ↦ (V * C s) i j) ((V * V) i j) t := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun k _ ↦ (hC_d k j).const_mul (V i k)
      have hsum := h1.fun_add h2
      have hval : (V * V) i j + (V * V) i j = Z'' t i j := by
        simp only [Z'', Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat]; ring
      rw [← hval]
      exact hsum
    have hZ'_cont (i j : ι) : Continuous (fun t ↦ Z' t i j) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hZ'_deriv t i j).continuousAt
    have hZ''_cont (i j : ι) : Continuous (fun t ↦ Z'' t i j) := continuous_const
    let h (t : ℝ) : ℝ := normTrace (Z t * cfc Real.log (Z t))
    let h' (t : ℝ) : ℝ := normTrace (Z' t * (cfc Real.log (Z t) + 1))
    let h'' (t : ℝ) : ℝ :=
      d⁻¹ * ((Z'' t * (cfc Real.log (Z t) + 1)).trace.re +
        ∫ u in (0 : ℝ)..1,
          (Z' t * ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹ * Z' t *
            ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re)
    have hh_d1 (t : ℝ) : HasDerivAt h (h' t) t :=
      (hasDerivAt_trace_mul_log Z Z' t hZ_pd hZ_deriv hZ'_cont).const_mul d⁻¹
    have hh_d2 (t : ℝ) : HasDerivAt h' (h'' t) t :=
      (hasDerivAt_trace_mul_log_add_one Z' Z'' Z Z' t hZ_pd hZ'_deriv hZ''_cont
        hZ_deriv hZ'_cont).const_mul d⁻¹
    have hh''_le (t : ℝ) :
        h'' t ≤ 2 * (l2NormSq V * Real.log (l2NormSq (C t) + δ) +
          matrixEntropy2 V + 3 * l2NormSq V) := by
      let W_eig := (hC_herm t).eigenvectorUnitary
      let c := (hC_herm t).eigenvalues
      let Vtilde : Matrix ι ι ℂ := (W_eig : Matrix ι ι ℂ)ᴴ * V * (W_eig : Matrix ι ι ℂ)
      have hVt_herm : Vtilde.IsHermitian := by
        simp only [Matrix.IsHermitian, Vtilde, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hV.eq, Matrix.mul_assoc]
      have hZ_spec : Z t = (W_eig : Matrix ι ι ℂ) *
          Matrix.diagonal (fun k ↦ ((c k ^ 2 + δ : ℝ) : ℂ)) * (W_eig : Matrix ι ι ℂ)ᴴ := by
        have hC_s : C t = (W_eig : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (c k : ℂ)) *
            (W_eig : Matrix ι ι ℂ)ᴴ := (hC_herm t).spectral_theorem
        have h1 : (1 : Matrix ι ι ℂ) = (W_eig : Matrix ι ι ℂ) * 1 * (W_eig : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.mul_one, unitary_mul_conjTranspose W_eig]
        conv_lhs => simp only [Z]; rw [hC_s, h1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W_eig : Matrix ι ι ℂ)ᴴ (W_eig : Matrix ι ι ℂ),
          unitary_conjTranspose_mul W_eig, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
          ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_add, ← Matrix.add_mul]
        congr 2; ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          Complex.real_smul, Complex.ofReal_add, sq]
        by_cases hij : i = j <;> simp [hij]
      have hterm1 : (Z'' t * (cfc Real.log (Z t) + 1)).trace.re =
          ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
            (Real.log (c i ^ 2 + δ) + Real.log (c j ^ 2 + δ) + 2) := by
        have hD_herm : (Matrix.diagonal fun k ↦ ((c k ^ 2 + δ : ℝ) : ℂ)).IsHermitian :=
          Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
        have hlogZ : cfc Real.log (Z t) + 1 = (W_eig : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦ ((Real.log (c k ^ 2 + δ) + 1 : ℝ) : ℂ)) *
            (W_eig : Matrix ι ι ℂ)ᴴ := by
          rw [hZ_spec, cfc_conj_unitary hD_herm W_eig Real.log,
            cfc_diagonal_ofReal (fun k ↦ c k ^ 2 + δ) Real.log]
          have h1 : (1 : Matrix ι ι ℂ) =
              (W_eig : Matrix ι ι ℂ) * 1 * (W_eig : Matrix ι ι ℂ)ᴴ := by
            rw [Matrix.mul_one, unitary_mul_conjTranspose W_eig]
          conv_lhs => rw [h1]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_add]
          by_cases hij : i = j <;> simp [hij]
        have hVt2 : Vtilde * Vtilde =
            (W_eig : Matrix ι ι ℂ)ᴴ * (V * V) * (W_eig : Matrix ι ι ℂ) := by
          simp only [Vtilde, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (W_eig : Matrix ι ι ℂ) (W_eig : Matrix ι ι ℂ)ᴴ,
            unitary_mul_conjTranspose W_eig, Matrix.one_mul]
        have htr : (Z'' t * (cfc Real.log (Z t) + 1)).trace.re =
            2 * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * (Real.log (c i ^ 2 + δ) + 1) := by
          rw [show Z'' t = (2 : ℝ) • (V * V) from rfl, hlogZ, Matrix.smul_mul, Matrix.trace_smul,
            Complex.real_smul, Complex.re_ofReal_mul]
          congr 1
          have htr' : (V * V * ((W_eig : Matrix ι ι ℂ) *
              Matrix.diagonal (fun k ↦ ((Real.log (c k ^ 2 + δ) + 1 : ℝ) : ℂ)) *
              (W_eig : Matrix ι ι ℂ)ᴴ)).trace =
              (Vtilde * Vtilde *
                Matrix.diagonal (fun k ↦ ((Real.log (c k ^ 2 + δ) + 1 : ℝ) : ℂ))).trace := by
            rw [hVt2]
            simp only [← Matrix.mul_assoc]
            rw [Matrix.trace_mul_comm _ (W_eig : Matrix ι ι ℂ)ᴴ]
            simp only [Matrix.mul_assoc]
          rw [htr', Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_diagonal]
          simp only [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : Vtilde j i = star (Vtilde i j) := by
            have := congrFun (congrFun hVt_herm.eq j) i
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [htr, Finset.mul_sum]
        have hsym : ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c j ^ 2 + δ) =
            ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c i ^ 2 + δ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : Vtilde j i = star (Vtilde i j) := by
            have := congrFun (congrFun hVt_herm.eq j) i
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hji, norm_star]
        calc ∑ i : ι, 2 * ∑ j : ι, ‖Vtilde i j‖ ^ 2 * (Real.log (c i ^ 2 + δ) + 1)
            = (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c i ^ 2 + δ)) +
              (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c i ^ 2 + δ)) +
              ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * 2 := by
                simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum, two_mul]
                have h2 : (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2) +
                    (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2) =
                    ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * 2 := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
                rw [h2]
          _ = (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c i ^ 2 + δ)) +
              (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log (c j ^ 2 + δ)) +
              ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * 2 := by rw [hsym]
          _ = ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
                (Real.log (c i ^ 2 + δ) + Real.log (c j ^ 2 + δ) + 2) := by
                simp only [mul_add, Finset.sum_add_distrib]
      have hterm2 : ∫ u in (0 : ℝ)..1,
          (Z' t * ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹ * Z' t *
            ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re =
          ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * ((c i + c j) ^ 2 *
            ∫ u in (0 : ℝ)..1,
              (1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) * ((1 - u) * (c j ^ 2 + δ) + u))) := by
        have hZ't : (W_eig : Matrix ι ι ℂ)ᴴ * Z' t * (W_eig : Matrix ι ι ℂ) =
            Matrix.of fun i j ↦ ((c i + c j : ℝ) : ℂ) * Vtilde i j := by
          have hC_s : C t = (W_eig : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (c k : ℂ)) *
              (W_eig : Matrix ι ι ℂ)ᴴ := (hC_herm t).spectral_theorem
          ext i j
          simp only [Z', Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.of_apply]
          have h1 : ((W_eig : Matrix ι ι ℂ)ᴴ * (C t * V) * (W_eig : Matrix ι ι ℂ)) i j =
              (c i : ℂ) * Vtilde i j := by
            conv_lhs => rw [hC_s]
            have : (W_eig : Matrix ι ι ℂ)ᴴ * ((W_eig : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ (c k : ℂ)) * (W_eig : Matrix ι ι ℂ)ᴴ * V) *
                (W_eig : Matrix ι ι ℂ) =
                Matrix.diagonal (fun k ↦ (c k : ℂ)) * Vtilde := by
              simp only [Vtilde, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (W_eig : Matrix ι ι ℂ)ᴴ (W_eig : Matrix ι ι ℂ),
                unitary_conjTranspose_mul W_eig, Matrix.one_mul]
            rw [this, Matrix.diagonal_mul]
          have h2 : ((W_eig : Matrix ι ι ℂ)ᴴ * (V * C t) * (W_eig : Matrix ι ι ℂ)) i j =
              Vtilde i j * (c j : ℂ) := by
            conv_lhs => rw [hC_s]
            have : (W_eig : Matrix ι ι ℂ)ᴴ * (V * ((W_eig : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ (c k : ℂ)) * (W_eig : Matrix ι ι ℂ)ᴴ)) *
                (W_eig : Matrix ι ι ℂ) =
                Vtilde * Matrix.diagonal (fun k ↦ (c k : ℂ)) := by
              simp only [Vtilde, Matrix.mul_assoc]
              rw [unitary_conjTranspose_mul W_eig, Matrix.mul_one]
            rw [this, Matrix.mul_diagonal]
          rw [h1, h2, Complex.ofReal_add]; ring
        have hpt_u (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
            (Z' t * ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹ * Z' t *
              ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹).trace.re =
            ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * ((c i + c j) ^ 2 *
              ((1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) * ((1 - u) * (c j ^ 2 + δ) + u)))) := by
          have hMu_inv : ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹ =
              (W_eig : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ (((1 - u) * (c k ^ 2 + δ) + u : ℝ) : ℂ)⁻¹) *
                (W_eig : Matrix ι ι ℂ)ᴴ := by
            rw [hZ_spec]
            exact convex_one_inv_eq_spectral W_eig (fun k ↦ by positivity) hu
          let Dinv := Matrix.diagonal (fun k ↦ (((1 - u) * (c k ^ 2 + δ) + u : ℝ) : ℂ)⁻¹)
          let K := Matrix.of fun i j ↦ ((c i + c j : ℝ) : ℂ) * Vtilde i j
          have htr : (Z' t * ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹ * Z' t *
              ((1 - u) • Z t + u • (1 : Matrix ι ι ℂ))⁻¹).trace =
              (K * Dinv * K * Dinv).trace := by
            rw [hMu_inv]
            calc (Z' t * ((W_eig : Matrix ι ι ℂ) * Dinv * (W_eig : Matrix ι ι ℂ)ᴴ) * Z' t *
                    ((W_eig : Matrix ι ι ℂ) * Dinv * (W_eig : Matrix ι ι ℂ)ᴴ)).trace
                = ((Z' t * ((W_eig : Matrix ι ι ℂ) * Dinv * (W_eig : Matrix ι ι ℂ)ᴴ) * Z' t *
                    ((W_eig : Matrix ι ι ℂ) * Dinv)) * (W_eig : Matrix ι ι ℂ)ᴴ).trace := by
                  simp only [Matrix.mul_assoc]
              _ = ((W_eig : Matrix ι ι ℂ)ᴴ * (Z' t * ((W_eig : Matrix ι ι ℂ) * Dinv *
                    (W_eig : Matrix ι ι ℂ)ᴴ) * Z' t *
                    ((W_eig : Matrix ι ι ℂ) * Dinv))).trace :=
                  Matrix.trace_mul_comm _ (W_eig : Matrix ι ι ℂ)ᴴ
              _ = (((W_eig : Matrix ι ι ℂ)ᴴ * Z' t * (W_eig : Matrix ι ι ℂ)) * Dinv *
                    ((W_eig : Matrix ι ι ℂ)ᴴ * Z' t * (W_eig : Matrix ι ι ℂ)) * Dinv).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (K * Dinv * K * Dinv).trace := by rw [hZ't]
          rw [htr, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply]
          simp only [Dinv, Matrix.mul_diagonal, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [K, Matrix.of_apply]
          have hji : Vtilde j i = star (Vtilde i j) := by
            have := congrFun (congrFun hVt_herm.eq j) i
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hji, add_comm (c j) (c i)]
          have hre_val : (((c i + c j : ℝ) : ℂ) * Vtilde i j *
              (((1 - u) * (c j ^ 2 + δ) + u : ℝ) : ℂ)⁻¹ *
              (((c i + c j : ℝ) : ℂ) * star (Vtilde i j)) *
              (((1 - u) * (c i ^ 2 + δ) + u : ℝ) : ℂ)⁻¹) =
              ((‖Vtilde i j‖ ^ 2 * ((c i + c j) ^ 2 *
                ((1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) *
                  ((1 - u) * (c j ^ 2 + δ) + u)))) : ℝ) : ℂ) := by
            have h1 : Vtilde i j * star (Vtilde i j) = ((‖Vtilde i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast at h1 ⊢
            rw [← h1, one_div, mul_inv]
            ring
          rw [hre_val, Complex.ofReal_re]
        have hcongr := intervalIntegral.integral_congr (μ := volume) fun u hu ↦
          hpt_u u (by rwa [Set.uIcc_of_le zero_le_one] at hu)
        have hi_pair (i j : ι) : IntervalIntegrable (fun u : ℝ ↦
            ‖Vtilde i j‖ ^ 2 * ((c i + c j) ^ 2 *
              ((1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) *
                ((1 - u) * (c j ^ 2 + δ) + u))))) volume 0 1 := by
          refine (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.div
            (by fun_prop) fun u hu ↦ mul_ne_zero ?_ ?_))).intervalIntegrable_of_Icc zero_le_one
          · have h1 : 0 < c i ^ 2 + δ := by positivity
            rcases eq_or_lt_of_le hu.1 with rfl | h0
            · simpa using h1.ne'
            · exact (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) h1.le] :
                0 < (1 - u) * (c i ^ 2 + δ) + u).ne'
          · have h1 : 0 < c j ^ 2 + δ := by positivity
            rcases eq_or_lt_of_le hu.1 with rfl | h0
            · simpa using h1.ne'
            · exact (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) h1.le] :
                0 < (1 - u) * (c j ^ 2 + δ) + u).ne'
        have hi_row (i : ι) : IntervalIntegrable (fun u : ℝ ↦
            ∑ j : ι, ‖Vtilde i j‖ ^ 2 * ((c i + c j) ^ 2 *
              ((1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) *
                ((1 - u) * (c j ^ 2 + δ) + u))))) volume 0 1 := by
          convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hi_pair i j using 1
          ext u; simp [Finset.sum_apply]
        rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦ hi_row i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum fun j _ ↦ hi_pair i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hh''_eq : h'' t = d⁻¹ * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
          ((c i + c j) ^ 2 * (∫ u in (0 : ℝ)..1,
              (1 : ℝ) / (((1 - u) * (c i ^ 2 + δ) + u) * ((1 - u) * (c j ^ 2 + δ) + u))) +
            Real.log (c i ^ 2 + δ) + Real.log (c j ^ 2 + δ) + 2) := by
        simp only [h'', hterm1, hterm2]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hscalar_step : h'' t ≤ d⁻¹ * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
          (2 * Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) + 6) := by
        rw [hh''_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (inv_nonneg.mpr hd_pos.le)
        linarith [scalar_log_kernel_le (c i) (c j) hδ]
      let S : ℝ := d * (l2NormSq (C t) + δ)
      have hS_pos : 0 < S := mul_pos hd_pos (by linarith [l2NormSq_nonneg (C t)])
      let a (i : ι) : ℝ := (c i ^ 2 + δ) / S
      have ha_pos (i : ι) : 0 < a i := div_pos (by positivity) hS_pos
      have ha_sum : ∑ i : ι, a i = 1 := by
        have hC2 : ∑ i : ι, c i ^ 2 = d * l2NormSq (C t) := by
          have hspec : C t * C t = (W_eig : Matrix ι ι ℂ) *
              Matrix.diagonal (fun k ↦ ((c k ^ 2 : ℝ) : ℂ)) * (W_eig : Matrix ι ι ℂ)ᴴ := by
            have hs : C t = (W_eig : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (c k : ℂ)) *
                (W_eig : Matrix ι ι ℂ)ᴴ := (hC_herm t).spectral_theorem
            conv_lhs => rw [hs]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (W_eig : Matrix ι ι ℂ)ᴴ (W_eig : Matrix ι ι ℂ),
              unitary_conjTranspose_mul W_eig, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            simp only [Matrix.diagonal_apply, sq, Complex.ofReal_mul]
          have htr : (C t * C t).trace.re = ∑ k : ι, c k ^ 2 := by
            rw [hspec, trace_conj_unitary_eq W_eig, Matrix.trace_diagonal, Complex.re_sum]
            exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
          simp only [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, (hC_herm t).eq,
            htr, d]
          field_simp [hd_pos.ne']
        simp only [a, ← Finset.sum_div, Finset.sum_add_distrib, hC2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have : d * l2NormSq (C t) + d * δ = S := by simp only [S]; ring
        rw [this, div_self hS_pos.ne']
      let Nv : ℝ := d * l2NormSq V
      have hNv_pos : 0 < Nv := mul_pos hd_pos hv_pos
      let α : ℝ := (Real.sqrt Nv)⁻¹
      have hα_sq : α ^ 2 = Nv⁻¹ := by
        simp only [α, inv_pow, Real.sq_sqrt hNv_pos.le]
      let W₀ : Matrix ι ι ℂ := α • Vtilde
      have hW₀_herm : W₀.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hVt_herm.eq]
      have hVt_l2 : l2NormSq Vtilde = l2NormSq V := by
        rw [l2NormSq_mul_unitary _ W_eig.2,
          l2NormSq_unitary_mul (conjTranspose_mem_unitaryGroup W_eig.2)]
      have hVt_sum_sq : ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 = Nv := by
        have h := l2NormSq_eq_sum Vtilde
        rw [hVt_l2] at h
        simp only [Nv, d]
        rw [h, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      have hW₀_norm : (W₀ * W₀).trace.re = 1 := by
        have h1 : (W₀ * W₀).trace.re = α ^ 2 * (Vtilde * Vtilde).trace.re := by
          simp only [W₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            Complex.real_smul, Complex.re_ofReal_mul]
          ring
        have h2 : (Vtilde * Vtilde).trace.re = Nv := by
          have h := l2NormSq_eq_sum Vtilde
          rw [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, hVt_herm.eq] at h
          rw [← hVt_sum_sq, ← mul_left_cancel₀ (inv_ne_zero hd_pos.ne') h]
        rw [h1, h2, hα_sq, inv_mul_cancel₀ hNv_pos.ne']
      have hstep2 := sum_normSq_mul_log_avg_le_trace_sq_log_sq ha_pos ha_sum hW₀_herm hW₀_norm
      have hW₀_ent : (W₀ * W₀ * cfc Real.log (W₀ * W₀)).trace.re =
          (l2NormSq V)⁻¹ * matrixEntropy2 V - Real.log d := by
        have hV2_ent : normTrace (Vtilde * Vtilde * cfc Real.log (Vtilde * Vtilde)) -
            l2NormSq V * Real.log (l2NormSq V) = matrixEntropy2 V := by
          have hme : matrixEntropy2 Vtilde = matrixEntropy2 V := by
            rw [matrixEntropy2_mul_unitary _ W_eig.2,
              matrixEntropy2_unitary_mul (conjTranspose_mem_unitaryGroup W_eig.2)]
          rw [← hme, matrixEntropy2_eq_sub, hVt_herm.eq, hVt_l2]
        let Uv := hVt_herm.eigenvectorUnitary
        let μv := hVt_herm.eigenvalues
        have hVt2_spec : Vtilde * Vtilde = (Uv : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦ ((μv k ^ 2 : ℝ) : ℂ)) * (Uv : Matrix ι ι ℂ)ᴴ := by
          have hs : Vtilde = (Uv : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (μv k : ℂ)) *
              (Uv : Matrix ι ι ℂ)ᴴ := hVt_herm.spectral_theorem
          conv_lhs => rw [hs]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Uv : Matrix ι ι ℂ)ᴴ (Uv : Matrix ι ι ℂ),
            unitary_conjTranspose_mul Uv, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          simp only [Matrix.diagonal_apply, sq, Complex.ofReal_mul]
        have hW₀2_spec : W₀ * W₀ = (Uv : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦ ((Nv⁻¹ * μv k ^ 2 : ℝ) : ℂ)) * (Uv : Matrix ι ι ℂ)ᴴ := by
          simp only [W₀]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hα_sq, hVt2_spec,
            ← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul,
            Complex.ofReal_mul]
          by_cases hij : i = j <;> simp [hij]
        have htr_ev (c0 : ℝ) :
            ((Uv : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ ((c0 * μv k ^ 2 : ℝ) : ℂ)) *
              (Uv : Matrix ι ι ℂ)ᴴ *
              cfc Real.log ((Uv : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ ((c0 * μv k ^ 2 : ℝ) : ℂ)) *
                (Uv : Matrix ι ι ℂ)ᴴ)).trace.re =
            ∑ k : ι, (c0 * μv k ^ 2) * Real.log (c0 * μv k ^ 2) := by
          have hDh : (Matrix.diagonal fun k ↦ ((c0 * μv k ^ 2 : ℝ) : ℂ)).IsHermitian :=
            Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
          rw [cfc_conj_unitary hDh Uv Real.log, cfc_diagonal_ofReal _ Real.log]
          have hmul : (Uv : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ ((c0 * μv k ^ 2 : ℝ) : ℂ)) *
              (Uv : Matrix ι ι ℂ)ᴴ *
              ((Uv : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ (Real.log (c0 * μv k ^ 2) : ℂ)) *
                (Uv : Matrix ι ι ℂ)ᴴ) =
              (Uv : Matrix ι ι ℂ) *
                Matrix.diagonal (fun k ↦ ((c0 * μv k ^ 2 : ℝ) : ℂ) *
                  (Real.log (c0 * μv k ^ 2) : ℂ)) *
                (Uv : Matrix ι ι ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Uv : Matrix ι ι ℂ)ᴴ (Uv : Matrix ι ι ℂ),
              unitary_conjTranspose_mul Uv, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
          rw [hmul, trace_conj_unitary_eq Uv, Matrix.trace_diagonal, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
        have htr_W₀ : (W₀ * W₀ * cfc Real.log (W₀ * W₀)).trace.re =
            ∑ k : ι, (Nv⁻¹ * μv k ^ 2) * Real.log (Nv⁻¹ * μv k ^ 2) := by
          rw [hW₀2_spec]; exact htr_ev Nv⁻¹
        have htr_Vt : (Vtilde * Vtilde * cfc Real.log (Vtilde * Vtilde)).trace.re =
            ∑ k : ι, μv k ^ 2 * Real.log (μv k ^ 2) := by
          have h := htr_ev 1
          simp only [one_mul] at h
          rw [hVt2_spec]; exact h
        have hsum_μ2 : ∑ k : ι, μv k ^ 2 = Nv := by
          have htr : (Vtilde * Vtilde).trace.re = ∑ k : ι, μv k ^ 2 := by
            rw [hVt2_spec, trace_conj_unitary_eq Uv, Matrix.trace_diagonal, Complex.re_sum]
            exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
          have h2 : (Vtilde * Vtilde).trace.re = Nv := by
            have hl := l2NormSq_eq_sum Vtilde
            rw [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re, hVt_herm.eq] at hl
            rw [← hVt_sum_sq, ← mul_left_cancel₀ (inv_ne_zero hd_pos.ne') hl]
          linarith
        have hlog_expand : ∑ k : ι, (Nv⁻¹ * μv k ^ 2) * Real.log (Nv⁻¹ * μv k ^ 2) =
            Nv⁻¹ * (∑ k : ι, μv k ^ 2 * Real.log (μv k ^ 2)) - Real.log Nv := by
          have hterm (k : ι) : (Nv⁻¹ * μv k ^ 2) * Real.log (Nv⁻¹ * μv k ^ 2) =
              Nv⁻¹ * (μv k ^ 2 * Real.log (μv k ^ 2)) - (Nv⁻¹ * μv k ^ 2) * Real.log Nv := by
            by_cases hk : μv k ^ 2 = 0
            · simp only [hk, mul_zero, zero_mul, sub_zero]
            · rw [Real.log_mul (inv_ne_zero hNv_pos.ne') hk, Real.log_inv]; ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_μ2,
            inv_mul_cancel₀ hNv_pos.ne', one_mul]
        rw [htr_W₀, hlog_expand, ← htr_Vt, ← hV2_ent]
        have hlog_Nv : Real.log Nv = Real.log d + Real.log (l2NormSq V) :=
          Real.log_mul hd_pos.ne' hv_pos.ne'
        simp only [normTrace_eq_card_inv_mul_trace_re, Nv, d, hlog_Nv]
        field_simp [hd_pos.ne', hv_pos.ne']
        ring
      have hLHS_unscale : ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
          Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) =
          Nv * (∑ i : ι, ∑ j : ι, ‖W₀ i j‖ ^ 2 * Real.log ((a i + a j) / 2)) +
          Nv * Real.log S := by
        have hnorm_W (i j : ι) : ‖W₀ i j‖ ^ 2 = Nv⁻¹ * ‖Vtilde i j‖ ^ 2 := by
          simp only [W₀, Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, mul_pow]
          rw [Real.norm_eq_abs, sq_abs, hα_sq]
        have hlog_a (i j : ι) : Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) =
            Real.log ((a i + a j) / 2) + Real.log S := by
          have heq : (c i ^ 2 + c j ^ 2) / 2 + δ = ((a i + a j) / 2) * S := by
            simp only [a]; field_simp [hS_pos.ne']; ring
          rw [heq, Real.log_mul (div_pos (add_pos (ha_pos i) (ha_pos j)) (by norm_num)).ne'
            hS_pos.ne']
        simp_rw [hnorm_W, hlog_a, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hVt_sum_sq,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hNv_pos.ne']
      have hlog_S : Real.log S = Real.log d + Real.log (l2NormSq (C t) + δ) :=
        Real.log_mul hd_pos.ne' (by linarith [l2NormSq_nonneg (C t)])
      have hstep2' : d⁻¹ * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
          (2 * Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) + 6) ≤
          2 * (l2NormSq V * Real.log (l2NormSq (C t) + δ) +
            matrixEntropy2 V + 3 * l2NormSq V) := by
        have hrew : d⁻¹ * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
            (2 * Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) + 6) =
            2 * d⁻¹ * (∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 *
              Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ)) + 6 * d⁻¹ * Nv := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hVt_sum_sq]
          have : ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * (2 * Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ)) =
              2 * ∑ i : ι, ∑ j : ι, ‖Vtilde i j‖ ^ 2 * Real.log ((c i ^ 2 + c j ^ 2) / 2 + δ) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; ring
        rw [hrew, hLHS_unscale, hlog_S]
        have hmul := mul_le_mul_of_nonneg_left (hstep2.trans_eq hW₀_ent)
          (by positivity : 0 ≤ 2 * d⁻¹ * Nv)
        have hcancel : 2 * d⁻¹ * Nv = 2 * l2NormSq V := by
          simp only [Nv]; field_simp [hd_pos.ne']
        have hcancel2 : 6 * d⁻¹ * Nv = 6 * l2NormSq V := by
          simp only [Nv]; field_simp [hd_pos.ne']
        have hcancel3 : 2 * l2NormSq V * ((l2NormSq V)⁻¹ * matrixEntropy2 V - Real.log d) =
            2 * matrixEntropy2 V - 2 * l2NormSq V * Real.log d := by
          field_simp [hv_pos.ne']
        have hcancel4 : 2 * d⁻¹ * (Nv * (Real.log d + Real.log (l2NormSq (C t) + δ))) =
            2 * l2NormSq V * (Real.log d + Real.log (l2NormSq (C t) + δ)) := by
          simp only [Nv]; field_simp [hd_pos.ne']
        rw [hcancel, hcancel3] at hmul
        rw [mul_add, ← mul_assoc, hcancel, hcancel2, hcancel4]
        linarith
      exact hscalar_step.trans hstep2'
    let u0 : ℝ := l2NormSq U
    let v0 : ℝ := l2NormSq V
    let g (t : ℝ) : ℝ := (h t + h (-t)) / 2
    let g' (t : ℝ) : ℝ := (h' t - h' (-t)) / 2
    let g'' (t : ℝ) : ℝ := (h'' t + h'' (-t)) / 2
    let R (t : ℝ) : ℝ := h 0 - (u0 + δ) * Real.log (u0 + δ) + t ^ 2 * matrixEntropy2 V +
      (u0 + δ + v0 * t ^ 2) * Real.log (u0 + δ + v0 * t ^ 2) + 2 * v0 * t ^ 2
    let R' (t : ℝ) : ℝ := 2 * t * matrixEntropy2 V +
      2 * v0 * t * (Real.log (u0 + δ + v0 * t ^ 2) + 1) + 4 * v0 * t
    let R'' (t : ℝ) : ℝ := 2 * matrixEntropy2 V +
      2 * v0 * (Real.log (u0 + δ + v0 * t ^ 2) + 1) +
      4 * v0 ^ 2 * t ^ 2 / (u0 + δ + v0 * t ^ 2) + 4 * v0
    have hpos_uv (t : ℝ) : 0 < u0 + δ + v0 * t ^ 2 := by
      have : 0 ≤ u0 := l2NormSq_nonneg U
      have : 0 ≤ v0 * t ^ 2 := mul_nonneg hv_pos.le (sq_nonneg t)
      linarith
    have hg_d1 (t : ℝ) : HasDerivAt g (g' t) t := by
      have hneg : HasDerivAt (fun s ↦ h (-s)) (-h' (-t)) t := by
        simpa only [Function.comp_def, mul_neg_one] using (hh_d1 (-t)).comp t (hasDerivAt_neg t)
      convert ((hh_d1 t).fun_add hneg).div_const 2 using 1
    have hg_d2 (t : ℝ) : HasDerivAt g' (g'' t) t := by
      have hneg : HasDerivAt (fun s ↦ h' (-s)) (-h'' (-t)) t := by
        simpa only [Function.comp_def, mul_neg_one] using (hh_d2 (-t)).comp t (hasDerivAt_neg t)
      convert ((hh_d2 t).fun_sub hneg).div_const 2 using 1
      simp only [g'']; ring
    have hR_d1 (t : ℝ) : HasDerivAt R (R' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * matrixEntropy2 V)
          (2 * t * matrixEntropy2 V) t := by
        simpa using (hasDerivAt_pow 2 t).mul_const (matrixEntropy2 V)
      have hlin : HasDerivAt (fun s : ℝ ↦ u0 + δ + v0 * s ^ 2) (2 * v0 * t) t := by
        have hsq := (hasDerivAt_pow 2 t).const_mul v0
        convert hsq.const_add (u0 + δ) using 1; ring
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (u0 + δ + v0 * s ^ 2))
          ((2 * v0 * t) / (u0 + δ + v0 * t ^ 2)) t := hlin.log (hpos_uv t).ne'
      have h2 : HasDerivAt (fun s : ℝ ↦ (u0 + δ + v0 * s ^ 2) * Real.log (u0 + δ + v0 * s ^ 2))
          (2 * v0 * t * (Real.log (u0 + δ + v0 * t ^ 2) + 1)) t := by
        convert hlin.fun_mul hlog using 1
        field_simp [(hpos_uv t).ne']
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * v0 * s ^ 2) (4 * v0 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (2 * v0) using 1; ring
      convert (((hasDerivAt_const t (h 0 - (u0 + δ) * Real.log (u0 + δ))).fun_add h1).fun_add
        h2).fun_add h3 using 1
      simp only [R']; ring
    have hR_d2 (t : ℝ) : HasDerivAt R' (R'' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * matrixEntropy2 V) (2 * matrixEntropy2 V) t := by
        convert ((hasDerivAt_id' t).const_mul 2).mul_const (matrixEntropy2 V) using 1; ring
      have hlin : HasDerivAt (fun s : ℝ ↦ u0 + δ + v0 * s ^ 2) (2 * v0 * t) t := by
        have hsq := (hasDerivAt_pow 2 t).const_mul v0
        convert hsq.const_add (u0 + δ) using 1; ring
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (u0 + δ + v0 * s ^ 2) + 1)
          ((2 * v0 * t) / (u0 + δ + v0 * t ^ 2)) t := (hlin.log (hpos_uv t).ne').add_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * v0 * s * (Real.log (u0 + δ + v0 * s ^ 2) + 1))
          (2 * v0 * (Real.log (u0 + δ + v0 * t ^ 2) + 1) +
            4 * v0 ^ 2 * t ^ 2 / (u0 + δ + v0 * t ^ 2)) t := by
        have hpre : HasDerivAt (fun s : ℝ ↦ 2 * v0 * s) (2 * v0) t := by
          simpa using (hasDerivAt_id' t).const_mul (2 * v0)
        convert hpre.fun_mul hlog using 1
        field_simp [(hpos_uv t).ne']; ring
      have h3 : HasDerivAt (fun s : ℝ ↦ 4 * v0 * s) (4 * v0) t := by
        simpa using (hasDerivAt_id' t).const_mul (4 * v0)
      convert (h1.fun_add h2).fun_add h3 using 1
      simp only [R'']; ring
    have hdiff_d2_nn (t : ℝ) : 0 ≤ deriv (fun s ↦ R' s - g' s) t := by
      rw [((hR_d2 t).fun_sub (hg_d2 t)).deriv]
      have h1 := hh''_le t
      have h2 := hh''_le (-t)
      have havg_C : (l2NormSq (C t) + l2NormSq (C (-t))) / 2 = u0 + v0 * t ^ 2 := by
        have hCneg : C (-t) = U - t • V := by simp [C, sub_eq_add_neg]
        have hCpos : C t = U + t • V := rfl
        rw [hCpos, hCneg, l2NormSq_parallelogram]
        have hsmul : l2NormSq (t • V) = v0 * t ^ 2 := by
          simp only [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re,
            Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            Complex.real_smul, Complex.re_ofReal_mul, star_trivial, v0]
          ring
        rw [hsmul]
      have hlog_conc : (Real.log (l2NormSq (C t) + δ) + Real.log (l2NormSq (C (-t)) + δ)) / 2 ≤
          Real.log (u0 + δ + v0 * t ^ 2) := by
        have ha1 : 0 < l2NormSq (C t) + δ := by linarith [l2NormSq_nonneg (C t)]
        have ha2 : 0 < l2NormSq (C (-t)) + δ := by linarith [l2NormSq_nonneg (C (-t))]
        have hM : 0 < u0 + δ + v0 * t ^ 2 := hpos_uv t
        have hl1 := Real.log_le_sub_one_of_pos (div_pos ha1 hM)
        have hl2 := Real.log_le_sub_one_of_pos (div_pos ha2 hM)
        rw [Real.log_div ha1.ne' hM.ne'] at hl1
        rw [Real.log_div ha2.ne' hM.ne'] at hl2
        have hsum : (l2NormSq (C t) + δ) / (u0 + δ + v0 * t ^ 2) +
            (l2NormSq (C (-t)) + δ) / (u0 + δ + v0 * t ^ 2) = 2 := by
          rw [← add_div]
          have : (l2NormSq (C t) + δ) + (l2NormSq (C (-t)) + δ) = 2 * (u0 + δ + v0 * t ^ 2) := by
            linarith
          rw [this, mul_div_cancel_right₀ _ hM.ne']
        linarith
      have hg''_le : g'' t ≤ 2 * v0 * Real.log (u0 + δ + v0 * t ^ 2) +
          2 * matrixEntropy2 V + 6 * v0 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_conc (by positivity : 0 ≤ 2 * v0)
        simp only [g'']
        linarith
      have hterm_nn : 0 ≤ 4 * v0 ^ 2 * t ^ 2 / (u0 + δ + v0 * t ^ 2) :=
        div_nonneg (by positivity) (hpos_uv t).le
      simp only [R'']
      linarith
    have hmono1 : Monotone (fun s ↦ R' s - g' s) :=
      monotone_of_deriv_nonneg (fun s ↦ ((hR_d2 s).fun_sub (hg_d2 s)).differentiableAt) hdiff_d2_nn
    have hdiff_d1_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ deriv (fun s ↦ R s - g s) t := by
      rw [((hR_d1 t).fun_sub (hg_d1 t)).deriv]
      have h0 : R' 0 - g' 0 = 0 := by simp [R', g']
      linarith [hmono1 ht]
    have hmono0 : MonotoneOn (fun s ↦ R s - g s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ ((hR_d1 s).fun_sub (hg_d1 s)).continuousAt.continuousWithinAt)
        (fun s _ ↦ ((hR_d1 s).fun_sub (hg_d1 s)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ hdiff_d1_nn s (by rw [interior_Ici] at hs; exact hs.le))
    have h01 := hmono0 (le_rfl : (0 : ℝ) ∈ Ici 0) (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one
    have hR0 : R 0 - g 0 = 0 := by simp [R, g]
    have h1 : g 1 ≤ R 1 := by linarith
    simpa only [g, R, h, Z, C, one_smul, neg_smul, ← sub_eq_add_neg, zero_smul, add_zero,
      one_pow, one_mul, mul_one, u0, v0] using h1
  have hlim_mat (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
      Filter.Tendsto
        (fun δ : ℝ ↦ normTrace ((M * M + δ • 1) * cfc Real.log (M * M + δ • 1)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (normTrace (M * M * cfc Real.log (M * M)))) := by
    let Um := hM.eigenvectorUnitary
    let μm := hM.eigenvalues
    have heval (δ : ℝ) :
        normTrace ((M * M + δ • 1) * cfc Real.log (M * M + δ • 1)) =
          d⁻¹ * ∑ k : ι, (μm k ^ 2 + δ) * Real.log (μm k ^ 2 + δ) := by
      have hspec : M * M + δ • (1 : Matrix ι ι ℂ) = (Um : Matrix ι ι ℂ) *
          Matrix.diagonal (fun k ↦ ((μm k ^ 2 + δ : ℝ) : ℂ)) * (Um : Matrix ι ι ℂ)ᴴ := by
        have hs : M = (Um : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (μm k : ℂ)) *
            (Um : Matrix ι ι ℂ)ᴴ := hM.spectral_theorem
        have h1 : (1 : Matrix ι ι ℂ) = (Um : Matrix ι ι ℂ) * 1 * (Um : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.mul_one, unitary_mul_conjTranspose Um]
        conv_lhs => rw [hs, h1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Um : Matrix ι ι ℂ)ᴴ (Um : Matrix ι ι ℂ),
          unitary_conjTranspose_mul Um, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
          ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_add, ← Matrix.add_mul]
        congr 2; ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          Complex.real_smul, Complex.ofReal_add, sq]
        by_cases hij : i = j <;> simp [hij]
      have hDh : (Matrix.diagonal fun k ↦ ((μm k ^ 2 + δ : ℝ) : ℂ)).IsHermitian :=
        Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
      rw [normTrace_eq_card_inv_mul_trace_re, hspec, cfc_conj_unitary hDh Um Real.log,
        cfc_diagonal_ofReal _ Real.log]
      have hmul : (Um : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ ((μm k ^ 2 + δ : ℝ) : ℂ)) *
          (Um : Matrix ι ι ℂ)ᴴ *
          ((Um : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (Real.log (μm k ^ 2 + δ) : ℂ)) *
            (Um : Matrix ι ι ℂ)ᴴ) =
          (Um : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦ ((μm k ^ 2 + δ : ℝ) : ℂ) * (Real.log (μm k ^ 2 + δ) : ℂ)) *
            (Um : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Um : Matrix ι ι ℂ)ᴴ (Um : Matrix ι ι ℂ),
          unitary_conjTranspose_mul Um, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      rw [hmul, trace_conj_unitary_eq Um, Matrix.trace_diagonal, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have heval0 : normTrace (M * M * cfc Real.log (M * M)) =
        d⁻¹ * ∑ k : ι, (μm k ^ 2) * Real.log (μm k ^ 2) := by
      have h := heval 0
      simpa only [zero_smul, add_zero] using h
    simp_rw [heval]
    rw [heval0]
    refine Filter.Tendsto.const_mul d⁻¹ (tendsto_finsetSum _ fun k _ ↦ ?_)
    have hcont : Continuous (fun δ : ℝ ↦ (μm k ^ 2 + δ) * Real.log (μm k ^ 2 + δ)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hLHS_lim : Filter.Tendsto (fun δ : ℝ ↦
      (normTrace (((U + V) * (U + V) + δ • 1) * cfc Real.log ((U + V) * (U + V) + δ • 1)) +
        normTrace (((U - V) * (U - V) + δ • 1) * cfc Real.log ((U - V) * (U - V) + δ • 1))) / 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((normTrace ((U + V) * (U + V) * cfc Real.log ((U + V) * (U + V))) +
        normTrace ((U - V) * (U - V) * cfc Real.log ((U - V) * (U - V)))) / 2)) :=
    ((hlim_mat (U + V) (hU.add hV)).add (hlim_mat (U - V) (hU.sub hV))).div_const 2
  have hRHS_lim : Filter.Tendsto (fun δ : ℝ ↦
      normTrace ((U * U + δ • 1) * cfc Real.log (U * U + δ • 1)) -
        (l2NormSq U + δ) * Real.log (l2NormSq U + δ) +
        matrixEntropy2 V +
        (l2NormSq U + δ + l2NormSq V) * Real.log (l2NormSq U + δ + l2NormSq V) +
        2 * l2NormSq V)
      (nhdsWithin 0 (Ioi 0))
      (nhds (normTrace (U * U * cfc Real.log (U * U)) -
        l2NormSq U * Real.log (l2NormSq U) +
        matrixEntropy2 V +
        (l2NormSq U + l2NormSq V) * Real.log (l2NormSq U + l2NormSq V) +
        2 * l2NormSq V)) := by
    have hmul_log_t (c0 : ℝ) : Filter.Tendsto (fun δ : ℝ ↦ (c0 + δ) * Real.log (c0 + δ))
        (nhdsWithin 0 (Ioi 0)) (nhds (c0 * Real.log c0)) := by
      have hc : Continuous (fun δ : ℝ ↦ (c0 + δ) * Real.log (c0 + δ)) :=
        Real.continuous_mul_log.comp (continuous_const.add continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul_log_t2 : Filter.Tendsto
        (fun δ : ℝ ↦ (l2NormSq U + δ + l2NormSq V) * Real.log (l2NormSq U + δ + l2NormSq V))
        (nhdsWithin 0 (Ioi 0))
        (nhds ((l2NormSq U + l2NormSq V) * Real.log (l2NormSq U + l2NormSq V))) := by
      have heq : (fun δ : ℝ ↦ (l2NormSq U + δ + l2NormSq V) *
          Real.log (l2NormSq U + δ + l2NormSq V)) =
          fun δ ↦ ((l2NormSq U + l2NormSq V) + δ) *
            Real.log ((l2NormSq U + l2NormSq V) + δ) := by ext δ; ring_nf
      rw [heq]; exact hmul_log_t _
    exact ((((hlim_mat U hU).sub (hmul_log_t (l2NormSq U))).add tendsto_const_nhds).add
      hmul_log_t2).add tendsto_const_nhds
  have hlim_ineq := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hdelta δ hδ)
  rw [matrixEntropy2_fromBlocks_diag, l2NormSq_parallelogram, (hU.add hV).eq, (hU.sub hV).eq]
  rw [matrixEntropy2_eq_sub, hU.eq]
  linarith

/-- **Two-point matrix entropy inequality** for arbitrary complex matrices `U, V ∈ M_ι(ℂ)`:
`Ent₂(diag(U + V, U - V)) ≤ Ent₂(U) + Ent₂(V) + 2 ‖V‖₂²`.
Proved unconditionally via Hermitian dilation `[[0, M], [Mᴴ, 0]]` from the Hermitian case. -/
theorem matrixEntropy2_fromBlocks_add_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix ι ι ℂ) :
    matrixEntropy2 (Matrix.fromBlocks (U + V) 0 0 (U - V)) ≤
      matrixEntropy2 U + matrixEntropy2 V + 2 * l2NormSq V := by
  have h := matrixEntropy2_fromBlocks_add_sub_le_hermitian
    (dilateMatrix_isHermitian U) (dilateMatrix_isHermitian V)
  rw [matrixEntropy2_dilateMatrix U, matrixEntropy2_dilateMatrix V, l2NormSq_dilateMatrix V] at h
  have hLHS : matrixEntropy2
      (Matrix.fromBlocks (dilateMatrix U + dilateMatrix V) 0 0 (dilateMatrix U - dilateMatrix V)) =
      matrixEntropy2 (Matrix.fromBlocks (U + V) 0 0 (U - V)) := by
    have hadd : dilateMatrix U + dilateMatrix V = dilateMatrix (U + V) := by
      simp [dilateMatrix_eq_fromBlocks, Matrix.fromBlocks_add, Matrix.conjTranspose_add]
    have hsub : dilateMatrix U - dilateMatrix V = dilateMatrix (U - V) := by
      ext (i | i) (j | j) <;> simp [dilateMatrix_eq_fromBlocks]
    rw [hadd, hsub, matrixEntropy2_fromBlocks_diag, matrixEntropy2_fromBlocks_diag,
      l2NormSq_dilateMatrix, l2NormSq_dilateMatrix]
    congr 1
    have htr (M : Matrix ι ι ℂ) :
        normTrace ((dilateMatrix M)ᴴ * dilateMatrix M *
          cfc Real.log ((dilateMatrix M)ᴴ * dilateMatrix M)) =
        normTrace (Mᴴ * M * cfc Real.log (Mᴴ * M)) := by
      have hm := matrixEntropy2_dilateMatrix M
      rw [matrixEntropy2_eq_sub, matrixEntropy2_eq_sub, l2NormSq_dilateMatrix] at hm
      linarith
    rw [htr (U + V), htr (U - V)]
  rwa [hLHS] at h

end Papers.arxiv_2011_12173
