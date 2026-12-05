module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepskiĭ-type
   stopping rule for the covariance estimation of multi-dimensional Lévy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing

import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.EmpiricalProcess.Chaining
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Bernstein

/-!
# Empirical Characteristic Concentration and Uniform Bounds

Centering audit for the empirical characteristic process, complex Bernstein inequality, complex
Talagrand supremum concentration inequality, bracketing entropy definitions, and the uniform
weighted empirical characteristic bound on the diagonal for `arXiv:2011.12697`.

## Source correspondence & errata

* `EstimationAdaptiveLep.tex`: Eq. `\label{normcf}` (omits factor `n` on `φ(u)`; witnessed by
  `exists_literalNormCharFun_uncentered`), Theorem `\label{ecf}`, bracketing definitions
  (`\label{bracket}`, `\label{sec:proofs3}`), Appendix A Lemmas `\label{bernstein}` and
  `\label{talagrand}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Centering of the Normalized Empirical Characteristic Process -/

/-- Literal normalization `n^{-1/2} (∑_j exp(i⟨u, Y_j⟩) - φ u)` from the source display for
the normalized empirical characteristic process (without the factor `n` on `φ u`). -/
def literalNormCharFun {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.sqrt n : ℂ)⁻¹ * ((∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)) - φ u)

/-- Definitional expansion of `literalNormCharFun`. -/
lemma literalNormCharFun_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    literalNormCharFun Y φ u =
      (Real.sqrt n : ℂ)⁻¹ *
        ((∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)) - φ u) := by rfl

/-- Centered-sum form `√n⁻¹ ∑_j (exp(i⟨u, Y_j⟩) - φ u)` of `normalizedEmpiricalCharFun`. -/
theorem normalizedEmpiricalCharFun_eq_sum_centered {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    normalizedEmpiricalCharFun Y φ u =
      (Real.sqrt n : ℂ)⁻¹ *
        ∑ j : Fin n, (Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I) - φ u) := by
  rw [normalizedEmpiricalCharFun_def, empiricalCharFun2D_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
    have hn_sq : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← hn_sq, mul_inv, mul_sub, mul_sub, ← mul_assoc _ _ (∑ j : Fin n, _),
      ← mul_assoc (Real.sqrt n : ℂ), mul_inv_cancel₀ hsqrt_ne, one_mul,
      ← mul_assoc ((Real.sqrt n : ℂ)⁻¹), ← mul_assoc ((Real.sqrt n : ℂ)⁻¹),
      inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- At `u = 0` and `n = 2` on any probability space, `literalNormCharFun` has nonzero expectation
`(2 - 1) / √2`, whereas `normalizedEmpiricalCharFun` has expectation `0`. -/
theorem exists_literalNormCharFun_uncentered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ0 : φ 0 = 1) :
    ∫ ω, literalNormCharFun (fun j ↦ Y j ω) φ 0 ∂μ =
        ((2 : ℂ) - 1) / (Real.sqrt 2 : ℂ) ∧
      ∫ ω, literalNormCharFun (fun j ↦ Y j ω) φ 0 ∂μ ≠ 0 ∧
      ∫ ω, normalizedEmpiricalCharFun (fun j ↦ Y j ω) φ 0 ∂μ = 0 := by
  have hlit : ∀ ω, literalNormCharFun (fun j ↦ Y j ω) φ 0 = ((2 : ℂ) - 1) / (Real.sqrt 2 : ℂ) :=
    fun ω ↦ by rw [literalNormCharFun_def]; simp [hφ0, div_eq_inv_mul, mul_comm]
  have hnorm : ∀ ω, normalizedEmpiricalCharFun (fun j ↦ Y j ω) φ 0 = 0 := fun ω ↦ by
    rw [normalizedEmpiricalCharFun_def, empiricalCharFun2D_zero_freq (by decide), hφ0, sub_self,
      mul_zero]
  have hint_lit :
      ∫ ω, literalNormCharFun (fun j ↦ Y j ω) φ 0 ∂μ = ((2 : ℂ) - 1) / (Real.sqrt 2 : ℂ) := by
    simp [hlit]
  have hne : ((2 : ℂ) - 1) / (Real.sqrt 2 : ℂ) ≠ 0 := div_ne_zero (by norm_num)
    (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  exact ⟨hint_lit, hint_lit.symm ▸ hne, by simp [hnorm]⟩

/-- The repaired normalized empirical characteristic process `normalizedEmpiricalCharFun` is
mean-zero at every frequency `u` for any identically distributed sample with law `μ₀`. -/
theorem integral_normalizedEmpiricalCharFun_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ j, HasLaw (Y j) μ₀ μ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, normalizedEmpiricalCharFun (fun j ↦ Y j ω) (charFun μ₀) u ∂μ = 0 := by
  simp_rw [normalizedEmpiricalCharFun_eq_sum_centered]; rw [integral_const_mul]
  have hint1 : ∀ j : Fin n, Integrable (fun ω ↦ Complex.exp ((⟪u, Y j ω⟫ : ℂ) * Complex.I)) μ :=
    fun j ↦ Integrable.of_bound (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const)).measurable.comp_aemeasurable
      (hY j).aemeasurable).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hint2 : ∀ j : Fin n,
      Integrable (fun ω ↦ Complex.exp ((⟪u, Y j ω⟫ : ℂ) * Complex.I) - charFun μ₀ u) μ :=
    fun j ↦ (hint1 j).sub (integrable_const _)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint2 j]
  have hterm : ∀ j : Fin n,
      ∫ ω, (Complex.exp ((⟪u, Y j ω⟫ : ℂ) * Complex.I) - charFun μ₀ u) ∂μ = 0 := fun j ↦ by
    rw [integral_sub (hint1 j) (integrable_const _), integral_const, probReal_univ, one_smul]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) := by fun_prop
    rw [show (fun ω ↦ Complex.exp ((⟪u, Y j ω⟫ : ℂ) * Complex.I)) =
        (fun x ↦ Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) ∘ Y j from by
          ext ω; simp [real_inner_comm],
      (hY j).integral_comp hcont.aestronglyMeasurable, ← charFun_apply, sub_self]
  simp [hterm]

/-! ### 2. Complex Bernstein Inequality -/

private lemma integral_sum_sq_eq_sum_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Y μ) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hL2 : ∀ i, MemLp (Y i) 2 μ) :
    ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, Y i ω ^ 2 ∂μ := by
  have hprod : ∀ i j : Fin n, Integrable (fun ω ↦ Y i ω * Y j ω) μ :=
    fun i j ↦ (hL2 i).integrable_mul (hL2 j)
  rw [show (fun ω ↦ (∑ i : Fin n, Y i ω) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω from by ext ω; rw [sq, Finset.sum_mul_sum],
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hprod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hprod i j,
    Finset.sum_eq_single i ?_ (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  · simp_rw [sq]
  · intro j _ hji
    rw [(h_indep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hL2 i).aestronglyMeasurable (hL2 j).aestronglyMeasurable, hmean i, hmean j, zero_mul]

/-- Variance decomposition for sums of independent centered square-integrable complex random
variables: `E‖∑ X_i‖² = ∑ E[(Re X_i)²] + ∑ E[(Im X_i)²]`. -/
theorem integral_norm_sum_sq_eq_sum_re_im {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℂ}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hL2 : ∀ i, MemLp (X i) 2 μ) :
    ∫ ω, ‖∑ i : Fin n, X i ω‖ ^ 2 ∂μ =
      (∑ i : Fin n, ∫ ω, (X i ω).re ^ 2 ∂μ) + (∑ i : Fin n, ∫ ω, (X i ω).im ^ 2 ∂μ) := by
  have h_proj : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) →
      Integrable (fun ω ↦ (∑ i : Fin n, L (X i ω)) ^ 2) μ ∧
      ∫ ω, (∑ i : Fin n, L (X i ω)) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, L (X i ω) ^ 2 ∂μ := by
    intro L hL
    have hL2i : ∀ i, MemLp (fun ω ↦ L (X i ω)) 2 μ := fun i ↦
      (hL2 i).of_le (L.continuous.measurable.comp (hX i)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hL (X i ω))
    have hmem := memLp_finsetSum' Finset.univ fun i _ ↦ hL2i i
    refine ⟨by convert hmem.integrable_mul hmem using 2 with ω; simp [sq], ?_⟩
    simpa [Function.comp_apply] using integral_sum_sq_eq_sum_integral_sq
      (h_indep.comp (fun _ ↦ L) fun _ ↦ L.continuous.measurable)
      (fun i ↦ by simpa [hmean i] using L.integral_comp_comm ((hL2 i).integrable one_le_two))
      hL2i
  obtain ⟨h_re_int, h_re_sq⟩ := h_proj Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨h_im_int, h_im_sq⟩ := h_proj Complex.imCLM Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h_re_int h_re_sq h_im_int h_im_sq
  rw [show (fun ω ↦ ‖∑ i : Fin n, X i ω‖ ^ 2) =
      fun ω ↦ (∑ i : Fin n, (X i ω).re) ^ 2 + (∑ i : Fin n, (X i ω).im) ^ 2 from by
        ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum,
          Complex.im_sum, sq, sq],
    integral_add h_re_int h_im_int, h_re_sq, h_im_sq]

/-- Complex Bernstein inequality (Appendix A): for independent centered complex random variables
`X_i` bounded a.s. by `R ≥ 0` and `k > 0`,
`P(k ≤ ‖∑ i, X_i‖) ≤ 2 * exp (-k² / (4 * (E‖∑ i, X_i‖² + k * R)))`. -/
theorem lemma_bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℂ} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R) {k : ℝ} (hk : 0 < k) :
    μ.real {ω | k ≤ ‖∑ i : Fin n, X i ω‖} ≤
      2 * Real.exp (-(k ^ 2 / (4 * ((∫ ω, ‖∑ i : Fin n, X i ω‖ ^ 2 ∂μ) + k * R)))) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hzero : ∀ᵐ ω ∂μ, ∑ i : Fin n, X i ω = 0 := by
      filter_upwards [ae_all_iff.mpr fun i ↦ by
        filter_upwards [hb i] with ω hω; exact norm_le_zero_iff.mp hω] with ω hω; simp [hω]
    have hnull : μ {ω | k ≤ ‖∑ i : Fin n, X i ω‖} = 0 :=
      measure_mono_null (fun ω hω ↦ show ∑ i : Fin n, X i ω ≠ 0 from fun h0 ↦ by
        simp only [Set.mem_ofPred_eq] at hω; rw [h0, norm_zero] at hω; linarith) (ae_iff.mp hzero)
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  let V_re : ℝ := ∑ i : Fin n, ∫ ω, (X i ω).re ^ 2 ∂μ
  let V_im : ℝ := ∑ i : Fin n, ∫ ω, (X i ω).im ^ 2 ∂μ
  let V : ℝ := ∫ ω, ‖∑ i : Fin n, X i ω‖ ^ 2 ∂μ
  have hL2 : ∀ i, MemLp (X i) 2 μ := fun i ↦ MemLp.of_bound (hX i).aestronglyMeasurable R (hb i)
  have hV_eq : V = V_re + V_im := integral_norm_sum_sq_eq_sum_re_im hX h_indep hmean hL2
  have hV_nonneg : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let A : ℝ := 2 * V_re + (2 / 3 : ℝ) * k * R
  let B : ℝ := 2 * V_im + (2 / 3 : ℝ) * k * R
  have hA_pos : 0 < A := by
    have : 0 ≤ V_re := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _; positivity
  have hB_pos : 0 < B := by
    have : 0 ≤ V_im := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _; positivity
  let θ : ℝ := A / (A + B)
  have hθ_pos : 0 < θ := div_pos hA_pos (add_pos hA_pos hB_pos)
  have hθ_le : θ ≤ 1 := (div_le_one (add_pos hA_pos hB_pos)).mpr (by linarith)
  have h1mθ : 1 - θ = B / (A + B) := by
    dsimp only [θ]; field_simp [(add_pos hA_pos hB_pos).ne']; ring
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; exact div_pos hB_pos (add_pos hA_pos hB_pos)
  have hsub : {ω | k ≤ ‖∑ i : Fin n, X i ω‖} ⊆
      {ω | Real.sqrt θ * k ≤ |∑ i : Fin n, (X i ω).re|} ∪
        {ω | Real.sqrt (1 - θ) * k ≤ |∑ i : Fin n, (X i ω).im|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1' : (∑ i : Fin n, (X i ω).re) ^ 2 < (Real.sqrt θ * k) ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (∑ i : Fin n, (X i ω).re)]) hnot.1
    have h2' : (∑ i : Fin n, (X i ω).im) ^ 2 < (Real.sqrt (1 - θ) * k) ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (∑ i : Fin n, (X i ω).im)]) hnot.2
    have hsum_eps : (Real.sqrt θ * k) ^ 2 + (Real.sqrt (1 - θ) * k) ^ 2 = k ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hθ_pos.le, Real.sq_sqrt h1mθ_pos.le]; ring
    have hnorm_sq : ‖∑ i : Fin n, X i ω‖ ^ 2 =
        (∑ i : Fin n, (X i ω).re) ^ 2 + (∑ i : Fin n, (X i ω).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
    linarith [pow_le_pow_left₀ hk.le hω 2]
  have h_int : ∀ i, Integrable (X i) μ := fun i ↦ (hL2 i).integrable one_le_two
  have h_tail_proj : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) → ∀ {t_val D : ℝ},
      0 < t_val → t_val ≤ 1 →
      2 * ((∑ i : Fin n, ∫ ω, L (X i ω) ^ 2 ∂μ) + R * (Real.sqrt t_val * k) / 3) ≤ D →
      0 ≤ ∑ i : Fin n, ∫ ω, L (X i ω) ^ 2 ∂μ → (Real.sqrt t_val * k) ^ 2 / D = k ^ 2 / (A + B) →
      μ.real {ω | Real.sqrt t_val * k ≤ |∑ i : Fin n, L (X i ω)|} ≤
        2 * Real.exp (-(k ^ 2 / (A + B))) := by
    intro L hL t_val D ht_pos _ hden hV0 heq
    have hbern := (h_indep.comp (fun _ ↦ L)
      fun _ ↦ L.continuous.measurable).measureReal_abs_sum_ge_le_of_abs_le
      (s := Finset.univ) (b := R) (ε := Real.sqrt t_val * k)
      (fun i _ ↦ (L.continuous.measurable.comp (hX i)).aemeasurable)
      (fun i _ ↦ by simpa [hmean i] using L.integral_comp_comm (h_int i))
      (fun i _ ↦ by filter_upwards [hb i] with ω hω; exact (hL _).trans hω) (by positivity)
    dsimp only [Function.comp_apply] at hbern
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_div, ← heq]
    have hε_pos : 0 < Real.sqrt t_val * k := mul_pos (Real.sqrt_pos.mpr ht_pos) hk
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
  have h_re_tail : μ.real {ω | Real.sqrt θ * k ≤ |∑ i : Fin n, (X i ω).re|} ≤
      2 * Real.exp (-(k ^ 2 / (A + B))) := by
    simpa [Complex.reCLM_apply] using
      h_tail_proj Complex.reCLM Complex.abs_re_le_norm (D := A) hθ_pos hθ_le
        (by have : Real.sqrt θ * k ≤ k :=
              mul_le_of_le_one_left hk.le (by simpa using Real.sqrt_le_sqrt hθ_le)
            simp only [Complex.reCLM_apply]; dsimp only [A]; nlinarith)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (by rw [mul_pow, Real.sq_sqrt hθ_pos.le]; dsimp only [θ]
            field_simp [hA_pos.ne', (add_pos hA_pos hB_pos).ne'])
  have h_im_tail : μ.real {ω | Real.sqrt (1 - θ) * k ≤ |∑ i : Fin n, (X i ω).im|} ≤
      2 * Real.exp (-(k ^ 2 / (A + B))) := by
    simpa [Complex.imCLM_apply] using
      h_tail_proj Complex.imCLM Complex.abs_im_le_norm (D := B) h1mθ_pos (by linarith)
        (by have : Real.sqrt (1 - θ) * k ≤ k := mul_le_of_le_one_left hk.le
              (by simpa using Real.sqrt_le_sqrt (by linarith : 1 - θ ≤ 1))
            simp only [Complex.imCLM_apply]; dsimp only [B]; nlinarith)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (by rw [mul_pow, Real.sq_sqrt h1mθ_pos.le, h1mθ]
            field_simp [hB_pos.ne', (add_pos hA_pos hB_pos).ne'])
  let x : ℝ := k ^ 2 / (4 * (V + k * R))
  have hx_le : 2 * x ≤ k ^ 2 / (A + B) := by
    have hden_ne : V + k * R ≠ 0 := by positivity
    have hAB_le : A + B ≤ 2 * (V + k * R) := by
      dsimp only [A, B]; rw [hV_eq]; nlinarith [mul_pos hk hR_pos]
    rw [show 2 * x = k ^ 2 / (2 * (V + k * R)) by dsimp only [x]; field_simp [hden_ne]; ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hA_pos hB_pos) hAB_le
  by_cases hlog : x ≤ Real.log 2
  · have : (1 / 2 : ℝ) ≤ Real.exp (-x) :=
      (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num :
        (1 / 2 : ℝ) = Real.exp (-Real.log 2)).trans_le (Real.exp_le_exp.mpr (neg_le_neg hlog))
    exact measureReal_le_one.trans (by linarith)
  · push Not at hlog
    have hexp_lt : 2 * Real.exp (-x) < 1 := by
      have : Real.exp (-x) < 1 / 2 := (Real.exp_lt_exp.mpr (neg_lt_neg hlog)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num)
      linarith
    calc μ.real {ω | k ≤ ‖∑ i : Fin n, X i ω‖}
        ≤ 4 * Real.exp (-(k ^ 2 / (A + B))) :=
          (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
      _ ≤ 4 * Real.exp (-(2 * x)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx_le)) (by norm_num)
      _ = (2 * Real.exp (-x)) * (2 * Real.exp (-x)) := by
          rw [show -(2 * x) = -x + -x by ring, Real.exp_add]; ring
      _ ≤ 1 * (2 * Real.exp (-x)) := mul_le_mul_of_nonneg_right hexp_lt.le (by positivity)
      _ = 2 * Real.exp (-x) := one_mul _

/-! ### 3. Complex Talagrand Inequality -/

private lemma iSup_rat_abs_re_exp_mul_eq_norm (z : ℂ) :
    (⨆ q : ℚ, |Complex.re (Complex.exp (-(q : ℂ) * Complex.I) * z)|) = ‖z‖ := by
  have hexp_norm : ∀ q : ℚ, ‖Complex.exp (-(q : ℂ) * Complex.I)‖ = 1 := fun q ↦ by
    simpa using Complex.norm_exp_ofReal_mul_I (-(q : ℝ))
  refine le_antisymm (ciSup_le fun q ↦
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hexp_norm, one_mul])) ?_
  by_cases hz : z = 0
  · simp [hz]
  · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let η : ℝ := δ / (2 * ‖z‖)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith [show 0 < η by positivity] :
      z.arg - η < z.arg + η)
    have harg_dist : |z.arg - (q : ℝ)| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcos_ge : 1 - η ≤ Real.cos (z.arg - (q : ℝ)) := by
      have hlip := Real.abs_cos_sub_cos_le (z.arg - (q : ℝ)) 0
      rw [Real.cos_zero, sub_zero] at hlip
      linarith [(le_abs_self _).trans (by simpa [abs_sub_comm] using hlip)]
    have hre_eq : Complex.re (Complex.exp (-(q : ℂ) * Complex.I) * z) =
        ‖z‖ * Real.cos (z.arg - (q : ℝ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_left_comm, ← Complex.exp_add,
        show -(q : ℂ) * Complex.I + (z.arg : ℂ) * Complex.I =
          (((z.arg - (q : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
    have hbd : BddAbove (Set.range fun q' : ℚ ↦
        |Complex.re (Complex.exp (-(q' : ℂ) * Complex.I) * z)|) :=
      ⟨‖z‖, by rintro _ ⟨q', rfl⟩
               exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hexp_norm, one_mul])⟩
    have h_step : ‖z‖ * (1 - η) ≤
        ⨆ q' : ℚ, |Complex.re (Complex.exp (-(q' : ℂ) * Complex.I) * z)| :=
      (mul_le_mul_of_nonneg_left hcos_ge hz_norm.le).trans
        (hre_eq.symm ▸ (le_abs_self _).trans (le_ciSup hbd q))
    have h_lhs : ‖z‖ - δ / 2 = ‖z‖ * (1 - η) := by dsimp only [η]; field_simp [hz_norm.ne']
    linarith

/-- Explicit-constant complex Talagrand inequality (Appendix A):
`c₁ = 32`, `c₂(ε) = 8 * (2.5 + 32 / ε)`. -/
theorem lemma_talagrand_explicit {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → S} (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y μ) {g : ι → S → ℂ} (hg_meas : ∀ u, Measurable (g u))
    {m : ι → ℂ} (hm : ∀ u j, ∫ ω, g u (Y j ω) ∂μ = m u)
    {R v : ℝ} (hR : 0 < R) (hg_bdd : ∀ u x, ‖g u x‖ ≤ R) (hv : 0 < v)
    (hg_var : ∀ u j, ∫ ω, ‖g u (Y j ω) - ∫ ω', g u (Y j ω') ∂μ‖ ^ 2 ∂μ ≤ v ^ 2)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    let S_n : ι → Ω → ℂ := fun u ω ↦ (n : ℂ)⁻¹ * ∑ j, (g u (Y j ω) - m u)
    let Z : Ω → ℝ := fun ω ↦ ⨆ u, ‖S_n u ω‖
    μ.real {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} ≤
      2 * Real.exp (-(n : ℝ) * min (k ^ 2 / (32 * v ^ 2)) (k / (8 * (2.5 + 32 / ε) * R))) := by
  intro S_n Z
  have hm_bdd : ∀ u, ‖m u‖ ≤ R := fun u ↦ by
    rw [← hm u ⟨0, hn⟩]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const R)
      (ae_of_all _ fun ω ↦ hg_bdd u (Y ⟨0, hn⟩ ω))).trans_eq (by simp))
  let f : ι × ℚ → S → ℝ := fun p s ↦
    Complex.re (Complex.exp (-(p.2 : ℂ) * Complex.I) * (g p.1 s - m p.1))
  have hf_meas : ∀ p, Measurable (f p) := fun p ↦
    Complex.continuous_re.measurable.comp
      (measurable_const.mul ((hg_meas p.1).sub measurable_const))
  have hexp_norm : ∀ q : ℚ, ‖Complex.exp (-(q : ℂ) * Complex.I)‖ = 1 := fun q ↦ by
    simpa using Complex.norm_exp_ofReal_mul_I (-(q : ℝ))
  have hf_bdd : ∀ p s, |f p s| ≤ 2 * R := fun p s ↦
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, hexp_norm, one_mul]
      exact (norm_sub_le _ _).trans (by linarith [hg_bdd p.1 s, hm_bdd p.1]))
  have hf_mean : ∀ p j, ∫ ω, f p (Y j ω) ∂μ = 0 := fun p j ↦ by
    have hg_int : Integrable (fun ω ↦ g p.1 (Y j ω)) μ :=
      Integrable.of_bound ((hg_meas p.1).comp (hY_meas j)).aestronglyMeasurable R
        (ae_of_all _ fun ω ↦ hg_bdd p.1 (Y j ω))
    have hmul_int : Integrable (fun ω ↦
        Complex.exp (-(p.2 : ℂ) * Complex.I) * (g p.1 (Y j ω) - m p.1)) μ :=
      (hg_int.sub (integrable_const (m p.1))).const_mul _
    rw [show (fun ω ↦ f p (Y j ω)) = fun ω ↦
        Complex.reCLM (Complex.exp (-(p.2 : ℂ) * Complex.I) * (g p.1 (Y j ω) - m p.1)) from rfl,
      Complex.reCLM.integral_comp_comm hmul_int, integral_const_mul,
      integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul,
      hm p.1 j, sub_self, mul_zero, map_zero]
  let Z_sum : Ω → ℝ := fun ω ↦ ⨆ p : ι × ℚ, |∑ j : Fin n, f p (Y j ω)|
  have hZ_sum_eq : ∀ ω, Z_sum ω = (n : ℝ) * Z ω := fun ω ↦ by
    have hsum_bd : ∀ p : ι × ℚ, |∑ j : Fin n, f p (Y j ω)| ≤ (n : ℝ) * (2 * R) := fun p ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hf_bdd p (Y j ω)).trans_eq (by simp))
    have hciSup : Z_sum ω = ⨆ u : ι, ⨆ q : ℚ, |∑ j : Fin n, f (u, q) (Y j ω)| :=
      le_antisymm (ciSup_le fun ⟨u, q⟩ ↦
        (le_ciSup ⟨(n : ℝ) * (2 * R), by rintro _ ⟨q', rfl⟩; exact hsum_bd (u, q')⟩ q).trans
          (le_ciSup ⟨(n : ℝ) * (2 * R),
            by rintro _ ⟨u', rfl⟩; exact ciSup_le fun q' ↦ hsum_bd (u', q')⟩ u))
        (ciSup_le fun u ↦ ciSup_le fun q ↦
          le_ciSup ⟨(n : ℝ) * (2 * R), by rintro _ ⟨p, rfl⟩; exact hsum_bd p⟩ (u, q))
    rw [hciSup]
    have h_inner : ∀ u : ι, (⨆ q : ℚ, |∑ j : Fin n, f (u, q) (Y j ω)|) = (n : ℝ) * ‖S_n u ω‖ :=
      fun u ↦ by
      have hq : ∀ q : ℚ, |∑ j : Fin n, f (u, q) (Y j ω)| =
          |Complex.re (Complex.exp (-(q : ℂ) * Complex.I) * ∑ j : Fin n, (g u (Y j ω) - m u))| :=
        fun q ↦ by dsimp only [f]; rw [← Complex.re_sum, ← Finset.mul_sum]
      simp_rw [hq, iSup_rat_abs_re_exp_mul_eq_norm]; dsimp only [S_n]
      rw [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]
    simp_rw [h_inner]; exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  let σsq : ℝ := ⨆ p : ι × ℚ, ∑ j : Fin n, ∫ ω, (f p (Y j ω)) ^ 2 ∂μ
  have hσ_le : σsq ≤ (n : ℝ) * v ^ 2 := by
    refine ciSup_le fun p ↦ (Finset.sum_le_sum fun j _ ↦ (integral_mono ?_ ?_ fun ω ↦ ?_).trans
      (hg_var p.1 j)).trans_eq (by simp)
    · exact Integrable.of_bound
        (((hf_meas p).comp (hY_meas j)).pow_const 2).aestronglyMeasurable ((2 * R) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf_bdd p (Y j ω)) 2)
    · exact Integrable.of_bound
        ((((hg_meas p.1).comp (hY_meas j)).sub measurable_const).norm.pow_const
          2).aestronglyMeasurable
        ((2 * R) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hm p.1 j]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hg_bdd p.1 (Y j ω), hm_bdd p.1])) 2)
    · rw [hm p.1 j]
      have habs : |f p (Y j ω)| ≤ ‖g p.1 (Y j ω) - m p.1‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hexp_norm, one_mul])
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  let t : ℝ := (n : ℝ) * min (k ^ 2 / (32 * v ^ 2)) (k / (8 * (2.5 + 32 / ε) * R))
  have hmassart := measureReal_iSup_abs_sum_ge_le_massart hY_meas hY_indep hf_meas (a := 2 * R)
    (by positivity) hf_bdd hf_mean (η := ε) (t := t) hε (by positivity)
  have hB_le : √σsq * √(2 * 4 * t) ≤ (n : ℝ) * (k / 2) := by
    have h2 : √(2 * 4 * t) ≤ √(8 * ((n : ℝ) * (k ^ 2 / (32 * v ^ 2)))) := by
      rw [show (2 : ℝ) * 4 * t = 8 * t by ring]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n)) (by norm_num))
    calc √σsq * √(2 * 4 * t)
        ≤ √((n : ℝ) * v ^ 2) * √(8 * ((n : ℝ) * (k ^ 2 / (32 * v ^ 2)))) :=
          mul_le_mul (Real.sqrt_le_sqrt hσ_le) h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = √(((n : ℝ) * (k / 2)) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hv.ne']; ring
      _ = (n : ℝ) * (k / 2) := Real.sqrt_sq (by positivity)
  have hC_le : (2.5 + 32 / ε) * (2 * R) * t ≤ (n : ℝ) * (k / 4) := by
    have ht2 := mul_le_mul_of_nonneg_left (min_le_right (k ^ 2 / (32 * v ^ 2))
      (k / (8 * (2.5 + 32 / ε) * R))) (Nat.cast_nonneg n)
    have hden : 0 < 8 * (2.5 + 32 / ε) * R := by positivity
    exact (mul_le_mul_of_nonneg_left ht2 (by positivity)).trans_eq
      (by field_simp [hden.ne', hR.ne']; ring)
  have hset : {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} ⊆
      {ω | (1 + ε) * ∫ ω', Z_sum ω' ∂μ + √σsq * √(2 * 4 * t) +
        (2.5 + 32 / ε) * (2 * R) * t ≤ Z_sum ω} := by
    intro ω hω; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hE_eq : ∫ ω', Z_sum ω' ∂μ = (n : ℝ) * ∫ ω', Z ω' ∂μ := by
      simp_rw [hZ_sum_eq]; exact integral_const_mul _ _
    change (1 + ε) * ∫ ω', Z_sum ω' ∂μ + √σsq * √(2 * 4 * t) + (2.5 + 32 / ε) * (2 * R) * t ≤
      Z_sum ω
    rw [hZ_sum_eq ω, hE_eq]
    linarith [mul_le_mul_of_nonneg_left hω hn_pos.le, mul_pos hn_pos hk]
  calc μ.real {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω}
      ≤ Real.exp (-t) := (measureReal_mono hset).trans hmassart
    _ ≤ 2 * Real.exp (-t) := by linarith [Real.exp_pos (-t)]
    _ = 2 * Real.exp (-(n : ℝ) * min (k ^ 2 / (32 * v ^ 2)) (k / (8 * (2.5 + 32 / ε) * R))) := by
        dsimp only [t]; ring_nf

/-- Complex Talagrand inequality (Appendix A): for every `ε > 0`, there exist constants
`c₁, c₂ > 0` depending only on `ε` giving the exponential tail bound for suprema of centered
complex empirical averages. -/
theorem lemma_talagrand {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}, 0 < n →
        ∀ {Y : Fin n → Ω → S}, (∀ j, Measurable (Y j)) → iIndepFun Y μ →
        ∀ {g : ι → S → ℂ}, (∀ u, Measurable (g u)) →
        ∀ {m : ι → ℂ}, (∀ u j, ∫ ω, g u (Y j ω) ∂μ = m u) →
        ∀ {R v : ℝ}, 0 < R → (∀ u x, ‖g u x‖ ≤ R) → 0 < v →
        (∀ u j, ∫ ω, ‖g u (Y j ω) - ∫ ω', g u (Y j ω') ∂μ‖ ^ 2 ∂μ ≤ v ^ 2) →
        ∀ {k : ℝ}, 0 < k →
          let S_n : ι → Ω → ℂ := fun u ω ↦ (n : ℂ)⁻¹ * ∑ j, (g u (Y j ω) - m u)
          let Z : Ω → ℝ := fun ω ↦ ⨆ u, ‖S_n u ω‖
          μ.real {ω | (1 + ε) * ∫ ω', Z ω' ∂μ + k ≤ Z ω} ≤
            2 * Real.exp (-(n : ℝ) * min (k ^ 2 / (c₁ * v ^ 2)) (k / (c₂ * R))) :=
  ⟨32, by norm_num, 8 * (2.5 + 32 / ε), by positivity,
    fun {_} _ {_} hn _ hY_meas hY_indep _ hg_meas _ hm _ _ hR hg_bdd hv hg_var _ hk ↦
      lemma_talagrand_explicit hn hY_meas hY_indep hg_meas hm hR hg_bdd hv hg_var hε hk⟩

/-! ### 4. Bracketing Entropy and Uniform Empirical Characteristic Bound -/

/-- `L²(μ)` bracketing entropy integral
`J_{[\cdot]}(δ, 𝒢) := ∫_{(0, δ]} √(log N_{[\cdot]}(ε, 𝒢)) dε` (Section 6). -/
def bracketingEntropyIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (δ : ℝ)
    (𝒢 : Set (α → ℝ)) : ℝ :=
  ∫ ε in Set.Ioc 0 δ, √(Real.log ((bracketingNumberL2 μ ε 𝒢).toNat : ℝ))

/-- Definitional expansion of `bracketingEntropyIntegral`. -/
lemma bracketingEntropyIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (δ : ℝ)
    (𝒢 : Set (α → ℝ)) :
    bracketingEntropyIntegral μ δ 𝒢 =
      ∫ ε in Set.Ioc 0 δ, √(Real.log ((bracketingNumberL2 μ ε 𝒢).toNat : ℝ)) := by rfl

/-- Nonnegativity of `bracketingEntropyIntegral`. -/
theorem bracketingEntropyIntegral_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (δ : ℝ)
    (𝒢 : Set (α → ℝ)) : 0 ≤ bracketingEntropyIntegral μ δ 𝒢 :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- `bracketingEntropyIntegral` vanishes when `δ ≤ 0`. -/
theorem bracketingEntropyIntegral_of_nonpos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {δ : ℝ} (hδ : δ ≤ 0) (𝒢 : Set (α → ℝ)) : bracketingEntropyIntegral μ δ 𝒢 = 0 := by
  rw [bracketingEntropyIntegral_def, Set.Ioc_eq_empty (not_lt.mpr hδ), Measure.restrict_empty,
    integral_zero_measure]

/-- `L²(μ)` bracket characterization in squared integral form `∫ |l - u|² dμ ≤ ε²` for `ε ≥ 0`. -/
theorem isL2Bracket_iff_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : ℝ} (hε : 0 ≤ ε) {l u : α → ℝ} :
    IsL2Bracket μ ε l u ↔
      MemLp l 2 μ ∧ MemLp u 2 μ ∧ (∀ a, l a ≤ u a) ∧ ∫ a, |l a - u a| ^ 2 ∂μ ≤ ε ^ 2 := by
  rw [isL2Bracket_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show (fun a ↦ |l a - u a| ^ 2) = fun a ↦ (u a - l a) ^ 2 by ext a; rw [sq_abs]; ring,
    ← l2Norm_sq]
  exact ⟨fun h ↦ pow_le_pow_left₀ (l2Norm_nonneg _ _) h 2,
    fun h ↦ le_of_pow_le_pow_left₀ (by norm_num) hε h⟩

/-- `L²(μ)` bracketing cover characterization via `ProbabilityTheory.functionBracket` and squared
bracket size `∫ |p.1 - p.2|² dμ ≤ ε²` for `ε ≥ 0`. -/
theorem isL2BracketingCover_iff_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : ℝ} (hε : 0 ≤ ε) {𝒢 : Set (α → ℝ)} {B : Finset ((α → ℝ) × (α → ℝ))} :
    IsL2BracketingCover μ ε 𝒢 B ↔
      (∀ p ∈ B, MemLp p.1 2 μ ∧ MemLp p.2 2 μ ∧ (∀ a, p.1 a ≤ p.2 a) ∧
        ∫ a, |p.1 a - p.2 a| ^ 2 ∂μ ≤ ε ^ 2) ∧
        ∀ f ∈ 𝒢, ∃ p ∈ B, f ∈ functionBracket p.1 p.2 := by
  rw [isL2BracketingCover_iff]
  exact and_congr_left fun _ ↦ forall₂_congr fun p _ ↦ isL2Bracket_iff_integral_sq_le hε

private lemma logWeight_abs_sub_le {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    |logWeight δ u - logWeight δ v| ≤ (1 / 2 + δ) * |u - v| := by
  let p : ℝ := 1 / 2 + δ
  have hp : 0 < p := by positivity
  have hrpow_lip : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → |b ^ (-p) - a ^ (-p)| ≤ p * (b - a) := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-p)) (Set.Icc a b) := fun t ht ↦
        (Real.continuousAt_rpow_const t (-p)
          (Or.inl (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun s : ℝ ↦ s ^ (-p)) ((-p) * t ^ (-p - 1)) t := fun t ht ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := t) (p := -p)
          (Or.inl (lt_of_lt_of_le zero_lt_one (ha.trans ht.1.le)).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-p)) _ hlt hcont hderiv
      have hc_gt : 1 < c := lt_of_le_of_lt ha hc.1
      have hcpow : c ^ (-p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc_gt.le (by linarith)
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      rw [← hslope, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc_gt) _), abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hcpow hp.le).trans_eq (mul_one _)) (sub_pos.mpr hlt).le
  have hlog_lip : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      Real.log (Real.exp 1 + y) - Real.log (Real.exp 1 + x) ≤ y - x := fun {x y} hx hxy ↦ by
    have h1 : 0 < Real.exp 1 + x := add_pos_of_pos_of_nonneg (Real.exp_pos 1) hx
    have h2 : 0 < Real.exp 1 + y := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (hx.trans hxy)
    rw [← Real.log_div h2.ne' h1.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans ?_
    rw [div_sub_one h1.ne', show Real.exp 1 + y - (Real.exp 1 + x) = y - x by ring]
    exact div_le_self (sub_nonneg.mpr hxy) (by linarith [Real.add_one_lt_exp (one_ne_zero)])
  have hw_eq : ∀ t : ℝ, logWeight δ t = (Real.log (Real.exp 1 + |t|)) ^ (-p) := fun t ↦ by
    rw [logWeight_def]; congr 1; ring
  have h_ord : ∀ {a b : ℝ}, |a| ≤ |b| →
      |(Real.log (Real.exp 1 + |b|)) ^ (-p) - (Real.log (Real.exp 1 + |a|)) ^ (-p)| ≤
        p * |a - b| := fun {a b} hab ↦
    (hrpow_lip (one_le_log_exp_add_abs a) (Real.log_le_log (by positivity) (by linarith))).trans
      ((mul_le_mul_of_nonneg_left (hlog_lip (abs_nonneg a) hab) hp.le).trans
        (mul_le_mul_of_nonneg_left
          (by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub b a) hp.le))
  rw [hw_eq u, hw_eq v]
  rcases le_total |u| |v| with huv | hvu
  · rw [abs_sub_comm]; exact h_ord huv
  · rw [abs_sub_comm u v]; exact h_ord hvu

private def trigFeat (φ : ℝ → ℝ) (δ U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  logWeight δ U * φ (U * (x 0 + x 1))

private lemma trigFeat_abs_le {φ : ℝ → ℝ} (hφ : ∀ t, |φ t| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (q : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : |trigFeat φ δ q a| ≤ 1 := by
  dsimp only [trigFeat]; rw [abs_mul, abs_of_pos (logWeight_pos δ q)]
  exact (mul_le_mul (logWeight_le_one hδ q) (hφ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

private lemma trigFeat_measurable {φ : ℝ → ℝ} (hφ : Continuous φ) (δ q : ℝ) :
    Measurable (trigFeat φ δ q) :=
  measurable_const.mul (hφ.measurable.comp (measurable_const.mul
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).add
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))))

private lemma empiricalL2Dist_trigFeat_le {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : ℝ → ℝ} (hφ_bdd : ∀ t, |φ t| ≤ 1)
    (hφ_lip : ∀ s t, |φ s - φ t| ≤ |s - t|) {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    empiricalL2Dist x (trigFeat φ δ u) (trigFeat φ δ v) ≤
      √(2 * (1 / 2 + δ) ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2)) * |u - v| := by
  have hsq : ∀ a : EuclideanSpace ℝ (Fin 2), (trigFeat φ δ u a - trigFeat φ δ v a) ^ 2 ≤
      (2 * (1 / 2 + δ) ^ 2 + 4 * ‖a‖ ^ 2) * |u - v| ^ 2 := fun a ↦ by
    have hnorm_sq : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hcoord : |a 0 + a 1| ≤ √2 * ‖a‖ := le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (by positivity) (by rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
                          nlinarith [sq_nonneg (a 0 - a 1)])
    have h1 : |(logWeight δ u - logWeight δ v) * φ (u * (a 0 + a 1))| ≤ (1 / 2 + δ) * |u - v| := by
      rw [abs_mul]; exact (mul_le_mul (logWeight_abs_sub_le hδ u v) (hφ_bdd _) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have h2 : |logWeight δ v * (φ (u * (a 0 + a 1)) - φ (v * (a 0 + a 1)))| ≤
        √2 * ‖a‖ * |u - v| := by
      rw [abs_mul, abs_of_pos (logWeight_pos δ v)]
      calc logWeight δ v * |φ (u * (a 0 + a 1)) - φ (v * (a 0 + a 1))|
          ≤ 1 * |u * (a 0 + a 1) - v * (a 0 + a 1)| :=
            mul_le_mul (logWeight_le_one hδ.le v) (hφ_lip _ _) (abs_nonneg _) zero_le_one
        _ = |u - v| * |a 0 + a 1| := by rw [one_mul, ← sub_mul, abs_mul]
        _ ≤ √2 * ‖a‖ * |u - v| := by
            linarith [mul_le_mul_of_nonneg_left hcoord (abs_nonneg (u - v))]
    have hpt : |trigFeat φ δ u a - trigFeat φ δ v a| ≤ ((1 / 2 + δ) + √2 * ‖a‖) * |u - v| := by
      dsimp only [trigFeat]
      rw [show logWeight δ u * φ (u * (a 0 + a 1)) - logWeight δ v * φ (v * (a 0 + a 1)) =
        (logWeight δ u - logWeight δ v) * φ (u * (a 0 + a 1)) +
          logWeight δ v * (φ (u * (a 0 + a 1)) - φ (v * (a 0 + a 1))) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hsq1 : (trigFeat φ δ u a - trigFeat φ δ v a) ^ 2 ≤
        ((1 / 2 + δ) + √2 * ‖a‖) ^ 2 * |u - v| ^ 2 := by
      rw [← mul_pow]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
    have hsq2 : ((1 / 2 + δ) + √2 * ‖a‖) ^ 2 ≤ 2 * (1 / 2 + δ) ^ 2 + 4 * ‖a‖ ^ 2 := by
      have : (√2 * ‖a‖) ^ 2 = 2 * ‖a‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg ((1 / 2 + δ) - √2 * ‖a‖)]
    exact hsq1.trans (mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _))
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n, (trigFeat φ δ u (x j) - trigFeat φ δ v (x j)) ^ 2 ≤
      (2 * (1 / 2 + δ) ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2)) * |u - v| ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsq (x j)) (by positivity)).trans_eq (by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)])

private lemma empiricalL2Dist_trigFeat_zero_le {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    {φ : ℝ → ℝ} (hφ_bdd : ∀ t, |φ t| ≤ 1) {δ : ℝ} (u : ℝ) :
    empiricalL2Dist x (trigFeat φ δ u) 0 ≤ logWeight δ u := by
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(logWeight_pos δ u).le]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n,
        (trigFeat φ δ u (x j) - (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (x j)) ^ 2 ≤
        (logWeight δ u) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ ↦ (logWeight δ u) ^ 2) fun j _ ↦ ?_)
        (by positivity)).trans_eq ?_
      · simp only [Pi.zero_apply, sub_zero, trigFeat]
        have habs : |logWeight δ u * φ (u * (x j 0 + x j 1))| ≤ logWeight δ u := by
          rw [abs_mul, abs_of_pos (logWeight_pos δ u)]
          exact (mul_le_mul_of_nonneg_left (hφ_bdd _) (logWeight_pos δ u).le).trans_eq (mul_one _)
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (logWeight_pos δ u).le)

private lemma coveringNumber_trigFinset_integrand_le {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : ℝ → ℝ} (hφ_bdd : ∀ t, |φ t| ≤ 1)
    (hφ_lip : ∀ s t, |φ s - φ t| ≤ |s - t|) {δ : ℝ} (hδ : 0 < δ)
    {S_m : Finset (EuclideanSpace ℝ (Fin 2) → ℝ)} (h0 : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∈ S_m)
    (hS_sub : (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
      Set.range (fun q : ℚ ↦ trigFeat φ δ q) ∪ {0})
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2) :
    let A : ℝ := √(2 * (1 / 2 + δ) ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2))
    let p : ℝ := 1 / 2 + δ
    let β : ℝ := p⁻¹ / 2
    √(Real.log (2 * ((Metric.coveringNumber ε.toNNReal
        (toEmpiricalL2 x '' (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)))).toNat : ℝ))) ≤
      √(Real.log (8 + 8 * A)) + (√p + 1) * (2 : ℝ) ^ β * ε ^ (-β) := by
  intro A p β
  let _ := Classical.decEq (EmpiricalL2 x)
  let α : ℝ := p⁻¹
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hA_pos : 0 < A := by
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2 := by positivity
    dsimp only [A]; exact Real.sqrt_pos.mpr (by positivity)
  let T : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
  let U : ℝ := Real.exp ((2 / ε) ^ α)
  have hU_ge : 1 ≤ U := Real.one_le_exp (by positivity)
  let h_step : ℝ := ε / (2 * A)
  have hh_pos : 0 < h_step := by positivity
  let K : ℕ := Nat.ceil (U / h_step)
  let C_fin : Finset (EmpiricalL2 x) := insert (0 : EmpiricalL2 x)
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image fun k : ℤ ↦
      toEmpiricalL2 x (trigFeat φ δ ((k : ℝ) * h_step)))
  have hcov : Metric.IsCover (ε / 2).toNNReal T (C_fin : Set (EmpiricalL2 x)) := by
    rintro t ⟨f, hfS, rfl⟩
    rcases hS_sub hfS with ⟨q, rfl⟩ | rfl
    · by_cases hw : logWeight δ q ≤ ε / 2
      · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        change edist (toEmpiricalL2 x (trigFeat φ δ q)) 0 ≤ ↑(ε / 2).toNNReal
        rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
          Real.coe_toNNReal _ (by positivity), ← toEmpiricalL2_zero x, dist_toEmpiricalL2]
        exact (empiricalL2Dist_trigFeat_zero_le x hφ_bdd q).trans hw
      · push Not at hw
        have hq_abs : |(q : ℝ)| ≤ U := by
          have hlog_pos := log_exp_add_abs_pos (q : ℝ)
          rw [show logWeight δ q = ((Real.log (Real.exp 1 + |(q : ℝ)|)) ^ p)⁻¹ by
            rw [logWeight_def, ← Real.rpow_neg hlog_pos.le]; congr 1; ring] at hw
          have hinv : (Real.log (Real.exp 1 + |(q : ℝ)|)) ^ p < 2 / ε := by
            simpa using inv_strictAnti₀ (by positivity) hw
          have h2 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hlog_pos p).le hinv
            (inv_pos.mpr hp_pos)
          rw [← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h2
          linarith [(Real.exp_log (by positivity)).symm.trans_lt (Real.exp_lt_exp.mpr h2),
            Real.exp_pos 1]
        let k : ℤ := Int.floor ((q : ℝ) / h_step)
        have hk_mem : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          have hK_ge : U / h_step ≤ K := Nat.le_ceil (U / h_step)
          rw [Finset.mem_Icc]
          exact ⟨Int.le_floor.mpr (by
            simpa using (neg_le_neg hK_ge).trans (by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hq_abs).1 hh_pos.le)),
            Int.cast_le (R := ℝ).mp (by
              simpa using (Int.floor_le ((q : ℝ) / h_step)).trans
                ((div_le_div_of_nonneg_right (abs_le.mp hq_abs).2 hh_pos.le).trans hK_ge))⟩
        refine ⟨toEmpiricalL2 x (trigFeat φ δ ((k : ℝ) * h_step)),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk_mem)), ?_⟩
        change edist (toEmpiricalL2 x (trigFeat φ δ q))
          (toEmpiricalL2 x (trigFeat φ δ ((k : ℝ) * h_step))) ≤ ↑(ε / 2).toNNReal
        rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
          Real.coe_toNNReal _ (by positivity), dist_toEmpiricalL2]
        have hdiff : |(q : ℝ) - (k : ℝ) * h_step| ≤ h_step := by
          have h3 : (k : ℝ) * h_step ≤ (q : ℝ) := (le_div_iff₀ hh_pos).mp (Int.floor_le _)
          have h4 : (q : ℝ) < ((k : ℝ) + 1) * h_step :=
            (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)
          rw [abs_of_nonneg (sub_nonneg.mpr h3)]; linarith
        exact (empiricalL2Dist_trigFeat_le hn x hφ_bdd hφ_lip hδ _ _).trans
          ((mul_le_mul_of_nonneg_left hdiff hA_pos.le).trans_eq
            (by dsimp only [h_step]; field_simp [hA_pos.ne']))
    · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
      change edist (toEmpiricalL2 x 0) 0 ≤ _; rw [toEmpiricalL2_zero, edist_self]; exact bot_le
  have hcov_num : Metric.coveringNumber ε.toNNReal T ≤ (C_fin : Set (EmpiricalL2 x)).encard := by
    have h2mul : (2 : ℝ≥0) * (ε / 2).toNNReal = ε.toNNReal := NNReal.coe_injective (by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hε_pos.le,
        Real.coe_toNNReal _ (by positivity : 0 ≤ ε / 2)]; ring)
    rw [← h2mul]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ T).trans
      hcov.externalCoveringNumber_le_encard
  have hcard_le : (Metric.coveringNumber ε.toNNReal T).toNat ≤ 2 * K + 2 := by
    have h1 : C_fin.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have h2 : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
    rw [Set.encard_coe_eq_coe_finsetCard] at hcov_num
    exact (ENat.toNat_le_of_le_natCast hcov_num).trans (by omega)
  have hcard_pos : 0 < (Metric.coveringNumber ε.toNNReal T).toNat :=
    ENat.toNat_pos ((Metric.coveringNumber_pos_iff (A := T) (ε := ε.toNNReal)).mpr
        ⟨toEmpiricalL2 x 0, 0, h0, rfl⟩).ne'
      (lt_of_le_of_lt hcov_num (by rw [Set.encard_coe_eq_coe_finsetCard]; simp)).ne
  have hnat_real : (2 * ((Metric.coveringNumber ε.toNNReal T).toNat : ℝ)) ≤
      (8 + 8 * A) * (2 / ε) * U := by
    have hK_real : (K : ℝ) < U / h_step + 1 := Nat.ceil_lt_add_one (by positivity)
    have hstep_eq : U / h_step = 2 * A * U / ε := by
      dsimp only [h_step]; field_simp [hA_pos.ne', hε_pos.ne']
    have hcast : ((Metric.coveringNumber ε.toNNReal T).toNat : ℝ) ≤ 2 * (K : ℝ) + 2 := by
      exact_mod_cast hcard_le
    have h8 : 1 ≤ (2 / ε) * U :=
      one_le_mul_of_one_le_of_one_le ((one_le_div hε_pos).mpr hε_le) hU_ge
    have hA8 : 0 ≤ A * (2 / ε) * U := by positivity
    nlinarith [show 2 * (2 * (U / h_step + 1) + 2) = 8 + 8 * A * U / ε by rw [hstep_eq]; ring,
      show 8 * A * U / ε = 4 * A * (2 / ε) * U by ring]
  have hlog_le : Real.log (2 * ((Metric.coveringNumber ε.toNNReal T).toNat : ℝ)) ≤
      Real.log (8 + 8 * A) + Real.log (2 / ε) + (2 / ε) ^ α := by
    have hlhs_pos : 0 < 2 * ((Metric.coveringNumber ε.toNNReal T).toNat : ℝ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) hcard_pos
    have hU_pos : 0 < U := zero_lt_one.trans_le hU_ge
    refine (Real.log_le_log hlhs_pos hnat_real).trans_eq ?_
    rw [Real.log_mul (by positivity) hU_pos.ne', Real.log_mul (by positivity) (by positivity),
      show Real.log U = (2 / ε) ^ α by dsimp only [U]; rw [Real.log_exp]]
  have hlog_div : Real.log (2 / ε) ≤ p * (2 / ε) ^ α := by
    have h2e_pos : 0 < 2 / ε := by positivity
    have hpow_le := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2e_pos α)
    rw [Real.log_rpow h2e_pos] at hpow_le
    have hpa : p * (α * Real.log (2 / ε)) = Real.log (2 / ε) := by
      dsimp only [α]; rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
    nlinarith [mul_le_mul_of_nonneg_left
      (by linarith : α * Real.log (2 / ε) ≤ (2 / ε) ^ α) hp_pos.le]
  have h_sqrt_pow : √((2 / ε) ^ α) = (2 / ε) ^ β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; dsimp only [β]; ring
  have h_sqrt_log2 : √(Real.log (2 / ε)) ≤ √p * (2 / ε) ^ β :=
    (Real.sqrt_le_sqrt hlog_div).trans_eq (by rw [Real.sqrt_mul hp_pos.le, h_sqrt_pow])
  have hsqrt_sum : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → √(a + b + c) ≤ √a + √b + √c :=
    fun a b c ha hb hc ↦ (Real.sqrt_le_sqrt (by
      have : (√a) ^ 2 + (√b) ^ 2 + (√c) ^ 2 = a + b + c := by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
      nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
        mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)])).trans_eq
      (Real.sqrt_sq (by positivity))
  have h_rpow_split : (2 / ε) ^ β = (2 : ℝ) ^ β * ε ^ (-β) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hε_pos.le,
      ← Real.rpow_neg hε_pos.le]
  calc √(Real.log (2 * ((Metric.coveringNumber ε.toNNReal T).toNat : ℝ)))
      ≤ √(Real.log (8 + 8 * A) + Real.log (2 / ε) + (2 / ε) ^ α) := Real.sqrt_le_sqrt hlog_le
    _ ≤ √(Real.log (8 + 8 * A)) + √(Real.log (2 / ε)) + √((2 / ε) ^ α) :=
        hsqrt_sum _ _ _ (Real.log_nonneg (by linarith))
          (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le)) (by positivity)
    _ ≤ √(Real.log (8 + 8 * A)) + (√p + 1) * (2 : ℝ) ^ β * ε ^ (-β) := by
        rw [mul_assoc _ ((2 : ℝ) ^ β), ← h_rpow_split]; linarith [h_sqrt_log2, h_sqrt_pow]

private lemma absDudleyEntropyIntegral_trigFinset_le {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : ℝ → ℝ} (hφ_bdd : ∀ t, |φ t| ≤ 1)
    (hφ_lip : ∀ s t, |φ s - φ t| ≤ |s - t|) {δ : ℝ} (hδ : 0 < δ)
    {S_m : Finset (EuclideanSpace ℝ (Fin 2) → ℝ)} (h0 : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∈ S_m)
    (hS_sub : (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
      Set.range (fun q : ℚ ↦ trigFeat φ δ q) ∪ {0}) :
    let A_sq : ℝ := 2 * (1 / 2 + δ) ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2)
    let p : ℝ := 1 / 2 + δ
    let β : ℝ := p⁻¹ / 2
    absDudleyEntropyIntegral 2 (toEmpiricalL2 x '' (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) ≤
      2 * (17 + 8 * A_sq) + (√p + 1) * 2 / (1 - β) := by
  intro A_sq p β
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hβ_lt : β < 1 := by
    have : p⁻¹ < 2 := (inv_lt_comm₀ hp_pos two_pos).mpr (by dsimp only [p]; linarith)
    dsimp only [β]; linarith
  have hA_sq_nonneg : 0 ≤ A_sq := by
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2 := by positivity
    dsimp only [A_sq]; positivity
  let A : ℝ := √A_sq
  let c₀ : ℝ := √(Real.log (8 + 8 * A))
  let c₁ : ℝ := (√p + 1) * (2 : ℝ) ^ β
  have hc₀_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Set.Ioc 0 2) :=
    integrableOn_const (hs := by simp [Real.volume_Ioc])
  have h_pow_int : IntegrableOn (fun ε : ℝ ↦ c₁ * ε ^ (-β)) (Set.Ioc 0 2) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c₁
  rw [absDudleyEntropyIntegral_def]
  have hmono : (∫ ε in Set.Ioc (0 : ℝ) 2, √(Real.log (2 * ((Metric.coveringNumber ε.toNNReal
        (toEmpiricalL2 x '' (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)))).toNat : ℝ)))) ≤
      (∫ _ in Set.Ioc (0 : ℝ) 2, c₀) + ∫ ε in Set.Ioc (0 : ℝ) 2, c₁ * ε ^ (-β) :=
    (setIntegral_mono_on (integrableOn_absDudleyEntropyIntegrand_of_finite
        (S_m.finite_toSet.image _) 2) (hc₀_int.add h_pow_int) measurableSet_Ioc
      fun ε hε ↦ (coveringNumber_trigFinset_integrand_le hn x hφ_bdd hφ_lip hδ h0 hS_sub
        hε.1 hε.2).trans_eq (by dsimp only [Pi.add_apply, c₀, c₁, A, A_sq, p, β])).trans_eq
      (integral_add hc₀_int h_pow_int)
  have hA_le : A ≤ 1 + A_sq :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hc0_le : c₀ ≤ 17 + 8 * A_sq := by
    have := Real.log_le_sub_one_of_pos
      (by have := Real.sqrt_nonneg A_sq; positivity : 0 < 8 + 8 * A)
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hterm1 : (∫ _ in Set.Ioc (0 : ℝ) 2, c₀) ≤ 2 * (17 + 8 * A_sq) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num), sub_zero]
    linarith
  have hterm2 : (∫ ε in Set.Ioc (0 : ℝ) 2, c₁ * ε ^ (-β)) = (√p + 1) * 2 / (1 - β) := by
    rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : -β + 1 ≠ 0), sub_zero,
      show -β + 1 = 1 - β by ring]
    have h2_eq : (2 : ℝ) ^ β * (2 : ℝ) ^ (1 - β) = 2 := by rw [← Real.rpow_add two_pos]; norm_num
    dsimp only [c₁]; rw [← mul_div_assoc, mul_assoc, h2_eq]
  linarith

private lemma absEmpiricalRademacherComplexity_trigClass_le {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : ℝ → ℝ} (hφ_bdd : ∀ t, |φ t| ≤ 1)
    (hφ_lip : ∀ s t, |φ s - φ t| ≤ |s - t|) {δ : ℝ} (hδ : 0 < δ) :
    let ℱ : Set (EuclideanSpace ℝ (Fin 2) → ℝ) := Set.range (fun q : ℚ ↦ trigFeat φ δ q)
    let A_sq : ℝ := 2 * (1 / 2 + δ) ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ ^ 2)
    let p : ℝ := 1 / 2 + δ
    let β : ℝ := p⁻¹ / 2
    absEmpiricalRademacherComplexity ℱ x ≤
      (12 / √(n : ℝ)) * (2 * (17 + 8 * A_sq) + (√p + 1) * 2 / (1 - β)) := by
  intro ℱ A_sq p β
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h_abs1 : ∀ f ∈ ℱ ∪ {(0 : EuclideanSpace ℝ (Fin 2) → ℝ)},
      ∀ a : EuclideanSpace ℝ (Fin 2), |f a| ≤ 1 := by
    rintro _ (⟨q, rfl⟩ | rfl) a
    · exact trigFeat_abs_le hφ_bdd hδ.le q a
    · simp
  have h_finset_bound : ∀ S_m : Finset (EuclideanSpace ℝ (Fin 2) → ℝ),
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∈ S_m →
      (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆ ℱ ∪ {0} →
      absEmpiricalRademacherComplexity (S_m : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) x ≤
        (12 / √(n : ℝ)) * (2 * (17 + 8 * A_sq) + (√p + 1) * 2 / (1 - β)) := by
    intro S_m h0 hS_sub
    have hdiam : ∀ f ∈ S_m, ∀ g ∈ S_m, empiricalL2Dist x f g ≤ 2 := fun f hf g hg ↦ by
      rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n, (f (x j) - g (x j)) ^ 2 ≤ 4 :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun j _ ↦ by
          have habs : |f (x j) - g (x j)| ≤ 2 := (abs_sub _ _).trans
            (by linarith [h_abs1 f (hS_sub hf) (x j), h_abs1 g (hS_sub hg) (x j)])
          exact (sq_abs _).symm.trans_le
            ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)))
          (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul])
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hch := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x h0
      (D := 2) (by norm_num) hdiam
    rw [Fintype.card_fin] at hch
    exact hch.trans (mul_le_mul_of_nonneg_left
      (absDudleyEntropyIntegral_trigFinset_le hn x hφ_bdd hφ_lip hδ h0 hS_sub) (by positivity))
  refine (absEmpiricalRademacherComplexity_mono Set.subset_union_left
    ⟨1, fun f hf _ ↦ h_abs1 f hf _⟩).trans (le_of_forall_pos_lt_add fun r hr ↦ ?_)
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2) → ℝ)
  let _ := Classical.decEq (Fin n)
  let Φ : (Fin n → ℤˣ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ := fun ε f ↦
    |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, ((ε j : ℤ) : ℝ) * f (x j)|
  have hΦ_bdd : ∀ ε f, f ∈ ℱ ∪ {0} → Φ ε f ≤ 1 := fun ε f hf ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Φ]; rw [abs_mul, abs_of_nonneg (by positivity), Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
        rw [abs_mul, show |((ε j : ℤ) : ℝ)| = 1 by
          rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h], one_mul]
        exact h_abs1 f hf (x j))) (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul])
  have h_witness : ∀ ε : Fin n → ℤˣ, ∃ f ∈ ℱ ∪ {0}, sSup (Φ ε '' (ℱ ∪ {0})) - r / 2 < Φ ε f :=
    fun ε ↦ by
      obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
        (⟨Φ ε 0, 0, Or.inr rfl, rfl⟩ : (Φ ε '' (ℱ ∪ {0})).Nonempty)
        (sub_lt_self (sSup (Φ ε '' (ℱ ∪ {0}))) (half_pos hr))
      exact ⟨f, hf, hlt⟩
  choose f_ε hf_ε_mem hf_ε_lt using h_witness
  let S_r : Finset (EuclideanSpace ℝ (Fin 2) → ℝ) := insert 0 (Finset.univ.image f_ε)
  have hSr0 : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∈ S_r := Finset.mem_insert_self _ _
  have hSr_sub : (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆ ℱ ∪ {0} := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact Or.inr rfl
    · obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hf'; exact hf_ε_mem ε
  have h_sum_lt : ∑ ε : Fin n → ℤˣ, sSup (Φ ε '' (ℱ ∪ {0})) <
      ∑ ε : Fin n → ℤˣ, (sSup (Φ ε '' (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) + r / 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε _ ↦ by
      have hbdd_Sr : BddAbove (Φ ε '' (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) :=
        ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact hΦ_bdd ε f (hSr_sub hf)⟩
      linarith [hf_ε_lt ε, le_csSup hbdd_Sr ⟨f_ε ε, Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ ε))), rfl⟩]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := by positivity
  have h_exp_lt : absEmpiricalRademacherComplexity (ℱ ∪ {0}) x <
      absEmpiricalRademacherComplexity (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) x + r := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have h_split : ∑ ε : Fin n → ℤˣ,
          (sSup (Φ ε '' (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) + r / 2) =
        (∑ ε : Fin n → ℤˣ, sSup (Φ ε '' (S_r : Set (EuclideanSpace ℝ (Fin 2) → ℝ)))) +
          (Fintype.card (Fin n → ℤˣ) : ℝ) * (r / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 := (div_lt_div_iff_of_pos_right hcard_pos).mpr (h_sum_lt.trans_eq h_split)
    rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne'] at h1
    change (∑ ε : Fin n → ℤˣ, sSup (Φ ε '' (ℱ ∪ {0}))) / (Fintype.card (Fin n → ℤˣ) : ℝ) < _
    linarith
  exact h_exp_lt.trans_le (add_le_add (h_finset_bound S_r hSr0 hSr_sub) le_rfl)

private lemma integrable_norm_sq_of_integrable_rpow_two_add
    {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ := by
  refine ((integrable_const (1 : ℝ)).add hInt).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; change ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ (2 + γ)
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · linarith [pow_le_one₀ (norm_nonneg x) hx (n := 2), show (0 : ℝ) ≤ ‖x‖ ^ (2 + γ) by positivity]
  · linarith [Real.rpow_two ‖x‖ ▸ Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 2 ≤ 2 + γ)]

private lemma norm_normalizedEmpiricalCharFun_mul_logWeight_le {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₀] {δ : ℝ} (hδ : 0 ≤ δ) (U : ℝ) :
    ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec U)‖ * logWeight δ U ≤ √(n : ℝ) * 2 := by
  rw [normalizedEmpiricalCharFun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm : ‖empiricalCharFun2D xvec (diagVec U) - charFun μ₀ (diagVec U)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_empiricalCharFun2D_le_one xvec (diagVec U),
        norm_charFun_le_one (μ := μ₀) (diagVec U)])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    (logWeight_le_one hδ U) (logWeight_pos δ U).le (by positivity)).trans_eq (mul_one _)

private lemma weightedDiagSupNorm_normalizedEmpiricalCharFun_eq_iSup_rat {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₀] {δ : ℝ} (hδ : 0 < δ) :
    weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec (charFun μ₀)) =
      ⨆ q : ℚ, ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec q)‖ * logWeight δ q := by
  rw [weightedDiagSupNorm_def]
  let g : ℝ → ℝ := fun U ↦
    ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec U)‖ * logWeight δ U
  have hcont_diag : Continuous diagVec := by
    rw [show diagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, U] : Fin 2 → ℝ) from funext diagVec_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)
  have hcont_emp : Continuous (normalizedEmpiricalCharFun xvec (charFun μ₀)) := by
    rw [show normalizedEmpiricalCharFun xvec (charFun μ₀) = fun u ↦ (Real.sqrt n : ℂ) *
      ((n : ℂ)⁻¹ * (∑ j : Fin n, Complex.exp ((⟪u, xvec j⟫ : ℂ) * Complex.I)) -
        charFun μ₀ u) by ext u; rw [normalizedEmpiricalCharFun_def, empiricalCharFun2D_def]]
    have hcf : Continuous (charFun μ₀) := continuous_charFun; fun_prop
  have hcont_w : Continuous (logWeight δ) := by
    rw [show logWeight δ = fun U ↦ (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ) by
      ext U; exact logWeight_def δ U]
    exact Continuous.rpow_const ((continuous_const.add continuous_abs).log fun U ↦
      (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg U)).ne')
      fun U ↦ Or.inl (log_exp_add_abs_pos U).ne'
  have hcont_g : Continuous g := (hcont_emp.comp hcont_diag).norm.mul hcont_w
  have hbdd : BddAbove (Set.range g) := ⟨Real.sqrt n * 2, by
    rintro _ ⟨U, rfl⟩; exact norm_normalizedEmpiricalCharFun_mul_logWeight_le xvec μ₀ hδ.le U⟩
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ g q) :=
    hbdd.mono (Set.range_comp_subset_range ((↑) : ℚ → ℝ) g)
  refine le_antisymm (ciSup_le fun U ↦ ?_) (ciSup_le fun q ↦ le_ciSup hbdd (q : ℝ))
  by_contra! hlt
  obtain ⟨r, _, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_g) U hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : U - r < U + r)
  exact (hr_ball (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))).not_ge
    (le_ciSup hbdd_q q)

private lemma weightedDiagSupNorm_normalizedEmpiricalCharFun_le {n : ℕ} (hn : 1 ≤ n)
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ₀] {δ : ℝ} (hδ : 0 < δ) :
    let ℱCos : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Set.range (fun q : ℚ ↦ trigFeat Real.cos δ q)
    let ℱSin : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Set.range (fun q : ℚ ↦ trigFeat Real.sin δ q)
    weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec (charFun μ₀)) ≤
      √(n : ℝ) * empiricalSupDiscrepancy μ₀ ℱCos xvec +
        √(n : ℝ) * empiricalSupDiscrepancy μ₀ ℱSin xvec := by
  intro ℱCos ℱSin
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [weightedDiagSupNorm_normalizedEmpiricalCharFun_eq_iSup_rat xvec μ₀ hδ]
  refine ciSup_le fun q ↦ ?_
  have h_comp : ∀ {φ : ℝ → ℝ} (L : ℂ →L[ℝ] ℝ), Continuous φ → (∀ t, |φ t| ≤ 1) →
      (∀ t : ℝ, L (Complex.exp ((t : ℂ) * Complex.I)) = φ t) →
      |L (empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q))| * logWeight δ q ≤
        empiricalSupDiscrepancy μ₀ (Set.range (fun r : ℚ ↦ trigFeat φ δ r)) xvec := by
    intro φ L hcont hbdd hL_exp
    have hint_cf : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, diagVec (q : ℝ)⟫ : ℂ) * Complex.I)) μ₀ :=
      Integrable.of_bound (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hL_emp : L (empiricalCharFun2D xvec (diagVec q)) =
        empiricalExpectation xvec (fun x ↦ φ ((q : ℝ) * (x 0 + x 1))) := by
      rw [empiricalCharFun2D_def,
        show (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪diagVec (q : ℝ), xvec j⟫ : ℂ) * Complex.I) =
          ((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, Complex.exp ((⟪diagVec (q : ℝ), xvec j⟫ : ℂ) * Complex.I)
          from by rw [Complex.real_smul]; push_cast; rfl,
        map_smul, map_sum, smul_eq_mul, empiricalExpectation_def, Fintype.card_fin]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [inner_diagVec]; exact hL_exp _)
    have hL_cf : L (charFun μ₀ (diagVec q)) =
        ∫ x : EuclideanSpace ℝ (Fin 2), φ ((q : ℝ) * (x 0 + x 1)) ∂μ₀ := by
      rw [charFun_apply, ← L.integral_comp_comm hint_cf]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [real_inner_comm, inner_diagVec]; exact hL_exp _)
    have hbddA : BddAbove ((fun f ↦ |empiricalExpectation xvec f - ∫ a, f a ∂μ₀|) ''
        Set.range (fun r : ℚ ↦ trigFeat φ δ r)) :=
      bddAbove_empiricalSupDiscrepancy_of_osc μ₀
        (by rintro _ ⟨r, rfl⟩
            exact Integrable.of_bound (trigFeat_measurable hcont δ r).aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ by
                simpa [Real.norm_eq_abs] using trigFeat_abs_le hbdd hδ.le r x))
        (B := 2) (by rintro _ ⟨r, rfl⟩ a b
                     linarith [abs_sub (trigFeat φ δ r a) (trigFeat φ δ r b),
                       trigFeat_abs_le hbdd hδ.le r a, trigFeat_abs_le hbdd hδ.le r b]) xvec
    rw [← abs_of_pos (logWeight_pos δ q), ← abs_mul, map_sub, hL_emp, hL_cf,
      show (empiricalExpectation xvec (fun x ↦ φ ((q : ℝ) * (x 0 + x 1))) -
          ∫ x, φ ((q : ℝ) * (x 0 + x 1)) ∂μ₀) * logWeight δ q =
        empiricalExpectation xvec (trigFeat φ δ q) - ∫ x, trigFeat φ δ q x ∂μ₀ by
        have hfun : trigFeat φ δ q = fun x ↦ logWeight δ q * φ ((q : ℝ) * (x 0 + x 1)) := rfl
        rw [hfun, empiricalExpectation_const_mul, integral_const_mul]; ring]
    exact abs_sub_le_empiricalSupDiscrepancy hbddA ⟨q, rfl⟩
  have hre_le := h_comp Complex.reCLM Real.continuous_cos Real.abs_cos_le_one
    (fun t ↦ by simp [Complex.exp_ofReal_mul_I_re])
  have him_le := h_comp Complex.imCLM Real.continuous_sin Real.abs_sin_le_one
    (fun t ↦ by simp [Complex.exp_ofReal_mul_I_im])
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_le him_le
  have hn_nonneg : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  rw [normalizedEmpiricalCharFun_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn_nonneg]
  calc √(n : ℝ) * ‖empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)‖ * logWeight δ q
      ≤ √(n : ℝ) * (|(empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)).re| +
          |(empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)).im|) * logWeight δ q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hn_nonneg)
          (logWeight_pos δ q).le
    _ = √(n : ℝ) * (|(empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)).re| *
            logWeight δ q) +
          √(n : ℝ) * (|(empiricalCharFun2D xvec (diagVec q) - charFun μ₀ (diagVec q)).im| *
            logWeight δ q) := by ring
    _ ≤ √(n : ℝ) * empiricalSupDiscrepancy μ₀ ℱCos xvec +
          √(n : ℝ) * empiricalSupDiscrepancy μ₀ ℱSin xvec :=
        add_le_add (mul_le_mul_of_nonneg_left hre_le hn_nonneg)
          (mul_le_mul_of_nonneg_left him_le hn_nonneg)

/-- Uniform-in-law expectation bound for the weighted empirical characteristic process on the
diagonal, with constant `C` depending only on `δ` and a uniform second-moment bound `M₂`. -/
theorem thm_ecf_bound_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
          ∫ ω, weightedDiagSupNorm δ
            (normalizedEmpiricalCharFun (fun j ↦ Y j ω) (charFun μ₀)) ∂μ ≤ C := by
  let p : ℝ := 1 / 2 + δ
  let β : ℝ := p⁻¹ / 2
  let C : ℝ := 48 * (2 * (17 + 8 * (2 * p ^ 2 + 4 * M₂)) + (√p + 1) * 2 / (1 - β))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hβ_lt : β < 1 := by
    have : p⁻¹ < 2 := (inv_lt_comm₀ hp_pos two_pos).mpr (by dsimp only [p]; linarith)
    dsimp only [β]; linarith
  have h1mβ : 0 < 1 - β := by linarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro μ₀ _ hsq_int hM₂_le Ω _ μ _ n hn Y hY_indep hY_law
  let M₂_act : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let πμ₀ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Φ : Ω → Fin n → EuclideanSpace ℝ (Fin 2) := fun ω j ↦ Y j ω
  have hΦ_aem : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable
  have hmap : μ.map Φ = πμ₀ := by
    rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_law j).aemeasurable),
      show (fun j : Fin n ↦ μ.map (Y j)) = fun _ ↦ μ₀ from funext fun j ↦ (hY_law j).map_eq]
  let W : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦
    weightedDiagSupNorm δ (normalizedEmpiricalCharFun xvec (charFun μ₀))
  have hW_meas : Measurable W := by
    rw [show W = fun xvec ↦
        ⨆ q : ℚ, ‖normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec q)‖ * logWeight δ q by
      ext xvec; exact weightedDiagSupNorm_normalizedEmpiricalCharFun_eq_iSup_rat xvec μ₀ hδ]
    refine Measurable.iSup fun q ↦ (Continuous.norm ?_).measurable.mul measurable_const
    rw [show (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        normalizedEmpiricalCharFun xvec (charFun μ₀) (diagVec q)) =
        fun xvec ↦ (Real.sqrt n : ℂ) * ((n : ℂ)⁻¹ *
          (∑ j : Fin n, Complex.exp ((⟪diagVec (q : ℝ), xvec j⟫ : ℂ) * Complex.I)) -
            charFun μ₀ (diagVec q)) by
      ext xvec; rw [normalizedEmpiricalCharFun_def, empiricalCharFun2D_def]]
    fun_prop
  change ∫ ω, W (Φ ω) ∂μ ≤ C
  rw [show ∫ ω, W (Φ ω) ∂μ = ∫ xvec, W xvec ∂πμ₀ by
    rw [← hmap, integral_map hΦ_aem hW_meas.aestronglyMeasurable]]
  have hW_int : Integrable W πμ₀ := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable (√(n : ℝ) * 2)
      (ae_of_all _ fun xvec ↦ ?_)
    have hW_eq := weightedDiagSupNorm_normalizedEmpiricalCharFun_eq_iSup_rat xvec μ₀ hδ
    have hW_nonneg : 0 ≤ W xvec := by
      dsimp only [W]; rw [hW_eq]
      exact iSup_nonneg fun q ↦ mul_nonneg (norm_nonneg _) (logWeight_pos δ q).le
    rw [Real.norm_of_nonneg hW_nonneg]; dsimp only [W]; rw [hW_eq]
    exact ciSup_le fun q ↦ norm_normalizedEmpiricalCharFun_mul_logWeight_le xvec μ₀ hδ.le q
  let A_sq : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun xvec ↦
    2 * p ^ 2 + 4 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖xvec j‖ ^ 2)
  have h_eval_int : ∀ j : Fin n,
      Integrable (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ‖xvec j‖ ^ 2) πμ₀ :=
    fun j ↦ ((measurePreserving_eval (fun _ : Fin n ↦ μ₀) j).integrable_comp
      hsq_int.aestronglyMeasurable).mpr hsq_int
  have hAsq_int : Integrable A_sq πμ₀ :=
    (integrable_const _).add (((integrable_finsetSum Finset.univ fun j _ ↦
      h_eval_int j).const_mul _).const_mul _)
  have hAsq_val : ∫ xvec, A_sq xvec ∂πμ₀ = 2 * p ^ 2 + 4 * M₂_act := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_eval_val : ∀ j : Fin n, ∫ xvec, ‖xvec j‖ ^ 2 ∂πμ₀ = M₂_act := fun j ↦ by
      have hmap_j : πμ₀.map (fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec j) = μ₀ :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ₀) j).map_eq
      have him := integral_map (μ := πμ₀)
        (φ := fun xvec : Fin n → EuclideanSpace ℝ (Fin 2) ↦ xvec j)
        (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
        (measurable_pi_apply j).aemeasurable (by rw [hmap_j]; exact hsq_int.aestronglyMeasurable)
      rw [← him, hmap_j]
    have hsum_int : ∫ xvec, ∑ j : Fin n, ‖xvec j‖ ^ 2 ∂πμ₀ = (n : ℝ) * M₂_act := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ h_eval_int j]; simp [h_eval_val]
    dsimp only [A_sq]
    rw [integral_add (integrable_const _) (((integrable_finsetSum Finset.univ fun j _ ↦
      h_eval_int j).const_mul _).const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hsum_int]
    field_simp [hn_pos.ne']
  have h_comp_final : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ t, |φ t| ≤ 1) →
      (∀ s t, |φ s - φ t| ≤ |s - t|) →
      √(n : ℝ) * ∫ xvec, empiricalSupDiscrepancy μ₀ (Set.range (fun q : ℚ ↦ trigFeat φ δ q))
        xvec ∂πμ₀ ≤ C / 2 := by
    intro φ hcont hbdd hlip
    have hsymm := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) μ₀
      (Set.countable_range (fun q : ℚ ↦ trigFeat φ δ q))
      (by rintro _ ⟨q, rfl⟩; exact trigFeat_measurable hcont δ q)
      zero_le_one (by rintro _ ⟨q, rfl⟩ a; exact trigFeat_abs_le hbdd hδ.le q a)
    rw [absPopulationRademacherComplexity_def] at hsymm
    have hint_rad := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin n) μ₀
      (Set.countable_range (fun q : ℚ ↦ trigFeat φ δ q))
      (by rintro _ ⟨q, rfl⟩; exact trigFeat_measurable hcont δ q)
      zero_le_one (by rintro _ ⟨q, rfl⟩ a; exact trigFeat_abs_le hbdd hδ.le q a)
    have hrhs_int : Integrable (fun xvec ↦
        (12 / √(n : ℝ)) * (2 * (17 + 8 * A_sq xvec) + (√p + 1) * 2 / (1 - β))) πμ₀ :=
      (((integrable_const _).add (hAsq_int.const_mul _)).const_mul _ |>.add
        (integrable_const _)).const_mul _
    have hrad : ∫ xvec, absEmpiricalRademacherComplexity
        (Set.range (fun q : ℚ ↦ trigFeat φ δ q)) xvec ∂πμ₀ ≤
        (12 / √(n : ℝ)) * (2 * (17 + 8 * (2 * p ^ 2 + 4 * M₂)) + (√p + 1) * 2 / (1 - β)) := by
      have h_eq_act : ∫ xvec, absEmpiricalRademacherComplexity
            (Set.range (fun q : ℚ ↦ trigFeat φ δ q)) xvec ∂πμ₀ ≤
          (12 / √(n : ℝ)) * (2 * (17 + 8 * (2 * p ^ 2 + 4 * M₂_act)) +
            (√p + 1) * 2 / (1 - β)) := by
        refine (integral_mono hint_rad hrhs_int fun xvec ↦
          absEmpiricalRademacherComplexity_trigClass_le hn xvec hbdd hlip hδ).trans_eq ?_
        have h2_int : Integrable (fun a ↦ 2 * (17 + 8 * A_sq a)) πμ₀ :=
          ((integrable_const (17 : ℝ) (μ := πμ₀)).add (hAsq_int.const_mul 8)).const_mul 2
        have h8_int : Integrable (fun a ↦ 8 * A_sq a) πμ₀ := hAsq_int.const_mul 8
        rw [integral_const_mul,
          integral_add h2_int (integrable_const ((√p + 1) * 2 / (1 - β)) (μ := πμ₀)),
          integral_const_mul, integral_add (integrable_const (17 : ℝ) (μ := πμ₀)) h8_int,
          integral_const, probReal_univ, one_smul, integral_const_mul, hAsq_val, integral_const,
          probReal_univ, one_smul]
      refine h_eq_act.trans ?_
      have hM_le : M₂_act ≤ M₂ := hM₂_le
      gcongr
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hcancel : √(n : ℝ) * (2 * (12 / √(n : ℝ))) = 24 := by field_simp [hsqrt_ne]; norm_num
    calc √(n : ℝ) * ∫ xvec, empiricalSupDiscrepancy μ₀ (Set.range (fun q : ℚ ↦ trigFeat φ δ q))
          xvec ∂πμ₀
        ≤ √(n : ℝ) * (2 * ((12 / √(n : ℝ)) *
            (2 * (17 + 8 * (2 * p ^ 2 + 4 * M₂)) + (√p + 1) * 2 / (1 - β)))) :=
          mul_le_mul_of_nonneg_left (hsymm.trans (mul_le_mul_of_nonneg_left hrad (by norm_num)))
            (Real.sqrt_nonneg _)
      _ = (√(n : ℝ) * (2 * (12 / √(n : ℝ)))) *
            (2 * (17 + 8 * (2 * p ^ 2 + 4 * M₂)) + (√p + 1) * 2 / (1 - β)) := by ring
      _ = C / 2 := by rw [hcancel]; dsimp only [C]; ring
  have hCos_int := integrable_empiricalSupDiscrepancy_of_bdd (κ := Fin n) μ₀
    (Set.countable_range (fun q : ℚ ↦ trigFeat Real.cos δ q))
    (by rintro _ ⟨q, rfl⟩; exact trigFeat_measurable Real.continuous_cos δ q)
    zero_le_one (by rintro _ ⟨q, rfl⟩ a; exact trigFeat_abs_le Real.abs_cos_le_one hδ.le q a)
  have hSin_int := integrable_empiricalSupDiscrepancy_of_bdd (κ := Fin n) μ₀
    (Set.countable_range (fun q : ℚ ↦ trigFeat Real.sin δ q))
    (by rintro _ ⟨q, rfl⟩; exact trigFeat_measurable Real.continuous_sin δ q)
    zero_le_one (by rintro _ ⟨q, rfl⟩ a; exact trigFeat_abs_le Real.abs_sin_le_one hδ.le q a)
  have hmono_int : ∫ xvec, W xvec ∂πμ₀ ≤
      √(n : ℝ) * ∫ xvec, empiricalSupDiscrepancy μ₀ (Set.range (fun q : ℚ ↦ trigFeat Real.cos δ q))
        xvec ∂πμ₀ +
      √(n : ℝ) * ∫ xvec, empiricalSupDiscrepancy μ₀ (Set.range (fun q : ℚ ↦ trigFeat Real.sin δ q))
        xvec ∂πμ₀ := by
    have hadd := integral_add (hCos_int.const_mul √(n : ℝ)) (hSin_int.const_mul √(n : ℝ))
    refine (integral_mono hW_int ((hCos_int.const_mul _).add (hSin_int.const_mul _))
      fun xvec ↦ weightedDiagSupNorm_normalizedEmpiricalCharFun_le hn xvec μ₀ hδ).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [hadd, integral_const_mul, integral_const_mul]
  linarith [h_comp_final Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le,
    h_comp_final Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le]

/-- Uniform expectation bound for the weighted empirical characteristic process on the diagonal
for every finite i.i.d. sample `Y : Fin n → Ω → ℝ²` (`1 ≤ n`) with `(2 + γ)`-moment under `μ₀`. -/
theorem thm_ecf_bound {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        ∫ ω, weightedDiagSupNorm δ (normalizedEmpiricalCharFun (fun j ↦ Y j ω) (charFun μ₀)) ∂μ ≤
          C := by
  have hsq_int := integrable_norm_sq_of_integrable_rpow_two_add hγ hInt
  obtain ⟨C, hC_pos, hbd⟩ := thm_ecf_bound_of_moment_le
    (integral_nonneg fun _ ↦ sq_nonneg _) hδ
  exact ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    hbd hsq_int le_rfl hn hY_indep hY_law⟩

/-- Uniform bound on the expected weighted empirical characteristic supremum on the diagonal
for an i.i.d. sequence `(X_t)_{t ∈ ℕ}` with finite `(2 + γ)`-moment under `μ₀` (`\label{ecf}`). -/
theorem thm_ecf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ : ℝ} (hδ : 0 < δ) {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hX_indep : iIndepFun X μ)
    (hX_law : ∀ t, HasLaw (X t) μ₀ μ) :
    BddAbove (Set.range fun n : ℕ+ ↦
      ∫ ω, weightedDiagSupNorm δ
        (normalizedEmpiricalCharFun (fun j : Fin n ↦ X j.val ω) (charFun μ₀)) ∂μ) ∧
      ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ∫ ω, weightedDiagSupNorm δ
          (normalizedEmpiricalCharFun (fun j : Fin n ↦ X j.val ω) (charFun μ₀)) ∂μ ≤ C := by
  obtain ⟨C, hC_pos, hbound⟩ := thm_ecf_bound hγ hInt hδ
  have hall : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, weightedDiagSupNorm δ
        (normalizedEmpiricalCharFun (fun j : Fin n ↦ X j.val ω) (charFun μ₀)) ∂μ ≤ C :=
    fun n hn ↦ hbound hn (hX_indep.precomp Fin.val_injective) (fun j ↦ hX_law j.val)
  exact ⟨⟨C, by rintro _ ⟨n, rfl⟩; exact hall n.val n.pos⟩, C, hC_pos, hall⟩

end Papers.arxiv_2011_12697
