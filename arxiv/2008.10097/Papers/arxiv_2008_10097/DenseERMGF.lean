module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.DenseERConditioning

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dense Erdős–Rényi Lambert `W` Bounds and Truncated Binomial MGF

This module formalizes the Lambert `W` fluctuation analysis (`lmm:flucuation_W_function`) and the
truncated binomial moment-generating function optimization used in the fixed-point region of
Appendix A.3 of *Testing Correlation of Unlabeled Random Graphs* (Wu,
Xu, Yu, `arXiv:2008.10097`):

1. **Lambert `W` fluctuation bounds (`lmm:flucuation_W_function`)**: universal bounds
   `1 ≤ exp (1 + W ((γ - 1) / e)) ≤ exp (√(2 γ))` (`γ ≥ 0`), large-`γ` bound
   `exp (1 + W ((γ - 1) / e)) ≤ 4 γ / log γ` (`γ ≥ 100`), and asymptotic regimes `γ → 0` and
   `γ → ∞`.
2. **Exact `erEdgeLR` factorization and truncated binomial MGF**: factorization
   `erEdgeLR_sq_eq_eta`, truncated binomial MGF bound `erSubOverlapCount_truncated_mgf_le`,
   and fixed-point truncated integral bound `erDenseFixedPointIntegral_le`.

## Source correspondence

Source file: `main.tex`:
-  (`main.tex:9006-9049`):
  `lambertW_div_exp_ge_neg_one`, `one_le_exp_one_add_lambertW_div_exp`,
  `choose_two_mul_p_sq_le_erDenseZeta`, `lambertW_div_exp_le_neg_one_add_sqrt`,
  `exp_one_add_lambertW_div_exp_le_exp_sqrt`, `exp_one_add_lambertW_div_exp_eq_div`,
  `exp_one_add_lambertW_div_exp_le_log_sub`, `exp_one_add_lambertW_div_exp_le_four_mul_div_log`,
  `tendsto_exp_one_add_lambertW_div_exp_one`,
  `tendsto_exp_one_add_lambertW_div_exp_div_gamma_log`.
-  and `main.tex:9153-9220`:
  `erEdgeLR_sq_eq_eta`, `erSubOverlapCount_truncated_mgf_le`, `erDenseFixedPointIntegral_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Lambert `W` Bounds and Fluctuation Regimes (`lmm:flucuation_W_function`) -/

section LambertWBounds

private lemma arg_ge_neg_exp_neg_one {γ : ℝ} (hγ : 0 ≤ γ) :
    -Real.exp (-1) ≤ (γ - 1) / Real.exp 1 := by
  rw [show -Real.exp (-1) = (-1) * Real.exp (-1) by ring, div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem lambertW_div_exp_ge_neg_one {γ : ℝ} (hγ : 0 ≤ γ) :
    -1 ≤ Real.lambertW ((γ - 1) / Real.exp 1) :=
  Real.lambertW_ge_neg_one (arg_ge_neg_exp_neg_one hγ)

theorem one_le_exp_one_add_lambertW_div_exp {γ : ℝ} (hγ : 0 ≤ γ) :
    1 ≤ Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) :=
  Real.one_le_exp (by linarith [lambertW_div_exp_ge_neg_one hγ])

theorem choose_two_mul_p_sq_le_erDenseZeta {p s : ℝ} (hp : 0 ≤ p) (n k : ℕ) (hk : 2 ≤ k)
    (hkn : k ≤ n) :
    (k.choose 2 : ℝ) * p * s ^ 2 ≤ erDenseZeta p s n k := by
  rw [erDenseZeta_def]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_exp_one_add_lambertW_div_exp (erDenseGamma_nonneg hp hk hkn))

/-- Universal upper bound `W_0((γ - 1) / e) ≤ -1 + √(2 γ)` for all `γ ≥ 0`. -/
theorem lambertW_div_exp_le_neg_one_add_sqrt {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.lambertW ((γ - 1) / Real.exp 1) ≤ -1 + √(2 * γ) := by
  set u : ℝ := √(2 * γ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : γ = u ^ 2 / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  rw [Real.lambertW_le_iff (arg_ge_neg_exp_neg_one hγ) (by linarith)]
  let f : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp x - x ^ 2 / 2 + 1
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop) (by fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hd : HasDerivAt f (x * (Real.exp x - 1)) x :=
        ((((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).sub
          (((hasDerivAt_id x).pow 2).div_const 2) |>.add_const 1).congr_deriv
          (by simp only [id_eq]; ring)
      rw [hd.deriv]; exact mul_nonneg hx0 (sub_nonneg.mpr (Real.one_le_exp hx0))
  have hf0 : f 0 ≤ f u := hmono self_mem_Ici hu hu
  simp only [f, Real.exp_zero] at hf0
  rw [div_le_iff₀ (Real.exp_pos 1)]
  calc γ - 1 = u ^ 2 / 2 - 1 := by rw [hu2]
    _ ≤ (u - 1) * Real.exp u := by linarith
    _ = (-1 + u) * Real.exp (-1 + u) * Real.exp 1 := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Universal upper bound `exp (1 + W_0((γ - 1) / e)) ≤ exp (√(2 γ))` for all `γ ≥ 0`. -/
theorem exp_one_add_lambertW_div_exp_le_exp_sqrt {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) ≤ Real.exp (√(2 * γ)) :=
  Real.exp_le_exp.mpr (by linarith [lambertW_div_exp_le_neg_one_add_sqrt hγ])

theorem exp_one_add_lambertW_div_exp_eq_div {γ : ℝ} (hγ : 1 < γ) :
    Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) =
      (γ - 1) / Real.lambertW ((γ - 1) / Real.exp 1) := by
  have hx : 0 < (γ - 1) / Real.exp 1 := div_pos (sub_pos.mpr hγ) (Real.exp_pos 1)
  have hW : Real.lambertW ((γ - 1) / Real.exp 1) ≠ 0 := (Real.lambertW_pos hx).ne'
  rw [Real.exp_add, Real.exp_lambertW (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) hx.le) hW]
  field_simp [(Real.exp_pos 1).ne', hW]

theorem exp_one_add_lambertW_div_exp_le_log_sub {γ : ℝ} (hγ : 1 + Real.exp 2 ≤ γ) :
    Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) ≤
      (γ - 1) / (Real.log ((γ - 1) / Real.exp 1) -
        Real.log (Real.log ((γ - 1) / Real.exp 1))) := by
  have hx_ge : Real.exp 1 ≤ (γ - 1) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]; norm_num; linarith
  have hlog_ge : 1 ≤ Real.log ((γ - 1) / Real.exp 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_ge
  have hlog_sub_pos : 0 < Real.log ((γ - 1) / Real.exp 1) -
      Real.log (Real.log ((γ - 1) / Real.exp 1)) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log ((γ - 1) / Real.exp 1))]
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  rw [exp_one_add_lambertW_div_exp_eq_div (by linarith)]
  exact div_le_div_of_nonneg_left (by linarith) hlog_sub_pos
    (Real.log_sub_log_log_le_lambertW hx_ge)

theorem exp_one_add_lambertW_div_exp_le_four_mul_div_log {γ : ℝ} (hγ : 100 ≤ γ) :
    Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) ≤ 4 * γ / Real.log γ := by
  have he_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4_lt : Real.exp 4 ≤ 100 := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le he3.le 4]
  have hlogγ_ge4 : 4 ≤ Real.log γ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4_lt.trans hγ)
  have hx_ge_div : γ / Real.exp 2 ≤ (γ - 1) / Real.exp 1 := by
    have h2e : 2 * Real.exp 1 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hx1 : γ / (2 * Real.exp 1) ≤ (γ - 1) / Real.exp 1 := by
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; nlinarith [Real.exp_pos 1]
    exact (div_le_div_of_nonneg_left (by linarith) (by positivity) h2e).trans hx1
  have hx_ge_e1 : Real.exp 1 ≤ (γ - 1) / Real.exp 1 := by
    have : Real.exp 2 ≤ γ / Real.exp 2 := by
      rw [le_div_iff₀ (Real.exp_pos 2), ← Real.exp_add]; norm_num; linarith
    exact ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans this).trans hx_ge_div
  have hlogx_ge : (1 / 2 : ℝ) * Real.log γ ≤ Real.log ((γ - 1) / Real.exp 1) := by
    have h1 := Real.log_le_log (div_pos (by linarith) (Real.exp_pos 2)) hx_ge_div
    rw [Real.log_div (by linarith) (Real.exp_ne_zero 2), Real.log_exp] at h1; linarith
  have hlogx_pos : 0 < Real.log ((γ - 1) / Real.exp 1) := by linarith
  have h3 : Real.log (Real.log ((γ - 1) / Real.exp 1)) ≤
      Real.log ((γ - 1) / Real.exp 1) / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlogx_pos (Real.exp_pos 1))
    rw [Real.log_div hlogx_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at h; linarith
  have he_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 :=
    (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  have h3' : Real.log ((γ - 1) / Real.exp 1) / Real.exp 1 ≤
      (1 / 2 : ℝ) * Real.log ((γ - 1) / Real.exp 1) := by
    rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right he_inv hlogx_pos.le
  have hW_lb : (1 / 4 : ℝ) * Real.log γ ≤ Real.lambertW ((γ - 1) / Real.exp 1) := by
    linarith [Real.log_sub_log_log_le_lambertW hx_ge_e1]
  rw [exp_one_add_lambertW_div_exp_eq_div (by linarith)]
  refine (div_le_div_of_nonneg_right (by linarith : γ - 1 ≤ γ) (by linarith)).trans ?_
  exact (div_le_div_of_nonneg_left (by linarith) (by positivity) hW_lb).trans_eq (by ring)

/-- Small-`γ` limit in Lemma `lmm:flucuation_W_function`: if `γ → 0⁺`, then
`exp (1 + W_0((γ - 1) / e)) → 1`. -/
theorem tendsto_exp_one_add_lambertW_div_exp_one {γ : ℕ → ℝ}
    (hγ0 : ∀ᶠ n in atTop, 0 ≤ γ n) (hγ_lim : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.exp (1 + Real.lambertW ((γ n - 1) / Real.exp 1))) atTop (𝓝 1) := by
  have hup : Tendsto (fun n ↦ Real.exp (√(2 * γ n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa using (hγ_lim.const_mul 2).sqrt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hγ0.mono fun _ h ↦ one_le_exp_one_add_lambertW_div_exp h)
    (hγ0.mono fun _ h ↦ exp_one_add_lambertW_div_exp_le_exp_sqrt h)

/-- Large-`γ` asymptotic in Lemma `lmm:flucuation_W_function`:
`exp (1 + W_0((γ - 1) / e)) / (γ / log γ) → 1` as `γ → ∞`. -/
theorem tendsto_exp_one_add_lambertW_div_exp_div_gamma_log :
    Tendsto (fun γ : ℝ ↦ Real.exp (1 + Real.lambertW ((γ - 1) / Real.exp 1)) / (γ / Real.log γ))
      atTop (𝓝 1) := by
  have hx_top : Tendsto (fun γ : ℝ ↦ (γ - 1) / Real.exp 1) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const (Real.exp_pos 1)
  have hW_div := Real.tendsto_lambertW_div_log_atTop.comp hx_top
  have h1_sub : Tendsto (fun γ : ℝ ↦ (1 : ℝ) - 1 / γ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hsub : Tendsto (fun γ : ℝ ↦ (γ - 1) / γ) atTop (𝓝 1) :=
    h1_sub.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun γ hγ ↦ by
      field_simp [(zero_lt_one.trans hγ).ne'])
  have hlog_ratio : Tendsto (fun γ : ℝ ↦ Real.log ((γ - 1) / Real.exp 1) / Real.log γ)
      atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun γ : ℝ ↦ Real.log (1 - 1 / γ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1_sub
    have hinv := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have h1 : Tendsto (fun γ : ℝ ↦ 1 + Real.log (1 - 1 / γ) / Real.log γ - 1 / Real.log γ)
        atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog1.mul hinv)).sub hinv
    refine h1.congr' ((eventually_gt_atTop (2 : ℝ)).mono fun γ hγ ↦ ?_)
    have hγ0 : 0 < γ := by linarith
    have hγ1 : 0 < γ - 1 := by linarith
    have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only
    rw [show 1 - 1 / γ = (γ - 1) / γ by field_simp [hγ0.ne'],
      Real.log_div hγ1.ne' (Real.exp_ne_zero 1), Real.log_exp, Real.log_div hγ1.ne' hγ0.ne']
    field_simp [hlog_ne]; ring
  have hdiv := hsub.div (hW_div.mul hlog_ratio) (by norm_num)
  rw [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 + Real.exp 1)] with γ hγ
  have hγ1 : 1 < γ := by linarith [Real.exp_pos 1]
  have hx_gt1 : 1 < (γ - 1) / Real.exp 1 := by rw [one_lt_div (Real.exp_pos 1)]; linarith
  have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_pos (by linarith [Real.exp_pos 1])).ne'
  have hlogx_ne : Real.log ((γ - 1) / Real.exp 1) ≠ 0 := (Real.log_pos hx_gt1).ne'
  have hW_ne : Real.lambertW ((γ - 1) / Real.exp 1) ≠ 0 :=
    (Real.lambertW_pos (zero_lt_one.trans hx_gt1)).ne'
  rw [exp_one_add_lambertW_div_exp_eq_div hγ1]
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp [(zero_lt_one.trans hγ1).ne', hlogγ_ne, hlogx_ne, hW_ne]

end LambertWBounds

/-! ### 2. Exact `erEdgeLR` Factorization and Truncated Binomial MGF (`main.tex:8830, 9153-9220`) -/

section TruncatedMGF

/-- Exact factorization of `erEdgeLR p s a b ^ 2`. -/
theorem erEdgeLR_sq_eq_eta {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) (a b : Bool) :
    let η := (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
    let u := ((s : ℝ) * (1 - η) / ((1 - (s : ℝ)) * η)) ^ 2
    erEdgeLR p s a b ^ 2 =
      ((1 - η) / (1 - (p : ℝ) * (s : ℝ))) ^ 2 *
        ((1 - (s : ℝ)) / (1 - η)) ^ (2 * ((if a then 1 else 0) + (if b then 1 else 0))) *
        u ^ (if a && b then 1 else 0) := by
  intro η u
  have h1ps : 1 - (p : ℝ) * (s : ℝ) ≠ 0 := by nlinarith
  have h1sp : 1 - (s : ℝ) * (p : ℝ) ≠ 0 := by rw [mul_comm]; exact h1ps
  have h1s : 1 - (s : ℝ) ≠ 0 := by linarith
  set P00 : ℝ := 1 - 2 * (p : ℝ) * (s : ℝ) + (p : ℝ) * (s : ℝ) ^ 2
  have hP00_pos : 0 < P00 := by
    have h : P00 = (1 - (p : ℝ)) + (p : ℝ) * (1 - (s : ℝ)) ^ 2 := by dsimp [P00]; ring
    rw [h]; have := sub_pos.mpr hp1; positivity
  have h1η_eq : 1 - η = P00 / (1 - (p : ℝ) * (s : ℝ)) := by
    dsimp [η, P00]; field_simp [h1ps]; ring
  have hu_base : (s : ℝ) * (1 - η) / ((1 - (s : ℝ)) * η) =
      P00 / ((p : ℝ) * (1 - (s : ℝ)) ^ 2) := by
    rw [h1η_eq]; dsimp [η]; field_simp [hp0.ne', hs0.ne', h1ps, h1sp, h1s]
  have hu_eq : u = (P00 / ((p : ℝ) * (1 - (s : ℝ)) ^ 2)) ^ 2 := by dsimp [u]; rw [hu_base]
  rw [h1η_eq, hu_eq]
  cases a <;> cases b <;> rw [erEdgeLR_def] <;>
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero, Bool.false_and,
      Bool.and_false, Bool.and_self, pow_zero, pow_one, mul_one]
  · change (P00 / (1 - (p : ℝ) * (s : ℝ)) ^ 2) ^ 2 = _
    field_simp [h1ps]; ring
  · field_simp [h1ps, hP00_pos.ne']
  · field_simp [h1ps, hP00_pos.ne']
  · simp only [div_pow]; field_simp [hp0.ne', h1ps, h1s, hP00_pos.ne']; ring

/-- Truncated binomial MGF upper bound (`main.tex:9177-9183`): for any `1 ≤ y ≤ u` and `ζ : ℝ`,
`E_Q[u ^ X * 1_{X ≤ ζ}] ≤ (u / y) ^ ζ * (1 + p^2 * s^2 * (y - 1)) ^ m`. -/
theorem erSubOverlapCount_truncated_mgf_le {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (S : Finset V) {u y ζ : ℝ} (hy1 : 1 ≤ y) (hyu : y ≤ u) :
    ∫ q, u ^ (erSubOverlapCount S 1 q.1 q.2) *
        (if (erSubOverlapCount S 1 q.1 q.2 : ℝ) ≤ ζ then (1 : ℝ) else 0) ∂(erNullMeasure V p s) ≤
      (u / y) ^ ζ * (1 + (p : ℝ) ^ 2 * (s : ℝ) ^ 2 * (y - 1)) ^ ((#S).choose 2) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have huy_ge1 : 1 ≤ u / y := (one_le_div hy_pos).mpr hyu
  have hpt : ∀ q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool),
      u ^ (erSubOverlapCount S 1 q.1 q.2) *
        (if (erSubOverlapCount S 1 q.1 q.2 : ℝ) ≤ ζ then (1 : ℝ) else 0) ≤
      (u / y) ^ ζ * y ^ (erSubOverlapCount S 1 q.1 q.2) := fun q ↦ by
    split_ifs with hq
    · rw [mul_one, ← Real.rpow_natCast u, ← Real.rpow_natCast y]
      calc u ^ (erSubOverlapCount S 1 q.1 q.2 : ℝ)
          = ((u / y) * y) ^ (erSubOverlapCount S 1 q.1 q.2 : ℝ) := by field_simp [hy_pos.ne']
        _ = (u / y) ^ (erSubOverlapCount S 1 q.1 q.2 : ℝ) *
              y ^ (erSubOverlapCount S 1 q.1 q.2 : ℝ) := Real.mul_rpow (by positivity) hy_pos.le
        _ ≤ (u / y) ^ ζ * y ^ (erSubOverlapCount S 1 q.1 q.2 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le huy_ge1 hq) (by positivity)
    · rw [mul_zero]; positivity
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
  rw [integral_const_mul]; congr 1
  set r := unitIntervalMul (unitIntervalMul p s) (unitIntervalMul p s)
  have hr_coe : (r : ℝ) = (p : ℝ) ^ 2 * (s : ℝ) ^ 2 := by simp only [r, coe_unitIntervalMul]; ring
  have hlaw := hasLaw_erSubOverlapCount_null (V := V) p s S
  have hcast_law : HasLaw (fun q ↦ (erSubOverlapCount S 1 q.1 q.2 : ℝ))
      Bin(ℝ, (#S).choose 2, r) (erNullMeasure V p s) :=
    ⟨(measurable_of_finite _).aemeasurable, by
      rw [← hlaw.map_eq, Measure.map_map (measurable_of_countable _) (measurable_of_finite _)]; rfl⟩
  rw [show (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
      y ^ (erSubOverlapCount S 1 q.1 q.2)) =
      fun q ↦ Real.exp (Real.log y * (erSubOverlapCount S 1 q.1 q.2 : ℝ)) from funext fun q ↦ by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hy_pos]]
  change mgf (fun q ↦ (erSubOverlapCount S 1 q.1 q.2 : ℝ)) (erNullMeasure V p s) (Real.log y) = _
  rw [mgf_of_hasLaw_map_cast_binomial hcast_law (Real.log y), Real.exp_log hy_pos, hr_coe]
  congr 1; ring

private lemma erEta_bounds {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    let η := p * s * (1 - s) / (1 - p * s)
    let u := (s * (1 - η) / ((1 - s) * η)) ^ 2
    0 < 1 - p * s ∧ 0 < 1 - η ∧ 0 < u ∧ 0 < 1 - p ^ 2 * s ^ 2 ∧
    (1 - η) / (1 - p * s) = 1 + p * s ^ 2 * (1 - p) * ((1 - p * s)⁻¹ ^ 2) ∧
    (1 - s) / (1 - η) ≤ Real.exp (-(s * (1 - p))) ∧
    Real.log (u * p ^ 2) ≤ 4 * s / (1 - s) := by
  intro η u
  have h1ps : 0 < 1 - p * s := by nlinarith
  have h1sp : 1 - s * p ≠ 0 := by rw [mul_comm]; exact h1ps.ne'
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set P00 : ℝ := 1 - 2 * p * s + p * s ^ 2
  have hP00_pos : 0 < P00 := by
    rw [show P00 = (1 - p) + p * (1 - s) ^ 2 by dsimp [P00]; ring]; positivity
  have hP00_le1 : P00 ≤ 1 := by
    dsimp [P00]
    nlinarith [mul_nonneg hp0.le (mul_nonneg hs0.le (sub_nonneg.mpr (by linarith : s ≤ 2)))]
  have h1η_eq : 1 - η = P00 / (1 - p * s) := by dsimp [η, P00]; field_simp [h1ps.ne']; ring
  have h1η : 0 < 1 - η := h1η_eq ▸ div_pos hP00_pos h1ps
  have hu_base : s * (1 - η) / ((1 - s) * η) = P00 / (p * (1 - s) ^ 2) := by
    rw [h1η_eq]; dsimp [η]; field_simp [hp0.ne', hs0.ne', h1ps.ne', h1sp, h1s.ne']
  have hu_eq : u = (P00 / (p * (1 - s) ^ 2)) ^ 2 := by dsimp [u]; rw [hu_base]
  refine ⟨h1ps, h1η, by positivity, by nlinarith, ?_, ?_, ?_⟩
  · dsimp [η]; field_simp [h1ps.ne']; ring
  · have h1sub : (1 - s) / (1 - η) = 1 - s * (1 - p) / P00 := by
      rw [h1η_eq, div_div_eq_mul_div, one_sub_div hP00_pos.ne']; congr 1; dsimp [P00]; ring
    have hle : 1 - s * (1 - p) / P00 ≤ 1 - s * (1 - p) := by
      linarith [le_div_self (by positivity : 0 ≤ s * (1 - p)) hP00_pos hP00_le1]
    exact (h1sub ▸ hle).trans (by linarith [Real.add_one_le_exp (-(s * (1 - p)))])
  · have hup2_ub : u * p ^ 2 ≤ ((1 - s)⁻¹) ^ 4 := by
      rw [hu_eq, div_pow, mul_pow, ← pow_mul]
      have hdiv : P00 ^ 2 / (p ^ 2 * (1 - s) ^ 4) * p ^ 2 = P00 ^ 2 / (1 - s) ^ 4 := by
        field_simp [hp0.ne', h1s.ne']
      rw [hdiv, inv_pow, ← one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hP00_pos.le hP00_le1) (by positivity)
    have h1 := Real.log_le_log (by rw [hu_eq]; positivity) hup2_ub
    rw [Real.log_pow, Real.log_inv] at h1; push_cast at h1
    have h2 := Real.one_sub_inv_le_log_of_pos h1s
    have h3 : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp [h1s.ne']; ring
    have h3' : 4 * ((1 - s)⁻¹ - 1) = 4 * s / (1 - s) := by rw [h3, mul_div_assoc]
    linarith [h1, h2, h3']

private lemma erEntropy_le {m ζ : ℝ} (hm : 0 < m) (hζ : 0 < ζ) (hζm : ζ < m) :
    m * Real.log (m / (m - ζ)) + ζ * Real.log ((m - ζ) / ζ) ≤
      ζ * Real.log (Real.exp 1 * m / ζ) := by
  have hmζ : 0 < m - ζ := sub_pos.mpr hζm
  have h3 : (m - ζ) * Real.log (m / (m - ζ)) ≤ ζ := by
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hmζ hm)
    rw [inv_div] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hmζ.le
    rw [show (1 - m / (m - ζ)) * (m - ζ) = -ζ by field_simp [hmζ.ne']; ring,
      show Real.log ((m - ζ) / m) = -Real.log (m / (m - ζ)) by
        rw [← Real.log_inv, inv_div]] at h5
    linarith
  rw [Real.log_div hm.ne' hmζ.ne', Real.log_div hmζ.ne' hζ.ne',
    Real.log_div (by positivity) hζ.ne', Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have h3' : m * (Real.log m - Real.log (m - ζ)) + ζ * (Real.log (m - ζ) - Real.log ζ) =
      (m - ζ) * (Real.log m - Real.log (m - ζ)) + ζ * (Real.log m - Real.log ζ) := by ring
  rw [h3', ← Real.log_div hm.ne' hmζ.ne']; linarith

/-- Fixed-point truncated second-moment bound (`main.tex:9154-9214`, non-asymptotic). -/
theorem erDenseFixedPointIntegral_le {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) {S : Finset V} (hS2 : 2 ≤ #S)
    (hζ_lt : erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) < ((#S).choose 2 : ℝ))
    (hystar_ge : ((#S).choose 2 : ℝ) * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤
      erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S))
    (hystar_le : let η := (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
      let u := ((s : ℝ) * (1 - η) / ((1 - (s : ℝ)) * η)) ^ 2
      erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S) * (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
        u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 *
          (((#S).choose 2 : ℝ) - erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S))) :
    let m : ℝ := ((#S).choose 2 : ℝ)
    let ζ : ℝ := erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)
    let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
      Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ)))
    ∫ q, (∏ e ∈ erSubEdges S, erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
        ({q | (q, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s S}.indicator
          (fun _ ↦ (1 : ℝ)) q) ∂(erNullMeasure V p s) ≤
      Real.exp (-(m * (p : ℝ) * (s : ℝ) ^ 2 * (2 - (p : ℝ)))
        + 2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
            ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1)
        + 4 * (s : ℝ) * (1 - (p : ℝ)) * t
        + ζ * Real.log (Real.exp 1 * m * (s : ℝ) ^ 2 / ζ)
        + ζ * ((p : ℝ) ^ 2 * (s : ℝ) ^ 2 + 4 * (s : ℝ) / (1 - (s : ℝ)))) := by
  intro m ζ t; classical
  set η : ℝ := (p : ℝ) * (s : ℝ) * (1 - (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ))
  set u : ℝ := ((s : ℝ) * (1 - η) / ((1 - (s : ℝ)) * η)) ^ 2
  obtain ⟨h1ps, h1η, hu_pos, h1p2s2, hbase, hfactor2_base, hlog_up2⟩ :=
    erEta_bounds hp0 hp1 hs0 hs1
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.choose_pos hS2)
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hystar_ge
  have hmζ_pos : 0 < m - ζ := sub_pos.mpr hζ_lt
  set y : ℝ := ζ * (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) / ((p : ℝ) ^ 2 * (s : ℝ) ^ 2 * (m - ζ))
  have hy1 : 1 ≤ y := (one_le_div (by positivity)).mpr (by nlinarith)
  have hyu : y ≤ u := (div_le_iff₀ (by positivity)).mpr (by linarith [hystar_le])
  have hfactor1 : ((1 - η) / (1 - (p : ℝ) * (s : ℝ))) ^ (2 * (#S).choose 2) ≤
      Real.exp (2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
        ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2)) := by
    have hbase_le : (1 - η) / (1 - (p : ℝ) * (s : ℝ)) ≤
        Real.exp ((p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) * ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2)) := by
      rw [hbase, add_comm]; exact Real.add_one_le_exp _
    have hpow := pow_le_pow_left₀ (div_nonneg h1η.le h1ps.le) hbase_le (2 * (#S).choose 2)
    exact hpow.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hpt : ∀ q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool),
      (∏ e ∈ erSubEdges S, erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
          ({r | (r, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s S}.indicator
            (fun _ ↦ (1 : ℝ)) q) ≤
        Real.exp (2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
            ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2) -
            4 * (s : ℝ) * (1 - (p : ℝ)) * (m * (p : ℝ) * (s : ℝ) - t)) *
          (u ^ (erSubOverlapCount S 1 q.1 q.2) *
            (if (erSubOverlapCount S 1 q.1 q.2 : ℝ) ≤ ζ then (1 : ℝ) else 0)) := by
    intro q
    by_cases hq : q ∈ {r | (r, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s S}
    · rw [Set.indicator_of_mem hq, mul_one]
      have hq' := mem_erDenseGoodSubsetEvent_iff.mp hq
      simp only [erSubRelabelEdgeCount_one] at hq'
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq'.2.2 hn), mul_one]
      have hprod_eq : ∏ e ∈ erSubEdges S, erEdgeLR p s (q.1 e) (q.2 e) ^ 2 =
          ((1 - η) / (1 - (p : ℝ) * (s : ℝ))) ^ (2 * (#S).choose 2) *
            ((1 - (s : ℝ)) / (1 - η)) ^ (2 * (erSubEdgeCount S q.1 + erSubEdgeCount S q.2)) *
            u ^ (erSubOverlapCount S 1 q.1 q.2) := by
        simp_rw [erEdgeLR_sq_eq_eta hp0 hp1 hs0 hs1]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          card_erSubEdges S, ← pow_mul, mul_comm (2 : ℕ), Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum, erSubEdgeCount_def, erSubEdgeCount_def, erSubOverlapCount_def]
        simp only [graphEdgePerm_one, Equiv.Perm.one_apply]
        dsimp only [η, u]; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
        simp_rw [← Finset.mul_sum]
      have hfactor2 :
          ((1 - (s : ℝ)) / (1 - η)) ^ (2 * (erSubEdgeCount S q.1 + erSubEdgeCount S q.2)) ≤
          Real.exp (-4 * (s : ℝ) * (1 - (p : ℝ)) * (m * (p : ℝ) * (s : ℝ) - t)) := by
        refine (pow_le_pow_left₀ (div_nonneg (sub_pos.mpr hs1).le h1η.le) hfactor2_base _).trans ?_
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hsum_ge : 2 * (m * (p : ℝ) * (s : ℝ) - t) ≤
            (erSubEdgeCount S q.1 : ℝ) + (erSubEdgeCount S q.2 : ℝ) := by linarith [hq'.1, hq'.2.1]
        push_cast
        have hnonneg : 0 ≤ (s : ℝ) * (1 - (p : ℝ)) := mul_nonneg hs0.le (sub_pos.mpr hp1).le
        nlinarith
      rw [hprod_eq, show Real.exp (2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
          ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2) - 4 * (s : ℝ) * (1 - (p : ℝ)) *
          (m * (p : ℝ) * (s : ℝ) - t)) =
        Real.exp (2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) *
          ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2)) *
          Real.exp (-4 * (s : ℝ) * (1 - (p : ℝ)) * (m * (p : ℝ) * (s : ℝ) - t)) by
        rw [← Real.exp_add]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hfactor1 hfactor2 (by positivity) (by positivity)) (by positivity)
    · rw [Set.indicator_of_notMem hq, mul_zero]; positivity
  have hint : _ ≤ Real.exp _ * ((u / y) ^ ζ * (1 + (p : ℝ) ^ 2 * (s : ℝ) ^ 2 * (y - 1)) ^
      ((#S).choose 2)) :=
    (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (erSubOverlapCount_truncated_mgf_le p s S hy1 hyu)
        (Real.exp_pos _).le)
  have hmgf_eq : (u / y) ^ ζ * (1 + (p : ℝ) ^ 2 * (s : ℝ) ^ 2 * (y - 1)) ^ ((#S).choose 2) =
      Real.exp ((m - ζ) * Real.log (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) +
        (m * Real.log (m / (m - ζ)) + ζ * Real.log ((m - ζ) / ζ)) +
        ζ * Real.log (u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2)) := by
    have hbase_y : 1 + (p : ℝ) ^ 2 * (s : ℝ) ^ 2 * (y - 1) =
        m * (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) / (m - ζ) := by
      dsimp [y]; field_simp [hp0.ne', hs0.ne', hmζ_pos.ne']; ring
    have huy : u / y = ((m - ζ) / ζ) *
        ((u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2) / (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2)) := by
      dsimp [y]; field_simp [hp0.ne', hs0.ne', hζ_pos.ne', hmζ_pos.ne', h1p2s2.ne']
    rw [hbase_y, huy, ← Real.rpow_natCast _ ((#S).choose 2),
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; rw [mul_comm _ ζ, mul_comm _ m]
    rw [Real.log_mul (div_pos hmζ_pos hζ_pos).ne' (by positivity),
      Real.log_div (by positivity) h1p2s2.ne', Real.log_div (by positivity) hmζ_pos.ne',
      Real.log_mul hm_pos.ne' h1p2s2.ne', Real.log_div hm_pos.ne' hmζ_pos.ne']
    ring
  have hentropy := erEntropy_le hm_pos hζ_pos hζ_lt
  have hlog1p2s2 : (m - ζ) * Real.log (1 - (p : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
      -(m * (p : ℝ) ^ 2 * (s : ℝ) ^ 2) + ζ * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1p2s2) hmζ_pos.le]
  have hcomb_log : ζ * Real.log (Real.exp 1 * m / ζ) + ζ * Real.log (u * (p : ℝ) ^ 2 * (s : ℝ) ^ 2)
      ≤ ζ * Real.log (Real.exp 1 * m * (s : ℝ) ^ 2 / ζ) + ζ * (4 * (s : ℝ) / (1 - (s : ℝ))) := by
    rw [Real.log_mul (by positivity) (by positivity),
      show Real.log (Real.exp 1 * m * (s : ℝ) ^ 2 / ζ) =
          Real.log (Real.exp 1 * m / ζ) + Real.log ((s : ℝ) ^ 2) by
        rw [Real.log_div (by positivity) hζ_pos.ne', Real.log_div (by positivity) hζ_pos.ne',
          Real.log_mul (by positivity) (by positivity)]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hlog_up2 hζ_pos.le]
  refine hint.trans ?_
  rw [hmgf_eq, ← Real.exp_add, Real.exp_le_exp]
  have halg : 2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) * ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2) -
      4 * (s : ℝ) * (1 - (p : ℝ)) * (m * (p : ℝ) * (s : ℝ) - t) -
      m * (p : ℝ) ^ 2 * (s : ℝ) ^ 2 =
      -(m * (p : ℝ) * (s : ℝ) ^ 2 * (2 - (p : ℝ))) +
        2 * m * (p : ℝ) * (s : ℝ) ^ 2 * (1 - (p : ℝ)) * ((1 - (p : ℝ) * (s : ℝ))⁻¹ ^ 2 - 1) +
        4 * (s : ℝ) * (1 - (p : ℝ)) * t := by ring
  linarith [halg, hentropy, hlog1p2s2, hcomb_log]

end TruncatedMGF

end Papers.arxiv_2008_10097
