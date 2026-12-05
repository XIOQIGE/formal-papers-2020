module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.GeneralizedConvex

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Hermite–Hadamard Inequalities for Generalized Strongly $\eta$-Convex Functions

Formalization of the Hermite–Hadamard refinement, Gamma-ratio upper chain, and
$GSC_\alpha^c([a, b])$ specialization from Section 2 of Zaroni Robles, José E. Sanabria, and
Rainier V. Sánchez C., *On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets*
(`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.hermiteHadamard_genStronglyEtaConvex`: repaired Hermite–Hadamard
  inequality for $\eta$-$GSC_\alpha^c([a, b])$ using the exact Riemann-sum constants
  $A = (3 \Gamma(1 + \alpha))^{-1}$ and $B = (2 \Gamma(1 + \alpha))^{-1}$, yielding coefficients
  `1 / 12`, `1 / 4`, and `1 / 6`.
- `Papers.arxiv_2004_06852.hermiteHadamard_genStronglyEtaConvex_gamma_upper`: upper chain
  (second term $\le$ third term $\le$ fourth term) of the printed Hermite–Hadamard inequality with
  Yang's Gamma ratios $A = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + 3\alpha)}$ and
  $B = \frac{\Gamma(1 + \alpha)}{\Gamma(1 + 2\alpha)}$, holding for all $\alpha \in (0, 1]$.
- `Papers.arxiv_2004_06852.hermiteHadamard_genStronglyConvex_remark`: specialization of the
  Hermite–Hadamard refinement to $GSC_\alpha^c([a, b])$ via $\eta(u, v) = u - v$.

## Source correspondence

- `main.tex` (`arXiv:2004.06852v1`):
  - Section 2, Theorem 2.5 (lines 279–289):
    `hermiteHadamard_genStronglyEtaConvex`, `hermiteHadamard_genStronglyEtaConvex_gamma_upper`
  - Section 2, Remark 2.6 (lines 364–366):
    `hermiteHadamard_genStronglyConvex_remark`

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Counterexamples.lean` regarding the Gamma
constants in the leftmost lower bound of Theorem 2.5.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2004_06852

/-! ### Auxiliary integrals and Gamma ratio inequalities -/

private lemma integral_t_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  simp

private lemma integral_sq_zero_one : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
  simp; norm_num

private lemma integral_t_mul_one_sub_zero_one :
    ∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6 := by
  have hfn : (fun t : ℝ ↦ t * (1 - t)) = (fun t : ℝ ↦ t - t ^ 2) := by
    funext t; ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  rw [hfn, intervalIntegral.integral_sub h1 h2, integral_t_zero_one, integral_sq_zero_one]
  norm_num

/-- Exact Beta integral identity:
`(Γ(1 + α)) ^ 2 / Γ(1 + 2 * α) = (1 + 2 * α) * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α`
for `0 < α`. -/
private lemma gamma_sq_div_gamma_eq_beta {α : ℝ} (hα : 0 < α) :
    (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α) =
      (1 + 2 * α) * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α := by
  have hpC : 0 < ((1 + α : ℝ) : ℂ).re := by simp; linarith
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral hpC hpC
  have hΓ_ne : Complex.Gamma (((1 + α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hdiv : Complex.Gamma ((1 + α : ℝ) : ℂ) * Complex.Gamma ((1 + α : ℝ) : ℂ) /
      Complex.Gamma (((1 + α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ)) =
      Complex.betaIntegral ((1 + α : ℝ) : ℂ) ((1 + α : ℝ) : ℂ) := by
    rw [div_eq_iff hΓ_ne, mul_comm (Complex.betaIntegral _ _)]
    exact hC
  have hre := congrArg Complex.re hdiv
  have hleft : (Complex.Gamma ((1 + α : ℝ) : ℂ) * Complex.Gamma ((1 + α : ℝ) : ℂ) /
      Complex.Gamma (((1 + α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ))).re =
      (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (2 + 2 * α) := by
    have hg1 : Complex.Gamma ((1 + α : ℝ) : ℂ) = (Real.Gamma (1 + α) : ℂ) :=
      Complex.Gamma_ofReal (1 + α)
    have hg2 : Complex.Gamma (((1 + α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ)) =
        (Real.Gamma (2 + 2 * α) : ℂ) := by
      have harg : (((1 + α : ℝ) : ℂ) + ((1 + α : ℝ) : ℂ)) = ((2 + 2 * α : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
      exact Complex.Gamma_ofReal (2 + 2 * α)
    rw [hg1, hg2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, sq]
  have hright : (Complex.betaIntegral ((1 + α : ℝ) : ℂ) ((1 + α : ℝ) : ℂ)).re =
      ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α := by
    rw [Complex.betaIntegral]
    have hexp : (((1 + α : ℝ) : ℂ) - 1) = (α : ℂ) := by push_cast; ring
    have hint_C : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (((1 + α : ℝ) : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((1 + α : ℝ) : ℂ) - 1)) volume 0 1 :=
      Complex.betaIntegral_convergent hpC hpC
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_C]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [Complex.reCLM_apply, hexp]
    have ht0 : 0 ≤ t := ht.1
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcp1 : (t : ℂ) ^ (α : ℂ) = ((t ^ α : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow ht0 α).symm
    have hcp2 : (1 - (t : ℂ)) ^ (α : ℂ) = (((1 - t) ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      simpa using (Complex.ofReal_cpow h1t0 α).symm
    rw [hcp1, hcp2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hleft, hright] at hre
  have hrec : Real.Gamma (2 + 2 * α) = (1 + 2 * α) * Real.Gamma (1 + 2 * α) := by
    have heq : 2 + 2 * α = (1 + 2 * α) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by linarith)]
  rw [hrec] at hre
  calc
    (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α)
      = (1 + 2 * α) * ((Real.Gamma (1 + α)) ^ 2 / ((1 + 2 * α) * Real.Gamma (1 + 2 * α))) := by
        have hpos : 1 + 2 * α ≠ 0 := by linarith
        field_simp [hpos]
    _ = (1 + 2 * α) * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α := by rw [hre]

/-- Exact Gamma ratio inequality `1 / 2 ≤ Γ(1 + α) ^ 2 / Γ(1 + 2 * α)` for all `α ∈ (0, 1]`. -/
private lemma gamma_sq_div_gamma_ge_half {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 / 2 : ℝ) ≤ (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α) := by
  have hint_bound : ∫ t in (0 : ℝ)..1, 4 * t * (1 - t) ≤
      ∫ t in (0 : ℝ)..1, (4 : ℝ) ^ α * (t ^ α * (1 - t) ^ α) := by
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ 4 * t * (1 - t)) volume 0 1 := by
      have : Continuous (fun t : ℝ ↦ 4 * t * (1 - t)) := by fun_prop
      exact this.intervalIntegrable 0 1
    have hint2 :
        IntervalIntegrable (fun t : ℝ ↦ (4 : ℝ) ^ α * (t ^ α * (1 - t) ^ α)) volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (4 : ℝ) ^ α * (t ^ α * (1 - t) ^ α)) (Icc 0 1) := by
        have h1 : ContinuousOn (fun t : ℝ ↦ t ^ α) (Icc 0 1) :=
          (Real.continuous_rpow_const hα0.le).continuousOn
        have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ α) (Icc 0 1) :=
          ((Real.continuous_rpow_const hα0.le).comp
            (continuous_const.sub continuous_id)).continuousOn
        exact continuousOn_const.mul (h1.mul h2)
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
    have h4prod : 0 ≤ 4 * t * (1 - t) :=
      mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
    have h4le1 : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
    have hpow_ge : 4 * t * (1 - t) ≤ (4 * t * (1 - t)) ^ α := by
      rcases eq_or_lt_of_le h4prod with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne']
      · exact Real.self_le_rpow_of_le_one hpos.le h4le1 hα1
    have hsplit : (4 * t * (1 - t)) ^ α = (4 : ℝ) ^ α * (t ^ α * (1 - t) ^ α) := by
      have h4t : 0 ≤ 4 * t := mul_nonneg (by norm_num) ht.1
      rw [Real.mul_rpow h4t (sub_nonneg.mpr ht.2), Real.mul_rpow (by norm_num) ht.1, mul_assoc]
    exact hsplit ▸ hpow_ge
  have hleft_val : ∫ t in (0 : ℝ)..1, 4 * t * (1 - t) = 2 / 3 := by
    have heq : (fun t : ℝ ↦ 4 * t * (1 - t)) = (fun t : ℝ ↦ 4 * (t * (1 - t))) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_t_mul_one_sub_zero_one]
    norm_num
  have h4int : (2 / 3 : ℝ) ≤ (4 : ℝ) ^ α * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α := by
    rw [hleft_val, intervalIntegral.integral_const_mul] at hint_bound
    exact hint_bound
  have hconv4 : (3 : ℝ) * (4 : ℝ) ^ α ≤ 4 + 8 * α := by
    have hconv_exp : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ Real.exp (Real.log 4 * x)) := by
      have hlin : (fun x : ℝ ↦ Real.log 4 * x) = LinearMap.mul ℝ ℝ (Real.log 4) := rfl
      exact convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (Real.log 4))
    have hsec := hconv_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hα1) hα0.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hsec
    have h4pow : (4 : ℝ) ^ α = Real.exp (Real.log 4 * α) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
    rw [← h4pow] at hsec
    linarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hmul : (1 + 2 * α) * ((2 / 3 : ℝ) / (4 : ℝ) ^ α) ≤
      (1 + 2 * α) * ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α := by
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ h4pos).mpr ?_) (by linarith)
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 + 2 * α) * ((2 / 3 : ℝ) / (4 : ℝ) ^ α) := by
    rw [mul_div_assoc', le_div_iff₀ h4pos]
    linarith
  rw [gamma_sq_div_gamma_eq_beta hα0]
  exact hhalf_le.trans hmul

/-- Log-convexity inequalities for Yang's Gamma constants on `(0, 1]`:
`Γ(1 + α) ^ 2 / Γ(1 + 2 * α) ≤ 1` and
`Γ(1 + α) * (Γ(1 + α) / Γ(1 + 2 * α) - (5 / 4) * (Γ(1 + 2 * α) / Γ(1 + 3 * α))) ≤ 1 / 6`. -/
private lemma gamma_ratios_upper_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α) ≤ 1 ∧
      Real.Gamma (1 + α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
        (5 / 4 : ℝ) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α))) ≤ 1 / 6 := by
  have hlc := Real.convexOn_log_Gamma
  have h2α_pos : (0 : ℝ) < 1 + 2 * α := by linarith
  have h3α_pos : (0 : ℝ) < 1 + 3 * α := by linarith
  have h12_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
  have h12α_mem : 1 + 2 * α ∈ Ioi (0 : ℝ) := h2α_pos
  have hlog1 : Real.log (Real.Gamma (1 + α)) ≤ (1 / 2 : ℝ) * Real.log (Real.Gamma 1) +
      (1 / 2 : ℝ) * Real.log (Real.Gamma (1 + 2 * α)) := by
    have hpt : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (1 + 2 * α) = 1 + α := by
      simp only [smul_eq_mul]; ring
    rw [← hpt]
    exact hlc.2 h12_mem h12α_mem (by norm_num) (by norm_num) (by norm_num)
  rw [Real.Gamma_one, Real.log_one, mul_zero, zero_add] at hlog1
  have hΓ1_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2_pos : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos h2α_pos
  have hΓ3_pos : 0 < Real.Gamma (1 + 3 * α) := Real.Gamma_pos_of_pos h3α_pos
  have hsq_le : (Real.Gamma (1 + α)) ^ 2 ≤ Real.Gamma (1 + 2 * α) := by
    have h2 : 2 * Real.log (Real.Gamma (1 + α)) ≤ Real.log (Real.Gamma (1 + 2 * α)) := by linarith
    rw [← Real.log_rpow hΓ1_pos] at h2
    have h2' : Real.log ((Real.Gamma (1 + α)) ^ 2) ≤ Real.log (Real.Gamma (1 + 2 * α)) := by
      simpa [Real.rpow_two] using h2
    exact (Real.log_le_log_iff (sq_pos_of_pos hΓ1_pos) hΓ2_pos).mp h2'
  have hratio_le_one : (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α) ≤ 1 :=
    (div_le_one hΓ2_pos).mpr hsq_le
  have h2α1_mem : 2 + 2 * α ∈ Ioi (0 : ℝ) := by change 0 < 2 + 2 * α; linarith
  have hlog2a : Real.log (Real.Gamma (2 + α)) ≤
      α * Real.log (Real.Gamma (1 + 2 * α)) + (1 - α) * Real.log (Real.Gamma (2 + 2 * α)) := by
    have hpt : α • (1 + 2 * α) + (1 - α) • (2 + 2 * α) = 2 + α := by
      simp only [smul_eq_mul]; ring
    rw [← hpt]
    exact hlc.2 h12α_mem h2α1_mem hα0.le (sub_nonneg.mpr hα1) (by ring)
  have hlog3a : Real.log (Real.Gamma (1 + 3 * α)) ≤
      (1 - α) * Real.log (Real.Gamma (1 + 2 * α)) + α * Real.log (Real.Gamma (2 + 2 * α)) := by
    have hpt : (1 - α) • (1 + 2 * α) + α • (2 + 2 * α) = 1 + 3 * α := by
      simp only [smul_eq_mul]; ring
    rw [← hpt]
    exact hlc.2 h12α_mem h2α1_mem (sub_nonneg.mpr hα1) hα0.le (by ring)
  have hΓ2a_pos : 0 < Real.Gamma (2 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ22a_pos : 0 < Real.Gamma (2 + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hprod_le : Real.Gamma (2 + α) * Real.Gamma (1 + 3 * α) ≤
      Real.Gamma (1 + 2 * α) * Real.Gamma (2 + 2 * α) := by
    have hsum : Real.log (Real.Gamma (2 + α) * Real.Gamma (1 + 3 * α)) ≤
        Real.log (Real.Gamma (1 + 2 * α) * Real.Gamma (2 + 2 * α)) := by
      rw [Real.log_mul hΓ2a_pos.ne' hΓ3_pos.ne', Real.log_mul hΓ2_pos.ne' hΓ22a_pos.ne']
      linarith
    exact (Real.log_le_log_iff (mul_pos hΓ2a_pos hΓ3_pos) (mul_pos hΓ2_pos hΓ22a_pos)).mp hsum
  rw [show (2 + α : ℝ) = (1 + α) + 1 by ring, Real.Gamma_add_one (by linarith),
    show (2 + 2 * α : ℝ) = (1 + 2 * α) + 1 by ring,
    Real.Gamma_add_one (by linarith)] at hprod_le
  have hA_lower : (1 + α) / (1 + 2 * α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) ≤
      Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2α_pos hΓ2_pos) hΓ3_pos]
    nlinarith [hprod_le]
  have hB_diff_le : Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
      (5 / 4 : ℝ) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)) ≤
      (3 * α - 1) / (4 * (1 + 2 * α)) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) := by
    have hmul := mul_le_mul_of_nonneg_left hA_lower (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have hrew : Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
        (5 / 4 : ℝ) * ((1 + α) / (1 + 2 * α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α))) =
        (3 * α - 1) / (4 * (1 + 2 * α)) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) := by
      have hne : 1 + 2 * α ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith
  have hfactor_le : (3 * α - 1) / (4 * (1 + 2 * α)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hΓB_pos : 0 ≤ (Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α) :=
    div_nonneg (sq_nonneg _) hΓ2_pos.le
  refine ⟨hratio_le_one, ?_⟩
  calc
    Real.Gamma (1 + α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
        (5 / 4 : ℝ) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)))
      ≤ Real.Gamma (1 + α) * ((3 * α - 1) / (4 * (1 + 2 * α)) *
          (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α))) :=
        mul_le_mul_of_nonneg_left hB_diff_le hΓ1_pos.le
    _ = (3 * α - 1) / (4 * (1 + 2 * α)) *
          ((Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α)) := by ring
    _ ≤ (1 / 6 : ℝ) * ((Real.Gamma (1 + α)) ^ 2 / Real.Gamma (1 + 2 * α)) :=
        mul_le_mul_of_nonneg_right hfactor_le hΓB_pos
    _ ≤ (1 / 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio_le_one (by norm_num)
    _ = 1 / 6 := mul_one _

/-! ### Core real-valued Hermite–Hadamard estimate -/

private lemma hermiteHadamard_real_estimates {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    let J := Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a)
    (f ((a + b) / 2)).val - Mη.val / 2 ≤ J - c / 12 * (b - a) ^ 2 ∧
      J ≤ ((f a).val + (f b).val) / 2 + ((η (f a) (f b)).val + (η (f b) (f a)).val) / 4 -
        c * (b - a) ^ 2 / 6 ∧
      (η (f a) (f b)).val + (η (f b) (f a)).val ≤ 2 * Mη.val := by
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_ne : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hbdd := hf.bddOn_Icc hab.le hMη
  have hcont := hf.continuousOn_Ioo hab.le hMη
  have hI_val : (localFracIntegral α f a b).val =
      (Real.Gamma (1 + α))⁻¹ * ∫ x in a..b, (f x).val := by
    rw [localFracIntegral_eq_intervalIntegral hα hab.le hbdd hcont, FractalReal.val_smul,
      FractalReal.val_ofReal]
  have hfv_int : IntervalIntegrable (fun x : ℝ ↦ (f x).val) volume a b := by
    have hm := MeasureTheory.IntegrableOn.of_bound (s := Ioo a b)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (((FractalReal.continuous_val α).comp_continuousOn hcont).aestronglyMeasurable
        measurableSet_Ioo)
      hbdd.choose (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs]
        exact hbdd.choose_spec x (Ioo_subset_Icc_self hx))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hm
  have hJ_eq : Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) =
      (b - a)⁻¹ * ∫ x in a..b, (f x).val := by
    rw [hI_val]
    field_simp [hΓ_ne, hba_pos.ne']
  have hmid_int_eq :
      (∫ t in (0 : ℝ)..1,
        ((f ((a + b - t * (b - a)) / 2)).val + (f ((a + b + t * (b - a)) / 2)).val)) =
      2 * ((b - a)⁻¹ * ∫ x in a..b, (f x).val) := by
    have hcomp_int : ∀ (u v : ℝ) (_ : u ≠ 0) (hu_ab : ∀ t ∈ Icc (0 : ℝ) 1, u * t + v ∈ Icc a b)
        (hu_oo : ∀ t ∈ Ioo (0 : ℝ) 1, u * t + v ∈ Ioo a b),
        IntervalIntegrable (fun t : ℝ ↦ (f (u * t + v)).val) volume 0 1 := by
      intro u v _ hu_ab hu_oo
      have hbdd' : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |(f (u * t + v)).val| ≤ M :=
        ⟨hbdd.choose, fun t ht ↦ hbdd.choose_spec _ (hu_ab t ht)⟩
      have hcont' : ContinuousOn (fun t : ℝ ↦ (f (u * t + v)).val) (Ioo 0 1) :=
        ((FractalReal.continuous_val α).comp_continuousOn hcont).comp (by fun_prop) hu_oo
      have hm := MeasureTheory.IntegrableOn.of_bound (s := Ioo 0 1)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (hcont'.aestronglyMeasurable measurableSet_Ioo) hbdd'.choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs]
          exact hbdd'.choose_spec t (Ioo_subset_Icc_self ht))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hm
    have hg1 :
        IntervalIntegrable (fun t : ℝ ↦ (f ((a + b - t * (b - a)) / 2)).val) volume 0 1 := by
      have heq : (fun t : ℝ ↦ (f ((a + b - t * (b - a)) / 2)).val) =
          fun t ↦ (f (-(b - a) / 2 * t + (a + b) / 2)).val := by
        funext t; congr 1; ring_nf
      rw [heq]
      exact hcomp_int (-(b - a) / 2) ((a + b) / 2) (by linarith)
        (fun t ht ↦ ⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩)
        (fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
    have hg2 :
        IntervalIntegrable (fun t : ℝ ↦ (f ((a + b + t * (b - a)) / 2)).val) volume 0 1 := by
      have heq : (fun t : ℝ ↦ (f ((a + b + t * (b - a)) / 2)).val) =
          fun t ↦ (f ((b - a) / 2 * t + (a + b) / 2)).val := by
        funext t; congr 1; ring_nf
      rw [heq]
      exact hcomp_int ((b - a) / 2) ((a + b) / 2) (by linarith)
        (fun t ht ↦ ⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩)
        (fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
    have hc1 : ∫ t in (0 : ℝ)..1, (f ((a + b - t * (b - a)) / 2)).val =
        2 * (b - a)⁻¹ * ∫ x in a..((a + b) / 2), (f x).val := by
      have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun x ↦ (f x).val) (by linarith : -(b - a) / 2 ≠ 0) ((a + b) / 2)
      have heq : (fun t : ℝ ↦ (f (-(b - a) / 2 * t + (a + b) / 2)).val) =
          fun t ↦ (f ((a + b - t * (b - a)) / 2)).val := by funext t; congr 1; ring_nf
      rw [heq, show -(b - a) / 2 * 0 + (a + b) / 2 = (a + b) / 2 by ring,
        show -(b - a) / 2 * 1 + (a + b) / 2 = a by ring,
        intervalIntegral.integral_symm a ((a + b) / 2)] at hcomp
      rw [hcomp, smul_eq_mul]
      have hcoeff : (-(b - a) / 2)⁻¹ * (-1 : ℝ) = 2 * (b - a)⁻¹ := by
        field_simp [hba_pos.ne']
      calc
        (-(b - a) / 2)⁻¹ * -∫ x in a..((a + b) / 2), (f x).val
          = ((-(b - a) / 2)⁻¹ * (-1 : ℝ)) * ∫ x in a..((a + b) / 2), (f x).val := by ring
        _ = 2 * (b - a)⁻¹ * ∫ x in a..((a + b) / 2), (f x).val := by rw [hcoeff]
    have hc2 : ∫ t in (0 : ℝ)..1, (f ((a + b + t * (b - a)) / 2)).val =
        2 * (b - a)⁻¹ * ∫ x in ((a + b) / 2)..b, (f x).val := by
      have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun x ↦ (f x).val) (by linarith : (b - a) / 2 ≠ 0) ((a + b) / 2)
      have heq : (fun t : ℝ ↦ (f ((b - a) / 2 * t + (a + b) / 2)).val) =
          fun t ↦ (f ((a + b + t * (b - a)) / 2)).val := by funext t; congr 1; ring_nf
      rw [heq, show (b - a) / 2 * 0 + (a + b) / 2 = (a + b) / 2 by ring,
        show (b - a) / 2 * 1 + (a + b) / 2 = b by ring] at hcomp
      rw [hcomp, smul_eq_mul]
      congr 1
      field_simp [hba_pos.ne']
    rw [intervalIntegral.integral_add hg1 hg2, hc1, hc2, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (hfv_int.mono_set (uIcc_subset_uIcc_left
          (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith, by linarith⟩)))
        (hfv_int.mono_set (uIcc_subset_uIcc_right
          (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith, by linarith⟩)))]
    ring
  have hlow_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * (f ((a + b) / 2)).val - Mη.val + c / 2 * (b - a) ^ 2 * t ^ 2 ≤
        (f ((a + b - t * (b - a)) / 2)).val + (f ((a + b + t * (b - a)) / 2)).val := by
    intro t ht
    let xL : ℝ := (a + b - t * (b - a)) / 2
    let xR : ℝ := (a + b + t * (b - a)) / 2
    have htb0 : 0 ≤ t * (b - a) := mul_nonneg ht.1 hba_pos.le
    have htb1 : t * (b - a) ≤ b - a := mul_le_of_le_one_left hba_pos.le ht.2
    have hxL_mem : xL ∈ Icc a b := ⟨by dsimp only [xL]; linarith, by dsimp only [xL]; linarith⟩
    have hxR_mem : xR ∈ Icc a b := ⟨by dsimp only [xR]; linarith, by dsimp only [xR]; linarith⟩
    have hmid1 : (1 / 2 : ℝ) * xR + (1 - 1 / 2) * xL = (a + b) / 2 := by
      dsimp only [xL, xR]; ring
    have hmid2 : (1 / 2 : ℝ) * xL + (1 - 1 / 2) * xR = (a + b) / 2 := by
      dsimp only [xL, xR]; ring
    have hconv1 := hf.2 xR hxR_mem xL hxL_mem (1 / 2) (by norm_num)
    have hconv2 := hf.2 xL hxL_mem xR hxR_mem (1 / 2) (by norm_num)
    rw [hmid1] at hconv1
    rw [hmid2] at hconv2
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal] at hconv1 hconv2
    have hη1 : (η (f xR) (f xL)).val ≤ Mη.val := hMη xR hxR_mem xL hxL_mem
    have hη2 : (η (f xL) (f xR)).val ≤ Mη.val := hMη xL hxL_mem xR hxR_mem
    have hdiff_sq : (xR - xL) ^ 2 = t ^ 2 * (b - a) ^ 2 := by
      dsimp only [xL, xR]; ring
    have hdiff_sq2 : (xL - xR) ^ 2 = t ^ 2 * (b - a) ^ 2 := by
      dsimp only [xL, xR]; ring
    rw [hdiff_sq] at hconv1
    rw [hdiff_sq2] at hconv2
    linarith
  have hleft_res : (f ((a + b) / 2)).val - Mη.val / 2 ≤
      Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) - c / 12 * (b - a) ^ 2 := by
    have hint_l : IntervalIntegrable (fun t : ℝ ↦
        2 * (f ((a + b) / 2)).val - Mη.val + c / 2 * (b - a) ^ 2 * t ^ 2) volume 0 1 := by
      have : Continuous fun t : ℝ ↦
          2 * (f ((a + b) / 2)).val - Mη.val + c / 2 * (b - a) ^ 2 * t ^ 2 := by fun_prop
      exact this.intervalIntegrable 0 1
    have hint_r : IntervalIntegrable (fun t : ℝ ↦
        (f ((a + b - t * (b - a)) / 2)).val + (f ((a + b + t * (b - a)) / 2)).val) volume 0 1 := by
      have hbdd1 : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
          |(f ((a + b - t * (b - a)) / 2)).val + (f ((a + b + t * (b - a)) / 2)).val| ≤ M := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨2 * M, fun t ht ↦ ?_⟩
        have h1 := hM _ (⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩ :
          (a + b - t * (b - a)) / 2 ∈ Icc a b)
        have h2 := hM _ (⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩ :
          (a + b + t * (b - a)) / 2 ∈ Icc a b)
        exact (abs_add_le _ _).trans (by linarith)
      have hcont1 : ContinuousOn (fun t : ℝ ↦
          (f ((a + b - t * (b - a)) / 2)).val + (f ((a + b + t * (b - a)) / 2)).val) (Ioo 0 1) := by
        have hv : ContinuousOn (fun x ↦ (f x).val) (Ioo a b) :=
          (FractalReal.continuous_val α).comp_continuousOn hcont
        refine (hv.comp (by fun_prop) ?_).add (hv.comp (by fun_prop) ?_) <;>
          intro t ht <;> exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hm := MeasureTheory.IntegrableOn.of_bound (s := Ioo 0 1)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (hcont1.aestronglyMeasurable measurableSet_Ioo) hbdd1.choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs]
          exact hbdd1.choose_spec t (Ioo_subset_Icc_self ht))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hm
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_r hlow_pt
    have hl_val : ∫ t in (0 : ℝ)..1,
        (2 * (f ((a + b) / 2)).val - Mη.val + c / 2 * (b - a) ^ 2 * t ^ 2) =
        2 * (f ((a + b) / 2)).val - Mη.val + c / 6 * (b - a) ^ 2 := by
      have hp2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
        (continuous_id.pow 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add intervalIntegrable_const (hp2.const_mul _),
        intervalIntegral.integral_const_mul, integral_sq_zero_one]
      simp; ring
    rw [hl_val, hmid_int_eq, ← hJ_eq] at hmono
    linarith
  have hup_1 : Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) ≤
      (f b).val + (η (f a) (f b)).val / 2 - c * (b - a) ^ 2 / 6 := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (f (t * a + (1 - t) * b)).val ≤
        (f b).val + t * (η (f a) (f b)).val - c * (b - a) ^ 2 * (t * (1 - t)) := by
      intro t ht
      have hconv := hf.2 a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ t ht
      simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
        FractalReal.val_mul, FractalReal.val_ofReal] at hconv
      nlinarith [show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ (f (t * a + (1 - t) * b)).val) volume 0 1 := by
      have hbdd_rev : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |(f (t * a + (1 - t) * b)).val| ≤ M :=
        ⟨hbdd.choose, fun t ht ↦ hbdd.choose_spec _
          ⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩⟩
      have hcont_rev : ContinuousOn (fun t : ℝ ↦ (f (t * a + (1 - t) * b)).val) (Ioo 0 1) :=
        ((FractalReal.continuous_val α).comp_continuousOn hcont).comp (by fun_prop)
          fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hm := MeasureTheory.IntegrableOn.of_bound (s := Ioo 0 1)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (hcont_rev.aestronglyMeasurable measurableSet_Ioo) hbdd_rev.choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs]
          exact hbdd_rev.choose_spec t (Ioo_subset_Icc_self ht))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hm
    have hint_r : IntervalIntegrable (fun t : ℝ ↦
        (f b).val + t * (η (f a) (f b)).val - c * (b - a) ^ 2 * (t * (1 - t))) volume 0 1 := by
      have : Continuous fun t : ℝ ↦
          (f b).val + t * (η (f a) (f b)).val - c * (b - a) ^ 2 * (t * (1 - t)) := by fun_prop
      exact this.intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_r hpt
    have hr_val : ∫ t in (0 : ℝ)..1,
        ((f b).val + t * (η (f a) (f b)).val - c * (b - a) ^ 2 * (t * (1 - t))) =
        (f b).val + (η (f a) (f b)).val / 2 - c * (b - a) ^ 2 / 6 := by
      have hid_mul : IntervalIntegrable (fun t : ℝ ↦ t * (η (f a) (f b)).val) volume 0 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 1
      have hid_sub : IntervalIntegrable
          (fun t : ℝ ↦ c * (b - a) ^ 2 * (t * (1 - t))) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hid_mul) hid_sub,
        intervalIntegral.integral_add intervalIntegrable_const hid_mul,
        intervalIntegral.integral_mul_const, integral_t_zero_one,
        intervalIntegral.integral_const_mul, integral_t_mul_one_sub_zero_one]
      simp; ring
    have hcomp_eq : ∫ t in (0 : ℝ)..1, (f (t * a + (1 - t) * b)).val =
        Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) := by
      have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun x ↦ (f x).val) (by linarith : -(b - a) ≠ 0) b
      have heq_f : (fun t : ℝ ↦ (f (-(b - a) * t + b)).val) =
          fun t ↦ (f (t * a + (1 - t) * b)).val := by funext t; congr 2; ring
      rw [heq_f, show -(b - a) * 0 + b = b by ring, show -(b - a) * 1 + b = a by ring,
        intervalIntegral.integral_symm a b] at hsub
      rw [hsub, hJ_eq, smul_eq_mul]
      have hcoeff : (-(b - a))⁻¹ * (-1 : ℝ) = (b - a)⁻¹ := by
        field_simp [hba_pos.ne']
      calc
        (-(b - a))⁻¹ * -∫ x in a..b, (f x).val
          = ((-(b - a))⁻¹ * (-1 : ℝ)) * ∫ x in a..b, (f x).val := by ring
        _ = (b - a)⁻¹ * ∫ x in a..b, (f x).val := by rw [hcoeff]
    rw [hcomp_eq] at hmono
    exact hmono.trans_eq hr_val
  have hup_2 : Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) ≤
      (f a).val + (η (f b) (f a)).val / 2 - c * (b - a) ^ 2 / 6 := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (f (t * b + (1 - t) * a)).val ≤
        (f a).val + t * (η (f b) (f a)).val - c * (b - a) ^ 2 * (t * (1 - t)) := by
      intro t ht
      have hconv := hf.2 b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩ t ht
      simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
        FractalReal.val_mul, FractalReal.val_ofReal] at hconv
      nlinarith
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ (f (t * b + (1 - t) * a)).val) volume 0 1 := by
      have hbdd_fwd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |(f (t * b + (1 - t) * a)).val| ≤ M :=
        ⟨hbdd.choose, fun t ht ↦ hbdd.choose_spec _
          ⟨by nlinarith [ht.1, ht.2, hab.le], by nlinarith [ht.1, ht.2, hab.le]⟩⟩
      have hcont_fwd : ContinuousOn (fun t : ℝ ↦ (f (t * b + (1 - t) * a)).val) (Ioo 0 1) :=
        ((FractalReal.continuous_val α).comp_continuousOn hcont).comp (by fun_prop)
          fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hm := MeasureTheory.IntegrableOn.of_bound (s := Ioo 0 1)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (hcont_fwd.aestronglyMeasurable measurableSet_Ioo) hbdd_fwd.choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs]
          exact hbdd_fwd.choose_spec t (Ioo_subset_Icc_self ht))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hm
    have hint_r : IntervalIntegrable (fun t : ℝ ↦
        (f a).val + t * (η (f b) (f a)).val - c * (b - a) ^ 2 * (t * (1 - t))) volume 0 1 := by
      have : Continuous fun t : ℝ ↦
          (f a).val + t * (η (f b) (f a)).val - c * (b - a) ^ 2 * (t * (1 - t)) := by fun_prop
      exact this.intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_r hpt
    have hr_val : ∫ t in (0 : ℝ)..1,
        ((f a).val + t * (η (f b) (f a)).val - c * (b - a) ^ 2 * (t * (1 - t))) =
        (f a).val + (η (f b) (f a)).val / 2 - c * (b - a) ^ 2 / 6 := by
      have hid_mul : IntervalIntegrable (fun t : ℝ ↦ t * (η (f b) (f a)).val) volume 0 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 1
      have hid_sub : IntervalIntegrable
          (fun t : ℝ ↦ c * (b - a) ^ 2 * (t * (1 - t))) volume 0 1 :=
        (continuous_const.mul
          (continuous_id.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hid_mul) hid_sub,
        intervalIntegral.integral_add intervalIntegrable_const hid_mul,
        intervalIntegral.integral_mul_const, integral_t_zero_one,
        intervalIntegral.integral_const_mul, integral_t_mul_one_sub_zero_one]
      simp; ring
    have hcomp_eq : ∫ t in (0 : ℝ)..1, (f (t * b + (1 - t) * a)).val =
        Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) := by
      have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun x ↦ (f x).val) hba_pos.ne' a
      have heq_f : (fun t : ℝ ↦ (f ((b - a) * t + a)).val) =
          fun t ↦ (f (t * b + (1 - t) * a)).val := by funext t; congr 2; ring
      rw [heq_f, show (b - a) * 0 + a = a by ring, show (b - a) * 1 + a = b by ring] at hsub
      rw [hsub, hJ_eq, smul_eq_mul]
    rw [hcomp_eq] at hmono
    exact hmono.trans_eq hr_val
  have hη1 : (η (f a) (f b)).val ≤ Mη.val := hMη a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩
  have hη2 : (η (f b) (f a)).val ≤ Mη.val := hMη b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
  refine ⟨hleft_res, by linarith, by linarith⟩

/-! ### Hermite–Hadamard refinement, Gamma-ratio upper chain, and specialization -/

/-- Hermite–Hadamard refinement for generalized strongly $\eta$-convex functions: for `-1 < α`,
`a < b`, `f ∈ η-GSC_α^c([a, b])` with `η` bounded above by `M_η` on `f([a, b]) × f([a, b])`,
setting the exact Riemann-sum weights $A = \frac{1}{3 \Gamma(1 + \alpha)}$ and
$B = \frac{1}{2 \Gamma(1 + \alpha)}$ gives
$$f\left(\frac{a+b}{2}\right) - \left(\frac{M_\eta}{2}\right)^\alpha \le
\frac{\Gamma(1+\alpha)}{(b-a)^\alpha}\left[{}_a I_b^{(\alpha)} f -
\frac{c^\alpha}{4^\alpha}(b-a)^{3\alpha} A\right] \le
\frac{f(a)+f(b)}{2^\alpha} + \Gamma(1+\alpha)\left[
\frac{\eta(f(a),f(b))+\eta(f(b),f(a))}{2^\alpha} B -
c^\alpha(b-a)^{2\alpha}(B - A)\right] \le
\frac{f(a)+f(b)}{2^\alpha} + \Gamma(1+\alpha)\left[
M_\eta^\alpha B - c^\alpha(b-a)^{2\alpha}(B - A)\right].$$ -/
theorem hermiteHadamard_genStronglyEtaConvex {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    (let A : ℝ := 1 / (3 * Real.Gamma (1 + α))
    let B : ℝ := 1 / (2 * Real.Gamma (1 + α))
    let lhs := f ((a + b) / 2) - Mη / FractalReal.ofReal α 2
    let mid := (Real.Gamma (1 + α) •
        (localFracIntegral α f a b -
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            FractalReal.ofReal α ((b - a) ^ 3) * FractalReal.ofReal α A)) /
      FractalReal.ofReal α (b - a)
    let rhs1 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        ((η (f a) (f b) + η (f b) (f a)) / FractalReal.ofReal α 2 * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    let rhs2 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        (Mη * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    lhs ≤ mid ∧ mid ≤ rhs1 ∧ rhs1 ≤ rhs2) := by
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_ne : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨h1, h2, h3⟩ := hermiteHadamard_real_estimates hα hab hf hMη
  have hc_nn : 0 ≤ c * (b - a) ^ 2 := mul_nonneg hf.1 (sq_nonneg _)
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_div, FractalReal.val_mul, FractalReal.val_smul, FractalReal.val_ofReal]
  have hmid_val : Real.Gamma (1 + α) * ((localFracIntegral α f a b).val -
      c / 4 * (b - a) ^ 3 * (1 / (3 * Real.Gamma (1 + α)))) / (b - a) =
      Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) -
        c / 12 * (b - a) ^ 2 := by
    field_simp [hΓ_ne, hba_pos.ne']
    ring
  have hrhs1_val : ((f a).val + (f b).val) / 2 + Real.Gamma (1 + α) *
      (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 * (1 / (2 * Real.Gamma (1 + α))) -
        c * (b - a) ^ 2 * (1 / (2 * Real.Gamma (1 + α)) - 1 / (3 * Real.Gamma (1 + α)))) =
      ((f a).val + (f b).val) / 2 + ((η (f a) (f b)).val + (η (f b) (f a)).val) / 4 -
        c * (b - a) ^ 2 / 6 := by
    field_simp [hΓ_ne]
    ring
  have hrhs2_val : ((f a).val + (f b).val) / 2 + Real.Gamma (1 + α) *
      (Mη.val * (1 / (2 * Real.Gamma (1 + α))) -
        c * (b - a) ^ 2 * (1 / (2 * Real.Gamma (1 + α)) - 1 / (3 * Real.Gamma (1 + α)))) =
      ((f a).val + (f b).val) / 2 + Mη.val / 2 - c * (b - a) ^ 2 / 6 := by
    field_simp [hΓ_ne]
    ring
  rw [hmid_val, hrhs1_val, hrhs2_val]
  refine ⟨h1, ?_, ?_⟩
  · have hstep : Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) -
        c / 12 * (b - a) ^ 2 ≤
        Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) := by
      have hc12 : 0 ≤ c / 12 * (b - a) ^ 2 := by
        rw [div_mul_eq_mul_div]
        exact div_nonneg hc_nn (by norm_num)
      linarith
    exact hstep.trans h2
  · linarith

/-- Upper chain (second term $\le$ third term $\le$ fourth term) of the Hermite–Hadamard
inequality for $\eta$-$GSC_\alpha^c([a, b])$ with Yang's Gamma ratios
$A = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + 3\alpha)}$ and
$B = \frac{\Gamma(1 + \alpha)}{\Gamma(1 + 2\alpha)}$, which holds unconditionally for all
$\alpha \in (0, 1]$. -/
theorem hermiteHadamard_genStronglyEtaConvex_gamma_upper {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a < b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    (let A : ℝ := Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)
    let B : ℝ := Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)
    let mid := (Real.Gamma (1 + α) •
        (localFracIntegral α f a b -
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            FractalReal.ofReal α ((b - a) ^ 3) * FractalReal.ofReal α A)) /
      FractalReal.ofReal α (b - a)
    let rhs1 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        ((η (f a) (f b) + η (f b) (f a)) / FractalReal.ofReal α 2 * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    let rhs2 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        (Mη * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    mid ≤ rhs1 ∧ rhs1 ≤ rhs2) := by
  have hα : -1 < α := by linarith
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2_pos : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3_pos : 0 < Real.Gamma (1 + 3 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨_, h2, h3⟩ := hermiteHadamard_real_estimates hα hab hf hMη
  have hB_half :
      (1 / 2 : ℝ) ≤ Real.Gamma (1 + α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) := by
    rw [mul_div_assoc', ← sq]
    exact gamma_sq_div_gamma_ge_half hα0 hα1
  have hΓ_diff := (gamma_ratios_upper_bound hα0 hα1).2
  have hB_nonneg : 0 ≤ Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) :=
    div_nonneg hΓ_pos.le hΓ2_pos.le
  have hsum_nn : 0 ≤ (η (f a) (f b)).val + (η (f b) (f a)).val := by
    have h1 := hf.2 a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h2' := hf.2 b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩ 1 ⟨zero_le_one, le_rfl⟩
    simp only [FractalReal.le_iff_val_le, one_mul, sub_self, zero_mul, add_zero,
      FractalReal.val_sub, FractalReal.val_add, FractalReal.val_mul, FractalReal.val_ofReal,
      mul_zero, sub_zero] at h1 h2'
    linarith
  have hc_nn : 0 ≤ c * (b - a) ^ 2 := mul_nonneg hf.1 (sq_nonneg _)
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_div, FractalReal.val_mul, FractalReal.val_smul, FractalReal.val_ofReal]
  refine ⟨?_, ?_⟩
  · have hmid_eq : Real.Gamma (1 + α) * ((localFracIntegral α f a b).val -
        c / 4 * (b - a) ^ 3 * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α))) / (b - a) =
        Real.Gamma (1 + α) * (localFracIntegral α f a b).val / (b - a) -
          c * (b - a) ^ 2 * ((1 / 4 : ℝ) * Real.Gamma (1 + α) *
            (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α))) := by
      field_simp [hba_pos.ne', hΓ3_pos.ne']
    have hη_part : ((η (f a) (f b)).val + (η (f b) (f a)).val) / 4 ≤
        Real.Gamma (1 + α) * (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 *
          (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α))) := by
      have heq1 : Real.Gamma (1 + α) * (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 *
          (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α))) =
          (((η (f a) (f b)).val + (η (f b) (f a)).val) / 2) *
            (Real.Gamma (1 + α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α))) := by ring
      rw [heq1]
      nlinarith [mul_le_mul_of_nonneg_left hB_half (div_nonneg hsum_nn (by norm_num : (0 : ℝ) ≤ 2))]
    have hc_part : c * (b - a) ^ 2 * (Real.Gamma (1 + α) *
        (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
          Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)) -
        (1 / 4 : ℝ) * Real.Gamma (1 + α) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α))) ≤
        c * (b - a) ^ 2 / 6 := by
      have heq : Real.Gamma (1 + α) *
          (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
            Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)) -
          (1 / 4 : ℝ) * Real.Gamma (1 + α) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)) =
          Real.Gamma (1 + α) * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) -
            (5 / 4 : ℝ) * (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α))) := by ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hΓ_diff hc_nn]
    rw [hmid_eq]
    linarith
  · have hmul : ((η (f a) (f b)).val + (η (f b) (f a)).val) / 2 *
        (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) ≤
        Mη.val * (Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)) :=
      mul_le_mul_of_nonneg_right (by linarith) hB_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hmul hΓ_pos.le]

/-- Specialization to generalized strongly convex functions: taking $\eta(u, v) = u - v$
(so $f \in GSC_\alpha^c([a, b])$) gives the Hermite–Hadamard refinement with vanishing
$\eta$-endpoint sum. -/
theorem hermiteHadamard_genStronglyConvex_remark {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {c a b : ℝ} (hab : a < b)
    (hf : IsGenStronglyConvex f c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x - f y ≤ Mη) :
    (let A : ℝ := 1 / (3 * Real.Gamma (1 + α))
    let B : ℝ := 1 / (2 * Real.Gamma (1 + α))
    let lhs := f ((a + b) / 2) - Mη / FractalReal.ofReal α 2
    let mid := (Real.Gamma (1 + α) •
        (localFracIntegral α f a b -
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            FractalReal.ofReal α ((b - a) ^ 3) * FractalReal.ofReal α A)) /
      FractalReal.ofReal α (b - a)
    let rhs1 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        (0 - FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
          FractalReal.ofReal α (B - A))
    let rhs2 := (f a + f b) / FractalReal.ofReal α 2 +
      Real.Gamma (1 + α) •
        (Mη * FractalReal.ofReal α B -
          FractalReal.ofReal α c * FractalReal.ofReal α ((b - a) ^ 2) *
            FractalReal.ofReal α (B - A))
    lhs ≤ mid ∧ mid ≤ rhs1 ∧ rhs1 ≤ rhs2) := by
  have hf' : IsGenStronglyEtaConvex f (fun u v ↦ u - v) c (Icc a b) :=
    (isGenStronglyEtaConvex_sub_iff_isGenStronglyConvex f c (Icc a b)).mpr hf
  have h := hermiteHadamard_genStronglyEtaConvex hα hab hf' hMη
  have hzero : ((f a - f b) + (f b - f a)) / FractalReal.ofReal α 2 = 0 := by ring
  simpa only [hzero, zero_mul] using h

end Papers.arxiv_2004_06852
