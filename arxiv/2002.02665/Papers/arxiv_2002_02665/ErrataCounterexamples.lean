module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   polyexponential functions and degenerate Bell polynomials", arXiv:2002.02665,
   https://arxiv.org/abs/2002.02665, DOI: https://doi.org/10.1016/j.jmaa.2020.124017. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2002_02665.Defs
public import Papers.arxiv_2002_02665.PolyExp
public import Papers.arxiv_2002_02665.DegBell
public import Papers.arxiv_2002_02665.ZetaAndSums

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Errata Counterexamples and Standing-Hypothesis Non-Vacuity

Formalizes genuine-carrier counterexamples to the mathematical discrepancies and omitted
convergence domains in Kim and Kim (`arXiv:2002.02665`, JMAA 2020,
`main.tex`), together with non-vacuity of the standing and local
hypotheses, all proved under standard Lean axioms.

## Main declarations

- `standingHypotheses_nonvacuous`: joint inhabitation of standing and local domain hypotheses on
  intended-domain witnesses `(lam, x, δ, s)` with nontrivial values (`degPolyExp 0 1 1 1 ≠ 0`,
  `newDegBellPoly 0 1 2 = 2`).
- `cor7_disproof_zero_forall_delta`, `cor7_disproof_zero`, `cor7_disproof_neg_one_forall_delta`,
  `cor7_disproof_neg_one`, `cor7_disproof_two_forall_delta`, `cor7_disproof_two`,
  `corollary7_false`, `corollary7_real_false`: divergence witnesses and universally quantified
  refutations of Corollary 7 (`main.tex:350-355`, Eq. (38)).
- `line502_counterexample`, `line554_counterexample`, `line225_typo_counterexample`,
  `line157_divergence_counterexample`, `thm1_divergence_counterexample`,
  `degLerchZeta_divergence_neg_one`, `degLerchZeta_divergence_zero_outside_disk`: counterexamples
  to printed discrepancies and omitted convergence hypotheses.

## Source correspondence

- `main.tex` (`arXiv:2002.02665`):
  - Line 157: `line157_divergence_counterexample`.
  - Theorem 1 (`main.tex:158-163`): `thm1_divergence_counterexample`.
  - Line 225: `line225_typo_counterexample`.
  - Corollary 7 (`main.tex:350-355`, Eq. (38)): `standingHypotheses_nonvacuous`,
    `cor7_disproof_zero_forall_delta`, `cor7_disproof_zero`, `cor7_disproof_neg_one_forall_delta`,
    `cor7_disproof_neg_one`, `cor7_disproof_two_forall_delta`, `cor7_disproof_two`,
    `corollary7_false`, `corollary7_real_false`.
  - Line 502: `line502_counterexample`.
  - Eqs. (54)–(60) (`main.tex:505-538`): `degLerchZeta_divergence_neg_one`,
    `degLerchZeta_divergence_zero_outside_disk`.
  - Line 554: `line554_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full prose explanations and sharp repairs.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex NNReal ENNReal

namespace Papers.arxiv_2002_02665

/-! ### 1. Standing-hypothesis non-vacuity -/

section NonVacuity

/-- Non-vacuity of the standing and local hypotheses of `arXiv:2002.02665` on four genuine
intended-domain parameter tuples `(lam, x, δ, s)`: `(0, 1, 1, 1)`, `(-1, 1 / 2, 1, 1)`,
`(2, 1 / 4, 1, 1)`, and `(1, 1 / 2, 2, 1)`. -/
theorem standingHypotheses_nonvacuous :
    (0 < (1 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ ((0 : ℂ) = 0 ∨ ‖(0 : ℂ) * 1‖ < 1) ∧
      ((0 : ℂ) = 0 ∨ 1 + (0 : ℂ) * 1 ∈ Complex.slitPlane) ∧ 0 < (1 : ℂ).re ∧
      degPolyExp 0 1 1 1 = Complex.exp 1 - 1 ∧ degPolyExp 0 1 1 1 ≠ 0 ∧
      newDegBellPoly 0 1 2 = 2) ∧
    (0 < (1 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ ((-1 : ℂ) = 0 ∨ ‖(-1 : ℂ) * (1 / 2)‖ < 1) ∧
      ((-1 : ℂ) = 0 ∨ 1 + (-1 : ℂ) * (1 / 2) ∈ Complex.slitPlane) ∧ 0 < (1 / 2 : ℂ).re) ∧
    (0 < (1 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ ((2 : ℂ) = 0 ∨ ‖(2 : ℂ) * (1 / 4)‖ < 1) ∧
      ((2 : ℂ) = 0 ∨ 1 + (2 : ℂ) * (1 / 4) ∈ Complex.slitPlane) ∧ 0 < (1 / 4 : ℂ).re) ∧
    (0 < (2 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ ((1 : ℂ) = 0 ∨ ‖(1 : ℂ) * (1 / 2)‖ < 1) ∧
      ((1 : ℂ) = 0 ∨ 1 + (1 : ℂ) * (1 / 2) ∈ Complex.slitPlane) ∧ 0 < (1 / 2 : ℂ).re) := by
  have hpe0 : degPolyExp 0 1 1 1 = Complex.exp 1 - 1 := by
    have h := mul_polyExp_one_one (1 : ℂ)
    rw [one_mul] at h
    rw [degPolyExp_zero_left, h]
  have hpe0_ne : degPolyExp 0 1 1 1 ≠ 0 := by
    rw [hpe0]
    intro h
    have hexp : Complex.exp 1 = 1 := sub_eq_zero.mp h
    have hre : (Complex.exp (1 : ℝ)).re = 1 := by simpa using congrArg Complex.re hexp
    rw [Complex.exp_ofReal_re] at hre
    linarith [Real.exp_one_gt_d9]
  have hbel0 : newDegBellPoly 0 1 2 = 2 := by
    rw [newDegBellPoly_zero_left]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hs0 : Nat.stirlingSecond 2 0 = 0 := rfl
    have hs1 : Nat.stirlingSecond 2 1 = 1 := rfl
    have hs2 : Nat.stirlingSecond 2 2 = 1 := rfl
    simp [hs0, hs1, hs2]
    norm_num
  have hnorm1 : ‖(-1 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  have hnorm2 : ‖(2 : ℂ) * (1 / 4)‖ < 1 := by norm_num
  have hnorm3 : ‖(1 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  have hsp1 : 1 + (-1 : ℂ) * (1 / 2) ∈ Complex.slitPlane :=
    one_add_mul_mem_slitPlane_of_norm_lt_one hnorm1
  have hsp2 : 1 + (2 : ℂ) * (1 / 4) ∈ Complex.slitPlane :=
    one_add_mul_mem_slitPlane_of_norm_lt_one hnorm2
  have hsp3 : 1 + (1 : ℂ) * (1 / 2) ∈ Complex.slitPlane :=
    one_add_mul_mem_slitPlane_of_norm_lt_one hnorm3
  refine ⟨⟨by norm_num, by norm_num, Or.inl rfl, Or.inl rfl, by norm_num,
    hpe0, hpe0_ne, hbel0⟩, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, Or.inr hnorm1, Or.inr hsp1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, Or.inr hnorm2, Or.inr hsp2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, Or.inr hnorm3, Or.inr hsp3, by norm_num⟩

end NonVacuity

/-! ### 2. Disproofs of Corollary 7 (`main.tex:350-355`, Eq. (38)) -/

section Corollary7Disproofs

private lemma choose_neg_one (n : ℕ) : Ring.choose (-1 : ℂ) n = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Ring.choose (-1 : ℂ) n + Ring.choose (-1 : ℂ) (n + 1) = 0 := by
      have h := (Ring.choose_succ_succ (-1 : ℂ) n).symm
      simpa [neg_add_cancel, Ring.choose_zero_succ] using h
    rw [eq_neg_of_add_eq_zero_right hrec, ih, pow_succ']
    ring

private lemma norm_choose_neg_one (n : ℕ) : ‖Ring.choose (-1 : ℂ) n‖ = 1 := by
  rw [choose_neg_one, norm_pow, norm_neg, norm_one, one_pow]

private lemma norm_cpow_one_add {δ : ℂ} (hδ : 0 < δ.re) (n : ℕ) :
    ‖δ ^ ((1 : ℂ) + (n : ℂ))‖ = ‖δ‖ ^ (n + 1) := by
  have hδ0 : δ ≠ 0 := fun h ↦ by simp [h] at hδ
  rw [Complex.cpow_add _ _ hδ0, Complex.cpow_one, Complex.cpow_natCast, norm_mul, norm_pow]
  ring

private lemma summable_norm_bound_of_cor7_summable {lam x δ : ℂ} (hδ : 0 < δ.re)
    (hs : Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / δ ^ ((1 : ℂ) + n) *
      newDegBellPoly lam x n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖newDegBellPoly lam x n‖ ≤ C * ‖δ‖ ^ n := by
  have hnorm_lim : Tendsto (fun n : ℕ ↦
      ‖Ring.choose (-1 : ℂ) n / δ ^ ((1 : ℂ) + n) * newDegBellPoly lam x n‖)
      atTop (𝓝 0) := by
    have ht := hs.tendsto_cofinite_zero.comp (tendsto_id.mono_left Nat.cofinite_eq_atTop.symm.le)
    simpa using ht.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) 1 one_pos
  have hδpos : 0 < ‖δ‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hδ
  have hle1 : ∀ n ≥ N, ‖newDegBellPoly lam x n‖ ≤ ‖δ‖ * ‖δ‖ ^ n := fun n hn ↦ by
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_div,
      norm_choose_neg_one, norm_cpow_one_add hδ n, one_div] at hlt
    have hpow : 0 < ‖δ‖ ^ (n + 1) := pow_pos hδpos (n + 1)
    rw [inv_mul_eq_div, div_lt_one hpow] at hlt
    calc ‖newDegBellPoly lam x n‖ ≤ ‖δ‖ ^ (n + 1) := hlt.le
      _ = ‖δ‖ * ‖δ‖ ^ n := by rw [pow_succ']
  let C0 : ℝ := ‖δ‖ + ∑ k ∈ Finset.range N, ‖newDegBellPoly lam x k‖ / ‖δ‖ ^ k
  refine ⟨C0, by positivity, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · refine (hle1 n hn).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδpos.le n))
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖newDegBellPoly lam x k‖ / ‖δ‖ ^ k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · have hk : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
    have hsingle : ‖newDegBellPoly lam x n‖ / ‖δ‖ ^ n ≤
        ∑ k ∈ Finset.range N, ‖newDegBellPoly lam x k‖ / ‖δ‖ ^ k :=
      Finset.single_le_sum (f := fun k : ℕ ↦ ‖newDegBellPoly lam x k‖ / ‖δ‖ ^ k)
        (fun k _ ↦ by positivity) hk
    have hterm : ‖newDegBellPoly lam x n‖ / ‖δ‖ ^ n ≤ C0 := by dsimp [C0]; linarith [hδpos]
    exact (div_le_iff₀ (pow_pos hδpos n)).mp hterm

private lemma entire_of_newDegBellPoly_bound {lam x : ℂ} {C r : ℝ}
    (hb : ∀ n : ℕ, ‖newDegBellPoly lam x n‖ ≤ C * r ^ n) :
    AnalyticOnNhd ℂ
      (fun t : ℂ ↦ ∑' n : ℕ, newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ)) univ := by
  let c : ℕ → ℂ := fun n ↦ newDegBellPoly lam x n / (n.factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hsum : ∀ t : ℂ, HasSum (fun n : ℕ ↦ c n * t ^ n)
      (∑' n : ℕ, newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ)) := fun t ↦ by
    have hs : Summable (fun n : ℕ ↦ newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ)) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ ↦ C * ((r * ‖t‖) ^ n / (n.factorial : ℝ)))
        ((Real.summable_pow_div_factorial (r * ‖t‖)).mul_left C) fun n ↦ ?_
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      calc ‖newDegBellPoly lam x n‖ * ‖t‖ ^ n / (n.factorial : ℝ)
          ≤ (C * r ^ n) * ‖t‖ ^ n / (n.factorial : ℝ) := by gcongr; exact hb n
        _ = C * ((r * ‖t‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    exact hs.hasSum.congr_fun fun n ↦ by dsimp [c]; ring
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
    have hs : Summable (fun n : ℕ ↦ ‖c n‖ * (R : ℝ) ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial (r * (R : ℝ))).mul_left C)
      dsimp [c]
      rw [norm_div, Complex.norm_natCast]
      calc ‖newDegBellPoly lam x n‖ / (n.factorial : ℝ) * (R : ℝ) ^ n
          ≤ (C * r ^ n) / (n.factorial : ℝ) * (R : ℝ) ^ n := by gcongr; exact hb n
        _ = C * ((r * (R : ℝ)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    have ht : Tendsto (fun n : ℕ ↦ ‖p n‖ * (R : ℝ) ^ n) atTop (𝓝 0) := by
      have ht0 := hs.tendsto_cofinite_zero.comp
        (tendsto_id.mono_left Nat.cofinite_eq_atTop.symm.le)
      refine ht0.congr fun n ↦ ?_
      dsimp [p]
      rw [FormalMultilinearSeries.ofScalars_norm]
    exact p.le_radius_of_tendsto ht
  have hps : HasFPowerSeriesOnBall
      (fun t : ℂ ↦ ∑' n : ℕ, newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ)) p 0 ⊤ := by
    have hp0 := p.hasFPowerSeriesOnBall (by rw [hrad]; simp)
    rw [hrad] at hp0
    refine hp0.congr fun t _ ↦ ?_
    have ht1 : HasSum (fun n : ℕ ↦ p n (fun _ ↦ t)) (p.sum t) := by
      have hball : t ∈ Metric.eball (0 : ℂ) p.radius := by rw [hrad]; simp
      exact p.hasSum hball
    have ht2 : HasSum (fun n : ℕ ↦ p n (fun _ ↦ t))
        (∑' n : ℕ, newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ)) :=
      (hsum t).congr_fun fun n ↦ by
        dsimp [p]
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    exact ht1.unique ht2
  intro z _
  exact hps.analyticOnNhd z (by simp)

private lemma dobinski_zero_one_re_lower (n : ℕ) (k₀ : ℕ) :
    Real.exp (-1) * (k₀ : ℝ) ^ n / (k₀.factorial : ℝ) ≤ (newDegBellPoly 0 1 n).re := by
  have hdob := hasSum_newDegBellPoly_dobinski (lam := 0) (x := 1) (Or.inl (Or.inl rfl)) n
  have hre := Complex.hasSum_re hdob
  have hterm : ∀ k : ℕ,
      ((cDegExp 0 1 1)⁻¹ *
        (degenerateDescFactorial 0 1 k * (k : ℂ) ^ n * (1 : ℂ) ^ k / (k.factorial : ℂ))).re =
      Real.exp (-1) * (k : ℝ) ^ n / (k.factorial : ℝ) := fun k ↦ by
    rw [cDegExp_zero_left, one_mul, degenerateDescFactorial_zero_left, one_pow,
      one_mul, mul_one, ← Complex.exp_neg,
      show Complex.exp (-1 : ℂ) = (Real.exp (-1) : ℂ) from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_exp]]
    have hexp : (Real.exp (-1) : ℂ) * ((k : ℂ) ^ n / (k.factorial : ℂ)) =
        ((Real.exp (-1) * (k : ℝ) ^ n / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hnonneg : ∀ k : ℕ, 0 ≤ Real.exp (-1) * (k : ℝ) ^ n / (k.factorial : ℝ) := fun _ ↦ by
    positivity
  have hle : ∑ k ∈ {k₀}, Real.exp (-1) * (k : ℝ) ^ n / (k.factorial : ℝ) ≤
      (newDegBellPoly 0 1 n).re := by
    rw [← hre.tsum_eq]
    exact hre.summable.sum_le_tsum {k₀} (fun k _ ↦ hnonneg k)
  simpa using hle

/-- Disproof of Corollary 7 at $\lambda = 0, x = 1, s = 1$ for every $\delta \in \mathbb{C}$
with $\mathrm{Re}(\delta) > 0$. -/
theorem cor7_disproof_zero_forall_delta {δ : ℂ} (hδ : 0 < δ.re) :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / δ ^ ((1 : ℂ) + n) *
      newDegBellPoly 0 1 n) := by
  intro hs
  obtain ⟨C, _, hC⟩ := summable_norm_bound_of_cor7_summable hδ hs
  let k₀ : ℕ := Nat.ceil (‖δ‖ + 2)
  have hk₀ : ‖δ‖ + 1 < (k₀ : ℝ) := by
    have := Nat.le_ceil (‖δ‖ + 2)
    linarith
  have hk₀_gt : ‖δ‖ < (k₀ : ℝ) := by linarith
  have hδnn : 0 ≤ ‖δ‖ := norm_nonneg _
  have hbase : 1 < (k₀ : ℝ) / max ‖δ‖ 1 := by
    rw [one_lt_div (by positivity)]
    exact max_lt hk₀_gt (by linarith [hδnn])
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hbase
  let M : ℝ := (C + 1) * (k₀.factorial : ℝ) / Real.exp (-1) + 1
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hlim M).exists_forall_of_atTop
  have hle_n : M ≤ ((k₀ : ℝ) / max ‖δ‖ 1) ^ N := hN N le_rfl
  have hbel_norm : Real.exp (-1) * (k₀ : ℝ) ^ N / (k₀.factorial : ℝ) ≤
      ‖newDegBellPoly 0 1 N‖ :=
    (dobinski_zero_one_re_lower N k₀).trans (Complex.re_le_norm _)
  have hcomb : Real.exp (-1) * (k₀ : ℝ) ^ N / (k₀.factorial : ℝ) ≤ C * (max ‖δ‖ 1) ^ N :=
    hbel_norm.trans ((hC N).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδnn (le_max_left _ _) N) (by positivity)))
  have hdiv : ((k₀ : ℝ) / max ‖δ‖ 1) ^ N ≤ C * (k₀.factorial : ℝ) / Real.exp (-1) := by
    rw [div_pow, div_le_iff₀ (pow_pos (by positivity) N)]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    have hfac : (0 : ℝ) < k₀.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k₀)
    have h1 := mul_le_mul_of_nonneg_right hcomb hfac.le
    rw [div_mul_cancel₀ _ hfac.ne'] at h1
    have h2 : (k₀ : ℝ) ^ N ≤ C * (max ‖δ‖ 1) ^ N * (k₀.factorial : ℝ) / Real.exp (-1) :=
      (le_div_iff₀ hexp).mpr (by linarith [h1])
    calc (k₀ : ℝ) ^ N ≤ C * (max ‖δ‖ 1) ^ N * (k₀.factorial : ℝ) / Real.exp (-1) := h2
      _ = C * (k₀.factorial : ℝ) / Real.exp (-1) * (max ‖δ‖ 1) ^ N := by ring
  have hcontr : M ≤ C * (k₀.factorial : ℝ) / Real.exp (-1) := hle_n.trans hdiv
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hpos_term : 0 < (k₀.factorial : ℝ) / Real.exp (-1) := by positivity
  have h_eq : (C + 1) * (k₀.factorial : ℝ) / Real.exp (-1) =
      C * (k₀.factorial : ℝ) / Real.exp (-1) + (k₀.factorial : ℝ) / Real.exp (-1) := by ring
  dsimp [M] at hcontr
  linarith [hcontr, h_eq, hpos_term]

/-- Explicit disproof of Corollary 7 at $\lambda = 0, x = 1, \delta = 1, s = 1$. -/
theorem cor7_disproof_zero :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
        newDegBellPoly 0 1 n) ∧
      degPolyExp 0 1 1 1 ≠ cDegExp 0 1 1 *
        ∑' n : ℕ, Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) * newDegBellPoly 0 1 n := by
  have hns := cor7_disproof_zero_forall_delta (δ := 1) (by norm_num)
  refine ⟨hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns, mul_zero]
  exact standingHypotheses_nonvacuous.1.2.2.2.2.2.2.1

/-- Disproof of Corollary 7 at $\lambda = -1, x = 1 / 2, s = 1$ for every $\delta \in \mathbb{C}$
with $\mathrm{Re}(\delta) > 0$. -/
theorem cor7_disproof_neg_one_forall_delta {δ : ℂ} (hδ : 0 < δ.re) :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / δ ^ ((1 : ℂ) + n) *
      newDegBellPoly (-1) (1 / 2) n) := by
  intro hs
  obtain ⟨C, _, hC⟩ := summable_norm_bound_of_cor7_summable hδ hs
  let g : ℂ → ℂ := fun t ↦ ∑' n : ℕ, newDegBellPoly (-1) (1 / 2) n * t ^ n / (n.factorial : ℂ)
  have hg_an : AnalyticOnNhd ℂ g univ := entire_of_newDegBellPoly_bound hC
  have hsp : (-1 : ℂ) = 0 ∨ 1 + (-1 : ℂ) * (1 / 2) ∈ Complex.slitPlane :=
    Or.inr (one_add_mul_mem_slitPlane_of_norm_lt_one (by norm_num))
  obtain ⟨r, hr_pos, hr_sum⟩ := hasSum_newDegBellPoly hsp
  have hne_nhds : ∀ᶠ t : ℂ in 𝓝 0, 1 - (1 / 2 : ℂ) * Complex.exp t ≠ 0 := by
    have hc : Continuous (fun t : ℂ ↦ 1 - (1 / 2 : ℂ) * Complex.exp t) := by fun_prop
    have ht := hc.tendsto 0
    have h0 : 1 - (1 / 2 : ℂ) * Complex.exp 0 = 1 / 2 := by norm_num
    rw [h0] at ht
    exact ht.eventually (isOpen_ne.mem_nhds (by norm_num))
  have hprod_ev : (fun t : ℂ ↦ (1 - (1 / 2 : ℂ) * Complex.exp t) * g t) =ᶠ[𝓝 0]
      fun _ ↦ (1 / 2 : ℂ) := by
    have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr_pos
    filter_upwards [hball, hne_nhds] with t ht hne
    have hgt : g t = cDegExp (-1) 1 ((1 / 2 : ℂ) * Complex.exp t) * (cDegExp (-1) 1 (1 / 2))⁻¹ :=
      (hr_sum t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).tsum_eq
    rw [hgt, cDegExp_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
      cDegExp_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)]
    have hneg1 : (1 : ℂ) / (-1 : ℂ) = (-1 : ℂ) := by norm_num
    rw [hneg1, Complex.cpow_neg_one, Complex.cpow_neg_one, inv_inv]
    have hmul_eq : 1 - (1 / 2 : ℂ) * Complex.exp t =
        1 + (-1 : ℂ) * ((1 / 2 : ℂ) * Complex.exp t) := by ring
    rw [← hmul_eq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    norm_num
  have hLHS_an : AnalyticOnNhd ℂ (fun t : ℂ ↦ (1 - (1 / 2 : ℂ) * Complex.exp t) * g t) univ := by
    have hexp : AnalyticOnNhd ℂ Complex.exp univ :=
      Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ
    have hfac : AnalyticOnNhd ℂ (fun t : ℂ ↦ 1 - (1 / 2 : ℂ) * Complex.exp t) univ :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul hexp)
    exact hfac.mul hg_an
  have heqOn := hLHS_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ (0 : ℂ)) hprod_ev
  have hlog2 : (1 - (1 / 2 : ℂ) * Complex.exp ((Real.log 2 : ℝ) : ℂ)) *
      g ((Real.log 2 : ℝ) : ℂ) = 1 / 2 := heqOn (mem_univ ((Real.log 2 : ℝ) : ℂ))
  have hexp_log2 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp_log2] at hlog2
  norm_num at hlog2

/-- Explicit disproof of Corollary 7 at $\lambda = -1, x = 1 / 2, \delta = 1, s = 1$. -/
theorem cor7_disproof_neg_one :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
        newDegBellPoly (-1) (1 / 2) n) ∧
      degPolyExp (-1) (1 / 2) 1 1 ≠ cDegExp (-1) 1 (1 / 2) *
        ∑' n : ℕ, Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
          newDegBellPoly (-1) (1 / 2) n := by
  have hns := cor7_disproof_neg_one_forall_delta (δ := 1) (by norm_num)
  refine ⟨hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns, mul_zero]
  have hs := hasSum_degPolyExp forall_add_ne_zero_one
    (lam := (-1 : ℂ)) (x := (1 / 2 : ℂ)) (s := 1) (Or.inl (Or.inr (by norm_num)))
  have hre := Complex.hasSum_re hs
  have hterm : ∀ n : ℕ,
      (degenerateDescFactorial (-1 : ℂ) 1 n * (1 / 2 : ℂ) ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + 1) ^ (1 : ℂ))).re =
      (1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) := fun n ↦ by
    have hdesc : degenerateDescFactorial (-1 : ℂ) 1 n = (n.factorial : ℂ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hdesc, Complex.cpow_one]
    have halg : (n.factorial : ℂ) * (1 / 2 : ℂ) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + 1)) =
        (((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      field_simp [hfac]
    rw [halg, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hle : ∑ k ∈ ({0} : Finset ℕ), (1 / 2 : ℝ) ^ k / ((k : ℝ) + 1) ≤
      (degPolyExp (-1) (1 / 2) 1 1).re := by
    rw [← hre.tsum_eq]
    exact hre.summable.sum_le_tsum {0} (fun _ _ ↦ by positivity)
  have hpos : 1 ≤ (degPolyExp (-1) (1 / 2) 1 1).re := by simpa using hle
  intro h0
  rw [h0, Complex.zero_re] at hpos
  linarith

/-- Disproof of Corollary 7 at $\lambda = 2, x = 1 / 4, s = 1$ for every $\delta \in \mathbb{C}$
with $\mathrm{Re}(\delta) > 0$. -/
theorem cor7_disproof_two_forall_delta {δ : ℂ} (hδ : 0 < δ.re) :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / δ ^ ((1 : ℂ) + n) *
      newDegBellPoly 2 (1 / 4) n) := by
  intro hs
  obtain ⟨C, _, hC⟩ := summable_norm_bound_of_cor7_summable hδ hs
  let g : ℂ → ℂ := fun t ↦ ∑' n : ℕ, newDegBellPoly 2 (1 / 4) n * t ^ n / (n.factorial : ℂ)
  have hg_an : AnalyticOnNhd ℂ g univ := entire_of_newDegBellPoly_bound hC
  have hsp : (2 : ℂ) = 0 ∨ 1 + (2 : ℂ) * (1 / 4) ∈ Complex.slitPlane :=
    Or.inr (one_add_mul_mem_slitPlane_of_norm_lt_one (by norm_num))
  obtain ⟨r, hr_pos, hr_sum⟩ := hasSum_newDegBellPoly hsp
  have hre_nhds : ∀ᶠ t : ℂ in 𝓝 0, 0 < (1 + (1 / 2 : ℂ) * Complex.exp t).re := by
    have hc : Continuous (fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t).re) := by fun_prop
    have ht := hc.tendsto 0
    have h0 : (1 + (1 / 2 : ℂ) * Complex.exp 0).re = 3 / 2 := by norm_num
    rw [h0] at ht
    exact ht.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hprod_ev : (fun t : ℂ ↦ (g t) ^ 2) =ᶠ[𝓝 0]
      fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t) / (3 / 2 : ℂ) := by
    have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr_pos
    filter_upwards [hball, hre_nhds] with t ht hre
    have hgt : g t = cDegExp 2 1 ((1 / 4 : ℂ) * Complex.exp t) * (cDegExp 2 1 (1 / 4))⁻¹ :=
      (hr_sum t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).tsum_eq
    rw [hgt, cDegExp_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      cDegExp_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), mul_pow, inv_pow]
    have hne1 : 1 + 2 * ((1 / 4 : ℂ) * Complex.exp t) ≠ 0 := fun h ↦ by
      have h0 : 1 + (1 / 2 : ℂ) * Complex.exp t = 0 := by linear_combination h
      rw [h0, Complex.zero_re] at hre
      linarith
    have hne2 : (1 + (2 : ℂ) * (1 / 4)) ≠ 0 := by norm_num
    have hsq1' : ((1 + 2 * ((1 / 4 : ℂ) * Complex.exp t)) ^ (1 / (2 : ℂ))) ^ 2 =
        1 + (1 / 2 : ℂ) * Complex.exp t := by
      rw [sq, ← Complex.cpow_add _ _ hne1, show (1 / (2 : ℂ)) + (1 / (2 : ℂ)) = 1 by norm_num,
        Complex.cpow_one]
      ring
    have hsq2' : ((1 + (2 : ℂ) * (1 / 4)) ^ (1 / (2 : ℂ))) ^ 2 = (3 / 2 : ℂ) := by
      rw [sq, ← Complex.cpow_add _ _ hne2, show (1 / (2 : ℂ)) + (1 / (2 : ℂ)) = 1 by norm_num,
        Complex.cpow_one]
      norm_num
    rw [hsq1', hsq2']
    ring
  have hLHS_an : AnalyticOnNhd ℂ (fun t : ℂ ↦ (g t) ^ 2) univ := hg_an.pow 2
  have hexp_an : AnalyticOnNhd ℂ Complex.exp univ :=
    Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ
  have hRHS_an : AnalyticOnNhd ℂ
      (fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t) / (3 / 2 : ℂ)) univ :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul hexp_an)).div_const
  have heqOn := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    isPreconnected_univ (mem_univ (0 : ℂ)) hprod_ev
  let t₀ : ℂ := ((Real.log 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I
  have hexp_t₀ : Complex.exp t₀ = -2 := by
    dsimp [t₀]
    rw [Complex.exp_add_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hgt₀ : g t₀ = 0 := by
    have hval := heqOn (mem_univ t₀)
    dsimp only at hval
    rw [hexp_t₀] at hval
    norm_num at hval
    exact hval
  have hderiv_eq : deriv (fun t : ℂ ↦ (g t) ^ 2) t₀ =
      deriv (fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t) / (3 / 2 : ℂ)) t₀ := by
    congr 1
    ext t
    exact heqOn (mem_univ t)
  have hg_diff : DifferentiableAt ℂ g t₀ := (hg_an t₀ (mem_univ t₀)).differentiableAt
  have hLHS_deriv : deriv (fun t : ℂ ↦ (g t) ^ 2) t₀ = 0 := by
    change deriv (g ^ 2) t₀ = 0
    rw [deriv_pow hg_diff 2, hgt₀]
    simp
  have hRHS_deriv : deriv (fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t) / (3 / 2 : ℂ)) t₀ =
      -(2 / 3 : ℂ) := by
    have hd : HasDerivAt (fun t : ℂ ↦ (1 + (1 / 2 : ℂ) * Complex.exp t) / (3 / 2 : ℂ))
        (((1 / 2 : ℂ) * Complex.exp t₀) / (3 / 2 : ℂ)) t₀ := by
      have he : HasDerivAt (fun t : ℂ ↦ 1 + (1 / 2 : ℂ) * Complex.exp t)
          ((1 / 2 : ℂ) * Complex.exp t₀) t₀ := by
        simpa using ((Complex.hasDerivAt_exp t₀).const_mul (1 / 2 : ℂ)).const_add (1 : ℂ)
      exact he.div_const (3 / 2 : ℂ)
    rw [hd.deriv, hexp_t₀]
    norm_num
  rw [hLHS_deriv, hRHS_deriv] at hderiv_eq
  norm_num at hderiv_eq

/-- Explicit disproof of Corollary 7 at $\lambda = 2, x = 1 / 4, \delta = 1, s = 1$. -/
theorem cor7_disproof_two :
    ¬ Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
        newDegBellPoly 2 (1 / 4) n) ∧
      degPolyExp 2 (1 / 4) 1 1 ≠ cDegExp 2 1 (1 / 4) *
        ∑' n : ℕ, Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
          newDegBellPoly 2 (1 / 4) n := by
  have hns := cor7_disproof_two_forall_delta (δ := 1) (by norm_num)
  refine ⟨hns, ?_⟩
  rw [tsum_eq_zero_of_not_summable hns, mul_zero]
  intro h0
  have hmul := mul_degPolyExp_one_one (lam := (2 : ℂ)) (x := (1 / 4 : ℂ))
    (Or.inl (Or.inr (by norm_num)))
  rw [h0, mul_zero, cDegExp_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)] at hmul
  have hval : (3 / 2 : ℂ) * (3 / 2 : ℂ) ^ (1 / (2 : ℂ)) = 1 := by
    rw [show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by norm_num,
      show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num] at hmul
    linear_combination -hmul
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) hval
  have hne : (3 / 2 : ℂ) ≠ 0 := by norm_num
  have hcp : ((3 / 2 : ℂ) ^ (1 / (2 : ℂ))) ^ 2 = (3 / 2 : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ hne, show (1 / (2 : ℂ)) + (1 / (2 : ℂ)) = 1 by norm_num,
      Complex.cpow_one]
  rw [mul_pow, hcp] at hsq
  norm_num at hsq

/-- Universally quantified refutation of Corollary 7 (`main.tex:350-355`, Eq. (38)) under
all standing and local regularity hypotheses (`0 < δ.re`, `0 < s.re`, `lam ≠ 0`, `x ≠ 0`,
`‖lam * x‖ < 1`, and `1 + lam * x ∈ Complex.slitPlane`). -/
theorem corollary7_false :
    ¬ (∀ (lam x δ s : ℂ),
        0 < δ.re → 0 < s.re → lam ≠ 0 → x ≠ 0 → ‖lam * x‖ < 1 →
        1 + lam * x ∈ Complex.slitPlane →
        Summable (fun n : ℕ ↦ Ring.choose (-s) n / δ ^ (s + n) * newDegBellPoly lam x n) ∧
          degPolyExp lam x δ s = cDegExp lam 1 x *
            ∑' n : ℕ, Ring.choose (-s) n / δ ^ (s + n) * newDegBellPoly lam x n) := by
  intro h
  have h1 := h (-1) (1 / 2) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (one_add_mul_mem_slitPlane_of_norm_lt_one (by norm_num))
  exact cor7_disproof_neg_one.1 h1.1

end Corollary7Disproofs

/-! ### 3. Counterexamples for Case (1) repairs and omitted convergence domains -/

section AdditionalCounterexamples

/-- Counterexample showing the printed formula at `main.tex:502` (missing factor `x` in the
second numerator) fails at `lam = 1, x = 1 / 2, p = 2`: printed RHS is `2 / 9`, while
`newDegBellPoly 1 (1 / 2) 2 = 1 / 3`. -/
theorem line502_counterexample :
    newDegBellPoly 1 (1 / 2) 2 = 1 / 3 ∧
      ((1 / 2 : ℂ) * (cDegExp 1 1 (1 / 2))⁻¹ / (1 + 1 * (1 / 2 : ℂ))) *
          degPolyExp 1 (1 / 2) 1 (1 - (2 : ℂ)) -
        (1 / (1 + 1 * (1 / 2 : ℂ))) *
          ∑ l ∈ Finset.range (2 - 1), ((2 - 1).choose l : ℂ) *
            newDegBellPoly 1 (1 / 2) (l + 1) = 2 / 9 ∧
      (1 / 3 : ℂ) ≠ 2 / 9 := by
  have hsp : (1 : ℂ) = 0 ∨ 1 + (1 : ℂ) * (1 / 2) ∈ Complex.slitPlane :=
    Or.inr (one_add_mul_mem_slitPlane_of_norm_lt_one (by norm_num))
  have hbel1 : newDegBellPoly 1 (1 / 2) 1 = 1 / 3 := by
    rw [newDegBellPoly_eq_sum hsp 1, Finset.sum_range_succ, Finset.sum_range_one]
    have hs0 : Nat.stirlingSecond 1 0 = 0 := rfl
    have hs1 : Nat.stirlingSecond 1 1 = 1 := rfl
    rw [hs0, hs1, degenerateDescFactorial_zero, degenerateDescFactorial_one]
    norm_num
  have hbel2 : newDegBellPoly 1 (1 / 2) 2 = 1 / 3 := by
    rw [newDegBellPoly_eq_sum hsp 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hs0 : Nat.stirlingSecond 2 0 = 0 := rfl
    have hs1 : Nat.stirlingSecond 2 1 = 1 := rfl
    have hs2 : Nat.stirlingSecond 2 2 = 1 := rfl
    rw [hs0, hs1, hs2, degenerateDescFactorial_zero, degenerateDescFactorial_one,
      degenerateDescFactorial_two]
    norm_num
  have hdeg : degPolyExp 1 (1 / 2) 1 (1 - (2 : ℂ)) = 2 := by
    rw [show (1 - (2 : ℂ)) = -((1 : ℕ) : ℂ) by norm_num]
    have hd := degPolyExp_neg_nat (lam := (1 : ℂ)) (x := (1 / 2 : ℂ)) (δ := 1) (by norm_num) 1
      (Or.inl (Or.inr (by norm_num)))
    rw [hd, Finset.sum_range_succ, Finset.sum_range_one]
    have hc : cDegExp 1 1 (1 / 2) = 3 / 2 := by
      rw [cDegExp_of_ne_zero (by norm_num : (1 : ℂ) ≠ 0)]
      norm_num
    rw [hc, newDegBellPoly_zero_nat (Or.inr (by norm_num)), hbel1]
    norm_num
  have hc_inv : (cDegExp 1 1 (1 / 2))⁻¹ = 2 / 3 := by
    rw [cDegExp_of_ne_zero (by norm_num : (1 : ℂ) ≠ 0)]
    norm_num
  refine ⟨hbel2, ?_, by norm_num⟩
  rw [Finset.sum_range_one, hc_inv, hdeg, hbel1]
  norm_num

/-- Counterexample showing the printed formula at `main.tex:554` (wrong summation range
`0 ≤ l ≤ p` instead of `1 ≤ l ≤ p + 1`) fails at `lam = 0, n = 2, p = 1` (and also at
`lam = 1, n = 2, p = 1`). -/
theorem line554_counterexample :
    (∑ k ∈ Finset.range 2, degenerateDescFactorial (0 : ℚ) (k : ℚ) 1 = 1 ∧
      (1 / ((1 : ℚ) + 1)) * ∑ l ∈ Finset.range 2,
        ((2 : ℕ).choose l : ℚ) * degenerateDescFactorial (0 : ℚ) 2 l *
          Bernoulli.degenerateBernoulliNum (0 : ℚ) (1 + 1 - l) = -11 / 12 ∧
      (1 : ℚ) ≠ -11 / 12) ∧
    (∑ k ∈ Finset.range 2, degenerateDescFactorial (1 : ℚ) (k : ℚ) 1 = 1 ∧
      (1 / ((1 : ℚ) + 1)) * ∑ l ∈ Finset.range 2,
        ((2 : ℕ).choose l : ℚ) * degenerateDescFactorial (1 : ℚ) 2 l *
          Bernoulli.degenerateBernoulliNum (1 : ℚ) (1 + 1 - l) = 0 ∧
      (1 : ℚ) ≠ 0) := by
  have hb01 : Bernoulli.degenerateBernoulliNum (0 : ℚ) 1 = -1 / 2 := by
    rw [Bernoulli.degenerateBernoulliNum_one]; norm_num
  have hb02 : Bernoulli.degenerateBernoulliNum (0 : ℚ) 2 = 1 / 6 := by
    rw [Bernoulli.degenerateBernoulliNum_two]; norm_num
  have hb11 : Bernoulli.degenerateBernoulliNum (1 : ℚ) 1 = 0 := by
    rw [Bernoulli.degenerateBernoulliNum_one]; norm_num
  have hb12 : Bernoulli.degenerateBernoulliNum (1 : ℚ) 2 = 0 := by
    rw [Bernoulli.degenerateBernoulliNum_two]; norm_num
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hb01, hb02]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [degenerateDescFactorial_one]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [degenerateDescFactorial_zero, degenerateDescFactorial_one, hb11, hb12]

/-- Counterexample showing the printed display at `main.tex:225` (constant `x` inside the
integrand instead of `t`) fails at `lam = 0, δ = 1, p = 0, x = 1`: printed RHS equals
`Complex.exp 1`, whereas `degPolyExp 0 1 1 1 = Complex.exp 1 - 1`. -/
theorem line225_typo_counterexample :
    ((1 : ℂ) ^ (-(1 : ℂ))) *
        (∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((1 : ℂ) - 1) * degPolyExp 0 1 1 0) = Complex.exp 1 ∧
      degPolyExp 0 1 1 1 = Complex.exp 1 - 1 ∧
      Complex.exp 1 ≠ Complex.exp 1 - 1 := by
  have hpe0 : degPolyExp 0 1 1 0 = Complex.exp 1 := by
    rw [degPolyExp_zero_exp forall_add_ne_zero_one (Or.inl (Or.inl rfl)), cDegExp_zero_left,
      one_mul]
  have hpe1 : degPolyExp 0 1 1 1 = Complex.exp 1 - 1 :=
    standingHypotheses_nonvacuous.1.2.2.2.2.2.1
  refine ⟨?_, hpe1, fun h ↦ one_ne_zero (by linear_combination h)⟩
  rw [hpe0]
  simp

/-- Divergence of Theorem 1's series outside `‖lam * x‖ < 1`: at `lam = -1, x = 2, δ = 1`,
the series fails to converge and the naive LHS `= 0` differs from `incompleteDegGamma (-1) 1 2
= (Real.log 3 : ℂ) ≠ 0`. -/
theorem thm1_divergence_counterexample :
    ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial (-1 : ℂ) 1 n * (-2 : ℂ) ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + 1) ^ (1 : ℂ))) ∧
      (2 : ℂ) ^ (1 : ℂ) * degPolyExp (-1) (-2) 1 1 ≠ incompleteDegGamma (-1) 1 2 ∧
      incompleteDegGamma (-1) 1 2 = (Real.log 3 : ℂ) := by
  have hdesc : ∀ n : ℕ, degenerateDescFactorial (-1 : ℂ) 1 n = (n.factorial : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  have hns : ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial (-1 : ℂ) 1 n * (-2 : ℂ) ^ n /
      ((n.factorial : ℂ) * ((n : ℂ) + 1) ^ (1 : ℂ))) := by
    intro hs
    have hnorm : Tendsto (fun n : ℕ ↦ ‖degenerateDescFactorial (-1 : ℂ) 1 n * (-2 : ℂ) ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + 1) ^ (1 : ℂ))‖) atTop (𝓝 0) := by
      have ht := hs.tendsto_cofinite_zero.comp
        (tendsto_id.mono_left Nat.cofinite_eq_atTop.symm.le)
      simpa using ht.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 one_pos
    let k : ℕ := max N 1
    have hk := hN k (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdesc, Complex.cpow_one] at hk
    have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hterm : (k.factorial : ℂ) * (-2 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + 1)) =
        (-2 : ℂ) ^ k / ((k : ℂ) + 1) := by field_simp [hk_fac]
    have hk_norm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    rw [hterm, norm_div, norm_pow, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
      hk_norm] at hk
    have hk1_all : ∀ m : ℕ, (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := fun m ↦ by
      induction m with
      | zero => norm_num
      | succ m ihm =>
        rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        · have hm2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
            have := Nat.one_le_iff_ne_zero.mpr hm0
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) this
          calc ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 := by push_cast; ring
            _ ≤ (2 : ℝ) ^ m + 1 := by linarith
            _ ≤ (2 : ℝ) ^ m + (2 : ℝ) ^ m := by linarith
            _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    have hge1 : 1 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) := (one_le_div (by positivity)).mpr (hk1_all k)
    linarith
  have hpe_zero : degPolyExp (-1) (-2) 1 1 = 0 := by
    rw [degPolyExp_of_forall_add_ne_zero _ _ forall_add_ne_zero_one]
    exact tsum_eq_zero_of_not_summable hns
  have hgam : incompleteDegGamma (-1) 1 2 = (Real.log 3 : ℂ) := by
    rw [incompleteDegGamma_def]
    have hcongr : ∫ t in (0 : ℝ)..2, (t : ℂ) ^ ((1 : ℂ) - 1) * cDegExp (-1) 1 (-t : ℂ) =
        ∫ t in (0 : ℝ)..2, (((1 + t)⁻¹ : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [sub_self, Complex.cpow_zero, one_mul]
      rw [cDegExp_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
        show (1 : ℂ) / (-1 : ℂ) = -1 by norm_num, Complex.cpow_neg_one]
      have halg : (1 : ℂ) + (-1 : ℂ) * (-t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [halg, ← Complex.ofReal_inv]
    rw [hcongr, intervalIntegral.integral_ofReal]
    have hlog : ∫ t in (0 : ℝ)..2, (1 + t)⁻¹ = Real.log 3 := by
      have hid := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u⁻¹) (1 : ℝ) (a := 0)
        (b := 2)
      rw [add_zero] at hid
      have h3 : (1 + 2 : ℝ) = 3 := by norm_num
      rw [h3] at hid
      have hlog_calc : ∫ u in (1 : ℝ)..3, u⁻¹ = Real.log 3 := by
        rw [integral_inv_of_pos (by norm_num) (by norm_num), div_one]
      linarith [hid, hlog_calc]
    rw [hlog]
  refine ⟨hns, ?_, hgam⟩
  rw [hpe_zero, mul_zero, hgam]
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.ofReal_re] at hre
  have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Divergence of the degenerate Lerch/Hurwitz/Riemann zeta series at
`lam = -1, x = 1, s = 2, δ = 1` (`0 < δ.re`, `1 < s.re`). -/
theorem degLerchZeta_divergence_neg_one :
    ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial (-1 : ℂ) 1 n * (1 : ℂ) ^ n /
      ((n : ℂ) + 1) ^ (2 : ℂ)) := by
  intro hs
  have hnorm : Tendsto (fun n : ℕ ↦ ‖degenerateDescFactorial (-1 : ℂ) 1 n * (1 : ℂ) ^ n /
      ((n : ℂ) + 1) ^ (2 : ℂ)‖) atTop (𝓝 0) := by
    have ht := hs.tendsto_cofinite_zero.comp (tendsto_id.mono_left Nat.cofinite_eq_atTop.symm.le)
    simpa using ht.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 one_pos
  let k : ℕ := max N 5
  have hk := hN k (le_max_left _ _)
  have hdesc : ∀ m : ℕ, degenerateDescFactorial (-1 : ℂ) 1 m = (m.factorial : ℂ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  have hk_norm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdesc, one_pow, mul_one,
    Complex.cpow_ofNat, norm_div, Complex.norm_natCast, norm_pow, hk_norm] at hk
  have hfac_ge : ∀ m : ℕ, 5 ≤ m → ((m + 1) ^ 2 : ℕ) ≤ m.factorial := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [Nat.factorial_succ]
      have hsq : (m + 2) ^ 2 ≤ (m + 1) * (m + 1) ^ 2 := by nlinarith
      exact hsq.trans (Nat.mul_le_mul_left (m + 1) ih)
  have hge1 : 1 ≤ (k.factorial : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [one_le_div (by positivity)]
    exact_mod_cast hfac_ge k (le_max_right _ _)
  linarith

/-- Divergence of the degenerate Lerch zeta series outside `‖x‖ ≤ 1` when `lam = 0`:
at `lam = 0, x = 2, s = 2, δ = 1` (`0 < δ.re`, `1 < s.re`), the series diverges. -/
theorem degLerchZeta_divergence_zero_outside_disk :
    ¬ Summable (fun n : ℕ ↦ degenerateDescFactorial (0 : ℂ) 1 n * (2 : ℂ) ^ n /
      ((n : ℂ) + 1) ^ (2 : ℂ)) := by
  intro hs
  have hnorm : Tendsto (fun n : ℕ ↦ ‖degenerateDescFactorial (0 : ℂ) 1 n * (2 : ℂ) ^ n /
      ((n : ℂ) + 1) ^ (2 : ℂ)‖) atTop (𝓝 0) := by
    have ht := hs.tendsto_cofinite_zero.comp (tendsto_id.mono_left Nat.cofinite_eq_atTop.symm.le)
    simpa using ht.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 one_pos
  let k : ℕ := max N 6
  have hk := hN k (le_max_left _ _)
  have hk_norm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), degenerateDescFactorial_zero_left,
    one_pow, one_mul, Complex.cpow_ofNat, norm_div, norm_pow, norm_pow,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, hk_norm] at hk
  have hpow_ge : ∀ m : ℕ, 6 ≤ m → (m + 1) ^ 2 ≤ 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hm6 : 6 ≤ m := hm
      nlinarith [show (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 by nlinarith, pow_succ 2 m]
  have hge1 : 1 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
    rw [one_le_div (by positivity)]
    exact_mod_cast hpow_ge k (le_max_right _ _)
  linarith

/-- Strengthened refutation of Corollary 7 (`main.tex:350-355`, Eq. (38)) even when all four
parameters are restricted to positive real numbers ($\lambda, x, \delta, s > 0$) satisfying
$|\lambda x| < 1$ and $1 + \lambda x > 0$. -/
theorem corollary7_real_false :
    ¬ (∀ (lam x δ s : ℝ),
        0 < lam → 0 < x → 0 < δ → 0 < s → |lam * x| < 1 → 0 < 1 + lam * x →
        Summable (fun n : ℕ ↦
          Ring.choose (-(s : ℂ)) n / (δ : ℂ) ^ ((s : ℂ) + n) *
            newDegBellPoly (lam : ℂ) (x : ℂ) n) ∧
          degPolyExp (lam : ℂ) (x : ℂ) (δ : ℂ) (s : ℂ) =
            cDegExp (lam : ℂ) 1 (x : ℂ) *
              ∑' n : ℕ, Ring.choose (-(s : ℂ)) n / (δ : ℂ) ^ ((s : ℂ) + n) *
                newDegBellPoly (lam : ℂ) (x : ℂ) n) := by
  intro h
  have h1 := h 2 (1 / 4) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hns : Summable (fun n : ℕ ↦ Ring.choose (-1 : ℂ) n / (1 : ℂ) ^ ((1 : ℂ) + n) *
      newDegBellPoly 2 (1 / 4) n) := by
    simpa using h1.1
  exact cor7_disproof_two.1 hns

/-- Divergence counterexample for `main.tex:157` ($\lim_{x \to \infty} d_\lambda(\delta, x) =
\Gamma_{-\lambda}(\delta)$) when $\lambda < 0$ and $\mathrm{Re}(\delta) \ge (-\lambda)^{-1}$:
at $\lambda = -1, \delta = 1$, we have $d_{-1}(1, x) = \ln(1 + x)$ for all $x \ge 0$, which tends
to $+\infty$ as $x \to \infty$. -/
theorem line157_divergence_counterexample :
    (∀ x : ℝ, 0 ≤ x → incompleteDegGamma (-1 : ℂ) 1 x = (Real.log (1 + x) : ℂ)) ∧
      Tendsto (fun x : ℝ ↦ (incompleteDegGamma (-1 : ℂ) 1 x).re) atTop atTop := by
  have heval : ∀ x : ℝ, 0 ≤ x →
      incompleteDegGamma (-1 : ℂ) 1 x = (Real.log (1 + x) : ℂ) := fun x hx ↦ by
    rw [incompleteDegGamma_def]
    have hcongr : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ ((1 : ℂ) - 1) * cDegExp (-1) 1 (-t : ℂ) =
        ∫ t in (0 : ℝ)..x, (((1 + t)⁻¹ : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      simp only [sub_self, Complex.cpow_zero, one_mul]
      rw [cDegExp_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
        show (1 : ℂ) / (-1 : ℂ) = -1 by norm_num, Complex.cpow_neg_one]
      have halg : (1 : ℂ) + (-1 : ℂ) * (-t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [halg, ← Complex.ofReal_inv]
    rw [hcongr, intervalIntegral.integral_ofReal]
    have hid := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u⁻¹) (1 : ℝ) (a := 0) (b := x)
    rw [add_zero] at hid
    have hlog : ∫ u in (1 : ℝ)..(1 + x), u⁻¹ = Real.log (1 + x) := by
      rw [integral_inv_of_pos (by norm_num) (by linarith), div_one]
    rw [← hid] at hlog
    rw [hlog]
  refine ⟨heval, ?_⟩
  have hcongr : (fun x : ℝ ↦ (incompleteDegGamma (-1 : ℂ) 1 x).re) =ᶠ[atTop]
      fun x : ℝ ↦ Real.log (1 + x) :=
    Filter.Eventually.mono (Filter.eventually_ge_atTop (0 : ℝ)) fun x hx ↦ by
      dsimp only
      rw [heval x hx, Complex.ofReal_re]
  exact Tendsto.congr' hcongr.symm
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))

end AdditionalCounterexamples

end Papers.arxiv_2002_02665
