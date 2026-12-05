module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_01740.Model1b
public import Papers.arxiv_2006_01740.Sensitivity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Benchmark Admissibility and Numerical Evaluation (`arXiv:2006.01740v1`, Sections 3–5)

Formalization under standard Lean axioms of the Table 1 numerical benchmark instances and
sensitivity comparisons in Sections 3–5 of Roul, Maity, Kar, and Maiti (`arXiv:2006.01740v1`),
simultaneously establishing non-vacuity (joint satisfiability of all hypotheses on concrete
intended-domain instances):
- `benchmark_model1b_admissible`: admissibility `IsAdmissibleTrajectory` of `(x1b, u1b)` for the
  zero-breakability benchmark `benchmarkProblem 0` (Section 3.2, Table 3), together with exact
  evaluation `closedFormProfit1b (benchmarkProblem 0) = 118396445 / 625`.
- `benchmark_model1a_admissible_of_params`: general admissibility criterion combining the elliptic
  maximum principle (`f_{1a}(t) \le 0`) with exponential lower bounds for `u_{1a}(t)`.
- `benchmark_model1a_002_admissible` and `benchmark_model1a_011_admissible`: admissibility of
  `(x1a, u1a)` on `benchmarkProblem (1 / 50)` (`b_1 = 0.02`, Section 3.1, Table 2) and
  `benchmarkProblem (11 / 100)` (`b_1 = 0.11`, Section 4, Table 4).
- `benchmark_profit_strict_ordering`: strict ordering of optimal total profits
  `J_{\max}(b_1 = 0.11) < J_{\max}(b_1 = 0.02) < J_{\max}(b_1 = 0)` on the Table 1 benchmark.

## Main declarations

- `benchmark_demand_nonneg`: non-negativity of the quadratic demand rate on `[0, 12]`.
- `benchmark_model1b_admissible`, `benchmark_model1b_profit_exact`: admissibility and exact
  rational optimal profit for Model-1b on Table 1.
- `benchmark_model1a_admissible_of_params`: sufficient conditions for Model-1a admissibility.
- `benchmark_model1a_002_admissible`, `benchmark_model1a_011_admissible`: admissibility for
  `b_1 = 0.02` and `b_1 = 0.11`.
- `benchmark_profit_strict_ordering`: strict decrease of optimal benchmark profit as `b_1` grows
  from `0` to `0.02` to `0.11`.

## Source correspondence

- Section 3 (`Numerical Experiments`, Tables 1–3), Section 4 (`Sensitivity Analysis`, Tables 4–5),
  and Section 5 (`Discussion`) in `PAPER_05_300617.tex` (`arXiv:2006.01740v1`).

## Formalization notes

- Section 3.2 (line 339) reports `$247007.30` for Model-1b (`b_1 = 0`) and `$180913.30` for Model-1a
  (`b_1 = 0.02`), whereas verbatim Equation (29) evaluates to `62482233 / 250 = 249928.932` and
  the exact integrals are `118396445 / 625 = 189434.312` and `≈ 180853.2794`. See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-- Quadratic demand `d(t) = 7 + 4 t + 2 t^2` is strictly positive on `[0, 12]` for Table 1. -/
theorem benchmark_demand_nonneg (b1 : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 12) :
    0 ≤ demand (benchmarkProblem b1) t := by
  rw [demand_def, benchmarkProblem_def]
  have ht0 : 0 ≤ t := ht.1
  nlinarith [sq_nonneg t]

/-- Admissibility of the closed-form Model-1b solution `(x1b, u1b)` on the Table 1 benchmark
(`b_1 = 0`). -/
theorem benchmark_model1b_admissible :
    IsAdmissibleTrajectory (benchmarkProblem 0)
      (x1b (benchmarkProblem 0)) (u1b (benchmarkProblem 0)) := by
  refine ⟨contDiff_x1b _, model1b_x1b_zero _, model1b_x1b_T _, fun t ht ↦ ?_⟩
  have hT : (benchmarkProblem 0).T = 12 := rfl
  rw [hT] at ht
  refine ⟨?_, ?_, ?_⟩
  · have h := model1b_u1b_eq_deriv (benchmarkProblem 0) rfl t
    linarith
  · have hfac : x1b (benchmarkProblem 0) t = t * (12 - t) * (81 / 10 + 19 / 30 * t) := by
      rw [x1b_def, B1b_def, benchmarkProblem_def]
      norm_num
      ring
    rw [hfac]
    have ht1 : 0 ≤ t := ht.1
    have ht2 : 0 ≤ 12 - t := sub_nonneg.mpr ht.2
    have ht3 : 0 ≤ 81 / 10 + 19 / 30 * t := by linarith
    exact mul_nonneg (mul_nonneg ht1 ht2) ht3
  · have hu_eq : u1b (benchmarkProblem 0) t = 521 / 5 + 3 * t + 1 / 10 * t ^ 2 := by
      rw [u1b_def, B1b_def, benchmarkProblem_def]
      norm_num
      ring
    rw [hu_eq]
    have ht1 : 0 ≤ t := ht.1
    nlinarith [sq_nonneg t]

/-- Exact rational value `118396445 / 625` (`189434.312`) of the optimal profit functional for
Model-1b on the Table 1 benchmark (`b_1 = 0`). -/
theorem benchmark_model1b_profit_exact :
    profitFunctional (benchmarkProblem 0)
      (x1b (benchmarkProblem 0)) (u1b (benchmarkProblem 0)) = 118396445 / 625 := by
  rw [model1b_profit_closed_form (benchmarkProblem 0)
      (by norm_num [benchmarkProblem_def]) (by norm_num [benchmarkProblem_def]) rfl,
    closedFormProfit1b_def, B1b_def, devCost_def, benchmarkProblem_def]
  norm_num

/-- Sufficient conditions for `(x1a P, u1a P)` to form an admissible trajectory on `[0, T]`:
non-positive forcing `f_{1a}(t) \le 0` on `[0, T]` (giving `x_{1a}(t) \ge 0` by the maximum
principle) together with linear lower-envelope positivity for `u_{1a}(t)`. -/
theorem benchmark_model1a_admissible_of_params (P : ProductionInventoryProblem)
    (hT : 0 < P.T) (hb1 : 0 < P.b1) (hbeta : 0 < P.beta10)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) P.T, f1a P t ≤ 0)
    (hA_nonneg : 0 ≤ A1_1a P)
    (hu0 : 0 ≤ 2 * A1_1a P * P.b1 - M1_1a P)
    (hu1 : 0 ≤ 2 * A1_1a P * P.b1 ^ 2 - M2_1a P) :
    IsAdmissibleTrajectory P (x1a P) (u1a P) := by
  have hx_c2 : ContDiff ℝ 2 (x1a P) := by
    have hfun : x1a P = fun s ↦
        A1_1a P * Real.exp (P.b1 * s) + B1_1a P * Real.exp (-P.b1 * s) -
          (a11 P + a22 P * s + a33 P * s ^ 2) / (2 * P.b1 ^ 2 * P.beta10) -
          a33 P / (P.b1 ^ 4 * P.beta10) := by
      ext s
      rw [x1a_def, f1a_def]
      ring
    rw [hfun]
    fun_prop
  have hx_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) P.T, 0 ≤ x1a P t := by
    refine model1_maximum_principle_nonneg P hT.le hb1.ne' hx_c2
      (model1a_x1a_zero P) (model1a_x1a_T P hb1.ne' hT.ne') fun t ht ↦ ?_
    rw [model1a_x1a_satisfies_ode P hb1.ne' hbeta.ne' t]
    exact hf t ht
  refine ⟨contDiff_x1a P, model1a_x1a_zero P, model1a_x1a_T P hb1.ne' hT.ne', fun t ht ↦ ?_⟩
  refine ⟨?_, hx_nonneg t ht, ?_⟩
  · have h := model1a_u1a_eq_deriv P hb1.ne' hbeta.ne' t
    linarith
  · have hexp : 1 + P.b1 * t ≤ Real.exp (P.b1 * t) := by
      linarith [Real.add_one_le_exp (P.b1 * t)]
    have hcoeff : 0 ≤ 2 * A1_1a P * P.b1 := by positivity
    have hmul : 2 * A1_1a P * P.b1 * (1 + P.b1 * t) ≤
        2 * A1_1a P * P.b1 * Real.exp (P.b1 * t) :=
      mul_le_mul_of_nonneg_left hexp hcoeff
    rw [u1a_def]
    have hlin : 0 ≤ (2 * A1_1a P * P.b1 - M1_1a P) +
        (2 * A1_1a P * P.b1 ^ 2 - M2_1a P) * t :=
      add_nonneg hu0 (mul_nonneg hu1 ht.1)
    linarith [show 2 * A1_1a P * P.b1 * (1 + P.b1 * t) - M1_1a P - M2_1a P * t =
      (2 * A1_1a P * P.b1 - M1_1a P) + (2 * A1_1a P * P.b1 ^ 2 - M2_1a P) * t by ring]

private lemma exp_024_bounds :
    (317776 / 250000 : ℝ) ≤ Real.exp (6 / 25 : ℝ) ∧
      Real.exp (6 / 25 : ℝ) ≤ (159176 / 125000 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 6 / 25 := by norm_num
  have hlow_sum := Real.sum_le_exp_of_nonneg hx0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlow_sum
  have hlow : (317776 / 250000 : ℝ) ≤ Real.exp (6 / 25 : ℝ) := by
    norm_num at hlow_sum
    linarith
  have hup_b := Real.exp_bound (x := (6 / 25 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hup_b
  rw [abs_le] at hup_b
  have hup : Real.exp (6 / 25 : ℝ) ≤ (159176 / 125000 : ℝ) := by
    norm_num at hup_b
    linarith
  exact ⟨hlow, hup⟩

private lemma A1_benchmark_002_ge :
    (18300 : ℝ) ≤ A1_1a (benchmarkProblem (1 / 50)) := by
  obtain ⟨hlow, hup⟩ := exp_024_bounds
  have hbT : (benchmarkProblem (1 / 50)).b1 * (benchmarkProblem (1 / 50)).T = 6 / 25 := by
    rw [benchmarkProblem_def]
    norm_num
  have hneg_bT : -(benchmarkProblem (1 / 50)).b1 * (benchmarkProblem (1 / 50)).T = -(6 / 25) := by
    linarith
  have hr0 : r0_1a (benchmarkProblem (1 / 50)) = 995795 / 2 := by
    rw [r0_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
    norm_num
  have hrT : rT_1a (benchmarkProblem (1 / 50)) = 801395 / 2 := by
    rw [rT_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
    norm_num
  have hexp_neg_up : Real.exp (-(6 / 25 : ℝ)) ≤ 250000 / 317776 := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by norm_num) hlow
    norm_num at h1 ⊢
    linarith
  have hexp_neg_low : 125000 / 159176 ≤ Real.exp (-(6 / 25 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (Real.exp_pos _) hup
    norm_num at h1 ⊢
    linarith
  have hden_pos : 0 < Real.exp (6 / 25 : ℝ) - Real.exp (-(6 / 25 : ℝ)) := by linarith
  have hden_le : Real.exp (6 / 25 : ℝ) - Real.exp (-(6 / 25 : ℝ)) ≤ 489 / 1000 := by linarith
  have hnum_ge : (8990 : ℝ) ≤
      801395 / 2 - (995795 / 2) * Real.exp (-(6 / 25 : ℝ)) := by
    nlinarith
  rw [A1_1a_def, hbT, hneg_bT, hr0, hrT, le_div_iff₀ hden_pos]
  nlinarith

/-- Admissibility of the closed-form Model-1a solution `(x1a, u1a)` on the Table 1 benchmark with
breakability `b_1 = 0.02 = 1 / 50` (Section 3.1, Table 2). -/
theorem benchmark_model1a_002_admissible :
    IsAdmissibleTrajectory (benchmarkProblem (1 / 50))
      (x1a (benchmarkProblem (1 / 50))) (u1a (benchmarkProblem (1 / 50))) := by
  have hA := A1_benchmark_002_ge
  refine benchmark_model1a_admissible_of_params (benchmarkProblem (1 / 50))
    (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def])
    (fun t ht ↦ ?_)
    (by linarith)
    (?_)
    (?_)
  · have hT : (benchmarkProblem (1 / 50)).T = 12 := rfl
    rw [hT] at ht
    have hf_eq : f1a (benchmarkProblem (1 / 50)) t =
        -841 / 1000 - 93 / 25 * t + 1 / 25 * t ^ 2 := by
      rw [f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      norm_num
      ring
    rw [hf_eq]
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t ≤ 12 := ht.2
    nlinarith
  · have hM1 : M1_1a (benchmarkProblem (1 / 50)) = 13019 / 20 := by
      rw [M1_1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      norm_num
    have hb1 : (benchmarkProblem (1 / 50)).b1 = 1 / 50 := rfl
    rw [hM1, hb1]
    linarith
  · have hM2 : M2_1a (benchmarkProblem (1 / 50)) = 10 := by
      rw [M2_1a_def, a22_def, a33_def, benchmarkProblem_def]
      norm_num
    have hb1 : (benchmarkProblem (1 / 50)).b1 = 1 / 50 := rfl
    rw [hM2, hb1]
    linarith

private lemma exp_132_bounds :
    (37 / 10 : ℝ) ≤ Real.exp (33 / 25 : ℝ) ∧ Real.exp (33 / 25 : ℝ) ≤ (377 / 100 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 33 / 25 := by norm_num
  have hlow_sum := Real.sum_le_exp_of_nonneg hx0 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlow_sum
  have hlow : (37 / 10 : ℝ) ≤ Real.exp (33 / 25 : ℝ) := by
    norm_num at hlow_sum
    linarith
  have hhalf := Real.exp_bound (x := (33 / 50 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hhalf
  rw [abs_le] at hhalf
  have hhalf_up : Real.exp (33 / 50 : ℝ) ≤ 97 / 50 := by
    norm_num at hhalf
    linarith
  have hsq : Real.exp (33 / 25 : ℝ) = Real.exp (33 / 50 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hup : Real.exp (33 / 25 : ℝ) ≤ 377 / 100 := by
    rw [hsq]
    have hpos := (Real.exp_pos (33 / 50 : ℝ)).le
    nlinarith
  exact ⟨hlow, hup⟩

private lemma A1_benchmark_011_ge :
    (390 : ℝ) ≤ A1_1a (benchmarkProblem (11 / 100)) := by
  obtain ⟨hlow, hup⟩ := exp_132_bounds
  have hbT : (benchmarkProblem (11 / 100)).b1 * (benchmarkProblem (11 / 100)).T = 33 / 25 := by
    rw [benchmarkProblem_def]
    norm_num
  have hneg_bT : -(benchmarkProblem (11 / 100)).b1 * (benchmarkProblem (11 / 100)).T =
      -(33 / 25) := by
    linarith
  have hr0 : r0_1a (benchmarkProblem (11 / 100)) = 43848145 / 14641 := by
    rw [r0_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
    norm_num
  have hrT : rT_1a (benchmarkProblem (11 / 100)) = 33393745 / 14641 := by
    rw [rT_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
    norm_num
  have hexp_neg_up : Real.exp (-(33 / 25 : ℝ)) ≤ 10 / 37 := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by norm_num) hlow
    norm_num at h1 ⊢
    linarith
  have hexp_neg_low : 100 / 377 ≤ Real.exp (-(33 / 25 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (Real.exp_pos _) hup
    norm_num at h1 ⊢
    linarith
  have hden_pos : 0 < Real.exp (33 / 25 : ℝ) - Real.exp (-(33 / 25 : ℝ)) := by linarith
  have hden_le : Real.exp (33 / 25 : ℝ) - Real.exp (-(33 / 25 : ℝ)) ≤ 377 / 100 := by linarith
  have hnum_ge : (1471 : ℝ) ≤
      33393745 / 14641 - (43848145 / 14641) * Real.exp (-(33 / 25 : ℝ)) := by
    nlinarith
  rw [A1_1a_def, hbT, hneg_bT, hr0, hrT, le_div_iff₀ hden_pos]
  nlinarith

/-- Admissibility of the closed-form Model-1a solution `(x1a, u1a)` on the Table 1 sensitivity
benchmark with breakability `b_1 = 0.11 = 11 / 100` (Section 4, Table 4). -/
theorem benchmark_model1a_011_admissible :
    IsAdmissibleTrajectory (benchmarkProblem (11 / 100))
      (x1a (benchmarkProblem (11 / 100))) (u1a (benchmarkProblem (11 / 100))) := by
  have hA := A1_benchmark_011_ge
  refine benchmark_model1a_admissible_of_params (benchmarkProblem (11 / 100))
    (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def])
    (fun t ht ↦ ?_)
    (by linarith)
    (?_)
    (?_)
  · have hT : (benchmarkProblem (11 / 100)).T = 12 := rfl
    rw [hT] at ht
    have hf_eq : f1a (benchmarkProblem (11 / 100)) t =
        -251 / 2000 - 84 / 25 * t + 11 / 50 * t ^ 2 := by
      rw [f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      norm_num
      ring
    rw [hf_eq]
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t ≤ 12 := ht.2
    nlinarith
  · have hM1 : M1_1a (benchmarkProblem (11 / 100)) = 108299 / 2420 := by
      rw [M1_1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      dsimp only
      norm_num
    have hb1 : (benchmarkProblem (11 / 100)).b1 = 11 / 100 := rfl
    rw [hM1, hb1]
    linarith
  · have hM2 : M2_1a (benchmarkProblem (11 / 100)) = 20 / 11 := by
      rw [M2_1a_def, a22_def, a33_def, benchmarkProblem_def]
      dsimp only
      norm_num
    have hb1 : (benchmarkProblem (11 / 100)).b1 = 11 / 100 := rfl
    rw [hM2, hb1]
    linarith

private lemma benchmark_x1a_002_mid_pos :
    0 < x1a (benchmarkProblem (1 / 50)) 6 := by
  obtain ⟨hlow, hup⟩ := exp_024_bounds
  have hA := A1_benchmark_002_ge
  have hb6 : (benchmarkProblem (1 / 50)).b1 * 6 = 3 / 25 := by
    rw [benchmarkProblem_def]; norm_num
  have hneg6 : -(benchmarkProblem (1 / 50)).b1 * 6 = -(3 / 25) := by linarith
  have hexp1 : (1409 / 1250 : ℝ) ≤ Real.exp (3 / 25 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 25 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp012_up : Real.exp (3 / 25 : ℝ) ≤ 141 / 125 := by
    have h := Real.exp_bound (x := (3 / 25 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    rw [abs_le] at h
    norm_num at h
    linarith
  have hexp2 : Real.exp (-(3 / 25 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp2_ge : 125 / 141 ≤ Real.exp (-(3 / 25 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (Real.exp_pos _) hexp012_up
    norm_num at h1 ⊢
    linarith
  have hr0 : r0_1a (benchmarkProblem (1 / 50)) = 995795 / 2 := by
    rw [r0_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
  have hrem : f1a (benchmarkProblem (1 / 50)) 6 / (benchmarkProblem (1 / 50)).b1 ^ 2 +
      a33 (benchmarkProblem (1 / 50)) /
        ((benchmarkProblem (1 / 50)).b1 ^ 4 * (benchmarkProblem (1 / 50)).beta10) =
      891395 / 2 := by
    rw [f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
  have hexp_neg_up : Real.exp (-(6 / 25 : ℝ)) ≤ 250000 / 317776 := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by norm_num) hlow
    norm_num at h1 ⊢
    linarith
  have hexp_neg_low : 125000 / 159176 ≤ Real.exp (-(6 / 25 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (Real.exp_pos _) hup
    norm_num at h1 ⊢
    linarith
  have hA_le : A1_1a (benchmarkProblem (1 / 50)) ≤ 20000 := by
    have hbT : (benchmarkProblem (1 / 50)).b1 * (benchmarkProblem (1 / 50)).T = 6 / 25 := by
      rw [benchmarkProblem_def]; norm_num
    have hneg_bT : -(benchmarkProblem (1 / 50)).b1 * (benchmarkProblem (1 / 50)).T = -(6 / 25) := by
      linarith
    have hrT : rT_1a (benchmarkProblem (1 / 50)) = 801395 / 2 := by
      rw [rT_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
    have hden_pos : 0 < Real.exp (6 / 25 : ℝ) - Real.exp (-(6 / 25 : ℝ)) := by linarith
    rw [A1_1a_def, hbT, hneg_bT, hr0, hrT, div_le_iff₀ hden_pos]
    nlinarith
  rw [x1a_def, B1_1a_def, hb6, hneg6, hr0]
  nlinarith [hrem]

private lemma benchmark_x1a_011_mid_pos :
    0 < x1a (benchmarkProblem (11 / 100)) 6 := by
  obtain ⟨hlow, hup⟩ := exp_132_bounds
  have hA := A1_benchmark_011_ge
  have hb6 : (benchmarkProblem (11 / 100)).b1 * 6 = 33 / 50 := by
    rw [benchmarkProblem_def]; norm_num
  have hneg6 : -(benchmarkProblem (11 / 100)).b1 * 6 = -(33 / 50) := by linarith
  have hexp1 : 1 + (33 / 50 : ℝ) ≤ Real.exp (33 / 50 : ℝ) := by
    linarith [Real.add_one_le_exp (33 / 50 : ℝ)]
  have hexp066_up : Real.exp (33 / 50 : ℝ) ≤ 97 / 50 := by
    have h := Real.exp_bound (x := (33 / 50 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    rw [abs_le] at h
    norm_num at h
    linarith
  have hexp2 : Real.exp (-(33 / 50 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp2_ge : 50 / 97 ≤ Real.exp (-(33 / 50 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (Real.exp_pos _) hexp066_up
    norm_num at h1 ⊢
    linarith
  have hr0 : r0_1a (benchmarkProblem (11 / 100)) = 43848145 / 14641 := by
    rw [r0_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
  have hA_le : A1_1a (benchmarkProblem (11 / 100)) ≤ 500 := by
    have hbT : (benchmarkProblem (11 / 100)).b1 * (benchmarkProblem (11 / 100)).T = 33 / 25 := by
      rw [benchmarkProblem_def]; norm_num
    have hneg_bT : -(benchmarkProblem (11 / 100)).b1 * (benchmarkProblem (11 / 100)).T =
        -(33 / 25) := by linarith
    have hrT : rT_1a (benchmarkProblem (11 / 100)) = 33393745 / 14641 := by
      rw [rT_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
    have hexp_neg_low : 100 / 377 ≤ Real.exp (-(33 / 25 : ℝ)) := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (Real.exp_pos _) hup
      norm_num at h1 ⊢
      linarith
    have hexp_neg_up : Real.exp (-(33 / 25 : ℝ)) ≤ 10 / 37 := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by norm_num) hlow
      norm_num at h1 ⊢
      linarith
    have hden_pos : 0 < Real.exp (33 / 25 : ℝ) - Real.exp (-(33 / 25 : ℝ)) := by linarith
    rw [A1_1a_def, hbT, hneg_bT, hr0, hrT, div_le_iff₀ hden_pos]
    nlinarith
  have hrem : f1a (benchmarkProblem (11 / 100)) 6 / (benchmarkProblem (11 / 100)).b1 ^ 2 +
      a33 (benchmarkProblem (11 / 100)) /
        ((benchmarkProblem (11 / 100)).b1 ^ 4 * (benchmarkProblem (11 / 100)).beta10) =
      2639795 / 1331 := by
    rw [f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]; dsimp only; norm_num
  rw [x1a_def, B1_1a_def, hb6, hneg6, hr0]
  nlinarith [hrem]

/-- Strict ordering of optimal benchmark total profits across `b_1 = 0.11`, `b_1 = 0.02`, and
`b_1 = 0` (Sections 3–4):
`J_{\max}(b_1 = 0.11) < J_{\max}(b_1 = 0.02) < J_{\max}(b_1 = 0)`. -/
theorem benchmark_profit_strict_ordering :
    profitFunctional (benchmarkProblem (11 / 100))
        (x1a (benchmarkProblem (11 / 100))) (u1a (benchmarkProblem (11 / 100))) <
      profitFunctional (benchmarkProblem (1 / 50))
        (x1a (benchmarkProblem (1 / 50))) (u1a (benchmarkProblem (1 / 50))) ∧
    profitFunctional (benchmarkProblem (1 / 50))
        (x1a (benchmarkProblem (1 / 50))) (u1a (benchmarkProblem (1 / 50))) <
      profitFunctional (benchmarkProblem 0)
        (x1b (benchmarkProblem 0)) (u1b (benchmarkProblem 0)) := by
  have hadm002 := benchmark_model1a_002_admissible
  have hadm011 := benchmark_model1a_011_admissible
  have hint002 : 0 < ∫ t in (0 : ℝ)..(benchmarkProblem (1 / 50)).T,
      x1a (benchmarkProblem (1 / 50)) t :=
    model1_integral_pos_of_strict_interior (by norm_num [benchmarkProblem_def])
      (contDiff_x1a _).continuous
      (fun t ht ↦ ((isAdmissibleTrajectory_iff _ _ _).mp hadm002).2.2.2 t ht |>.2.1)
      (by norm_num [benchmarkProblem_def]) benchmark_x1a_002_mid_pos
  have hint011 : 0 < ∫ t in (0 : ℝ)..(benchmarkProblem (11 / 100)).T,
      x1a (benchmarkProblem (11 / 100)) t :=
    model1_integral_pos_of_strict_interior (by norm_num [benchmarkProblem_def])
      (contDiff_x1a _).continuous
      (fun t ht ↦ ((isAdmissibleTrajectory_iff _ _ _).mp hadm011).2.2.2 t ht |>.2.1)
      (by norm_num [benchmarkProblem_def]) benchmark_x1a_011_mid_pos
  have hlt1 := model1a_optimal_profit_strictAnti_breakability (benchmarkProblem 0)
    (b1₁ := 1 / 50) (b1₂ := 11 / 100)
    (by norm_num) (by norm_num)
    (by norm_num [benchmarkProblem_def]) (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def])
    (fun t ht ↦ benchmark_demand_nonneg 0 ht)
    hadm011 hint011
  have hlt2 := (model1b_profit_ge_breakability_profit (benchmarkProblem (1 / 50))
    (by norm_num [benchmarkProblem_def]) (by norm_num [benchmarkProblem_def])
    (by norm_num [benchmarkProblem_def]) (by norm_num [benchmarkProblem_def])
    (fun t ht ↦ benchmark_demand_nonneg (1 / 50) ht)
    hadm002).2 ⟨hint002, by norm_num [benchmarkProblem_def]⟩
  exact ⟨hlt1, hlt2⟩

end Papers.arxiv_2006_01740
