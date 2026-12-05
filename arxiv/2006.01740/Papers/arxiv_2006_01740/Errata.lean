module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_01740.Model1
public import Papers.arxiv_2006_01740.Model1a
public import Papers.arxiv_2006_01740.Model1b
import Papers.arxiv_2006_01740.Benchmark

/-!
# Source Discrepancy Counterexamples (`arXiv:2006.01740v1`)

Compiling counterexamples on valid parameter instances (`benchmarkProblem`, satisfying all
standing assumptions of Section 2.1) demonstrating each algebraic and sign discrepancy in the
compiled equations of `PAPER_05_300617.tex` (`arXiv:2006.01740v1`) documented in `README.md`
(`## Formalization Notes`).

## Main declarations

- `erratum_eq10_counterexample`: counterexample to Equation (10) (line 165), where the full
  bracket `(c_{10} + s_2 / T + 2 \beta_{10} d(t))` is not divided by `2 \beta_{10}`.
- `erratum_eq12_counterexample`: counterexample to Equation (12) (line 176), where `b_1 x(t)`
  omits the exponent `\gamma`.
- `erratum_eq23_24_counterexample`: counterexample to Equations (23)–(24) (lines 267–279),
  showing the paper's formula differs from the true profit functional on `benchmarkProblem (1/50)`.
- `erratum_model1b_B_counterexample`: counterexample to the Model-1b boundary constant `B` in the
  prose after Equation (27) (line 302), showing the paper's constant `B` violates the terminal
  boundary condition `x(T) = 0` on `benchmarkProblem 0`.
- `erratum_eq29_counterexample`: counterexample to Equation (29) (line 314), showing the paper's
  closed-form profit formula omits the factor `T` on `(B + d_1)^2` and has a factor-of-2 typo in
  the `T^4` cross term.

## Source correspondence

- Equations (10), (12), (23)–(24), prose after Equation (27) (line 302), and Equation (29) in
  `PAPER_05_300617.tex` (`arXiv:2006.01740v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-- Counterexample to Equation (10) (line 165 of `PAPER_05_300617.tex`): on
`{ benchmarkProblem 1 with beta10 := 1 }` (which satisfies all standing assumptions of Section 2.1
with `2 \beta_{10} = 2 \ne 1`), the repaired Euler–Lagrange ODE holds at `t = 1`, `x(1) = 1`,
`x''(1) = 323 / 40`, whereas the paper's un-divided `(c_{10} + s_2 / T + 2 \beta_{10} d(t))`
bracket fails. -/
theorem erratum_eq10_counterexample :
    let P : ProductionInventoryProblem := { benchmarkProblem 1 with beta10 := 1 }
    let t : ℝ := 1
    let xVal : ℝ := 1
    let x'' : ℝ := 323 / 40
    (x'' - P.b1 ^ 2 * P.gamma * xVal ^ (2 * P.gamma - 1) -
        ((P.c10 + P.s2 / P.T) / (2 * P.beta10) + demand P t) *
          P.b1 * P.gamma * xVal ^ (P.gamma - 1) =
      (holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) / (2 * P.beta10)) ∧
    ¬ (x'' - P.b1 ^ 2 * P.gamma * xVal ^ (2 * P.gamma - 1) -
        (P.c10 + P.s2 / P.T + 2 * P.beta10 * demand P t) *
          P.b1 * P.gamma * xVal ^ (P.gamma - 1) =
      (holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) / (2 * P.beta10)) := by
  dsimp only
  rw [demand_def, holdingCostGeneral_def, benchmarkProblem_def]
  dsimp only
  simp only [Real.one_rpow]
  norm_num

/-- Counterexample to Equation (12) (line 176 of `PAPER_05_300617.tex`): for `\gamma = 2`,
`b_1 = 1`, and stock level `x(t) = 2`, the true control `u(t) = \dot{x}(t) + d(t) + b_1 x(t)^\gamma`
disagrees with the paper's linear-breakability expression `\dot{x}(t) + d(t) + b_1 x(t)`. -/
theorem erratum_eq12_counterexample :
    let P : ProductionInventoryProblem := { benchmarkProblem 1 with gamma := 2 }
    let t : ℝ := 1
    let xVal : ℝ := 2
    let xDot : ℝ := 0
    (xDot + demand P t + breakabilityGeneral P xVal) ≠
      (xDot + demand P t + P.b1 * xVal) := by
  dsimp only
  rw [breakabilityGeneral_def, demand_def, benchmarkProblem_def]
  norm_num

/-- Counterexample to Equations (23)–(24) (lines 267–279 of `PAPER_05_300617.tex`): on
`benchmarkProblem (1 / 50)`, the paper's `M_3 = -2 A_1 b_1 e^{b_1 T}` and Equation (23) profit
formula differ from the true optimal profit `profitFunctional P (x1a P) (u1a P)`. -/
theorem erratum_eq23_24_counterexample :
    let P : ProductionInventoryProblem := benchmarkProblem (1 / 50)
    let M3Paper : ℝ := -2 * A1_1a P * P.b1 * Real.exp (P.b1 * P.T)
    let profitPaper : ℝ :=
      P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
        (devCost P + P.s1 / P.T) * P.T -
        P.a * (A1_1a P / P.b1 * (Real.exp (P.b1 * P.T) - 1) +
          B1_1a P / P.b1 * (1 - Real.exp (-P.b1 * P.T)) -
          1 / (2 * P.b1 ^ 2 * P.beta10) *
            (a11 P * P.T + a22 P * P.T ^ 2 / 2 + a33 P * P.T ^ 3 / 3) -
          a33 P / (P.b1 ^ 4 * P.beta10) * P.T) +
        a33 P * P.b * P.T ^ 2 / (P.b1 ^ 4 * 2 * P.beta10) -
        P.b * (A1_1a P * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) +
          B1_1a P * (-P.T / P.b1 * Real.exp (-P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (-P.b1 * P.T))) -
          1 / (2 * P.b1 ^ 2 * P.beta10) *
            (a11 P * P.T ^ 2 / 2 + a22 P * P.T ^ 3 / 3 + a33 P * P.T ^ 4 / 4)) -
        C11 P * (2 * A1_1a P * (Real.exp (P.b1 * P.T) - 1) -
          M1_1a P * P.T - M2_1a P * P.T ^ 2 / 2) -
        P.beta10 * (M1_1a P ^ 2 * P.T + M2_1a P ^ 2 * P.T ^ 2 / 2 +
          M3Paper ^ 2 * (Real.exp (2 * P.b1 * P.T) - 1) / (2 * P.b1) +
          M1_1a P * M2_1a P * P.T ^ 2 -
          2 * M2_1a P * M3Paper * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) -
          2 * M1_1a P * M3Paper * (Real.exp (P.b1 * P.T) - 1) / P.b1)
    profitPaper ≠ profitFunctional P (x1a P) (u1a P) := by
  intro P M3Paper profitPaper
  rw [model1a_profit_closed_form P
    (by norm_num [P, benchmarkProblem_def])
    (by norm_num [P, benchmarkProblem_def])
    (by norm_num [P, benchmarkProblem_def])]
  have hbT : P.b1 * P.T = 6 / 25 := by dsimp only [P]; rw [benchmarkProblem_def]; norm_num
  have hneg_bT : -P.b1 * P.T = -(6 / 25) := by linarith
  have h2bT : 2 * P.b1 * P.T = 12 / 25 := by linarith
  have hlow : (317776 / 250000 : ℝ) ≤ Real.exp (6 / 25 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 / 25 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp2_eq : Real.exp (12 / 25 : ℝ) = Real.exp (6 / 25 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp_neg_up : Real.exp (-(6 / 25 : ℝ)) ≤ 250000 / 317776 := by
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by norm_num) hlow
    norm_num at h1 ⊢
    linarith
  have hA_ge : (100 : ℝ) ≤ A1_1a P := by
    have hr0 : r0_1a P = 995795 / 2 := by
      dsimp only [P]; rw [r0_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      dsimp only; norm_num
    have hrT : rT_1a P = 801395 / 2 := by
      dsimp only [P]; rw [rT_1a_def, f1a_def, a11_def, a22_def, a33_def, benchmarkProblem_def]
      dsimp only; norm_num
    have hden_pos : 0 < Real.exp (6 / 25 : ℝ) - Real.exp (-(6 / 25 : ℝ)) := by linarith
    have hden_le : Real.exp (6 / 25 : ℝ) - Real.exp (-(6 / 25 : ℝ)) ≤ 2 := by
      have hup : Real.exp (6 / 25 : ℝ) ≤ 159176 / 125000 := by
        have h := Real.exp_bound (x := (6 / 25 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        rw [abs_le] at h
        norm_num at h
        linarith
      have hneg_pos : 0 < Real.exp (-(6 / 25 : ℝ)) := Real.exp_pos _
      linarith
    rw [A1_1a_def, hbT, hneg_bT, hr0, hrT, le_div_iff₀ hden_pos]
    nlinarith
  set A : ℝ := A1_1a P
  set e : ℝ := Real.exp (6 / 25 : ℝ)
  have he_gt1 : 1 < e := by linarith
  have he_sq_gt1 : 1 < e ^ 2 := by nlinarith
  have hdiff : closedFormProfit1a P - profitPaper =
      -25200 + (1 / 50) * A ^ 2 * (e ^ 2 - 1) ^ 2 +
        A * (240 * e + (5419 / 10) * e ^ 2 - 3019 / 10) := by
    dsimp only [P, profitPaper, M3Paper]
    rw [closedFormProfit1a_def, M3_1a_def, M1_1a_def, M2_1a_def, C11_def, a11_def, a22_def, a33_def,
      benchmarkProblem_def]
    dsimp only
    norm_num [hexp2_eq]
    set A' := A1_1a _
    have hAA' : A' = A := by
      dsimp only [A', A, P]
      rw [benchmarkProblem_def]
      norm_num
    have he_eq : Real.exp (6 / 25 : ℝ) = e := rfl
    rw [hAA', he_eq]
    ring
  have ht1 : 0 < (1 / 50 : ℝ) * A ^ 2 * (e ^ 2 - 1) ^ 2 := by positivity
  have ht2 : 30000 < A * (240 * e + (5419 / 10) * e ^ 2 - 3019 / 10) := by
    have : 480 < 240 * e + (5419 / 10) * e ^ 2 - 3019 / 10 := by linarith
    nlinarith
  intro heq
  linarith

/-- Counterexample to the Model-1b boundary constant `B` in the prose after Equation (27)
(line 302 of `PAPER_05_300617.tex`): on `benchmarkProblem 0`, the paper's integration constant
`B_{\mathrm{paper}}` with a `+` sign fails the terminal boundary condition `x(T) = 0`, evaluating
to `-144 \ne 0` at `t = 12`. -/
theorem erratum_model1b_B_counterexample :
    let P : ProductionInventoryProblem := benchmarkProblem 0
    let BPaper : ℝ :=
      (2 * P.d3 - P.b / (2 * P.beta10)) * (P.T ^ 2 / 6) +
        (P.a / (2 * P.beta10) - P.d2) * (P.T / 2)
    let xPaper : ℝ → ℝ := fun t ↦
      BPaper * t - (2 * P.d3 - P.b / (2 * P.beta10)) * (t ^ 3 / 6) +
        (P.a / (2 * P.beta10) - P.d2) * (t ^ 2 / 2)
    xPaper P.T = -144 ∧ xPaper P.T ≠ 0 := by
  dsimp only
  rw [benchmarkProblem_def]
  norm_num

/-- Counterexample to Equation (29) (line 314 of `PAPER_05_300617.tex`): on `benchmarkProblem 0`,
omitting the factor `T` on `(B + d_1)^2` and writing `(a b / (4 \beta_{10}^2)) (T^4 / 8)` instead
of `(a b / (16 \beta_{10}^2)) T^4` overstates the optimal profit by `3024731 / 50` (`60494.62`). -/
theorem erratum_eq29_counterexample :
    let P : ProductionInventoryProblem := benchmarkProblem 0
    let profitPaper : ℝ :=
      P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
        (devCost P + P.s1 / P.T) * P.T -
        P.a * (B1b P * P.T ^ 2 / 2 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 4 / 24 +
          (P.a / (2 * P.beta10) - P.d2) * P.T ^ 3 / 6) -
        P.b * (B1b P * P.T ^ 3 / 3 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 5 / 30 +
          (P.a / (2 * P.beta10) - P.d2) * P.T ^ 4 / 8) -
        (P.c10 + P.s2 / P.T) * (B1b P * P.T + P.d1 * P.T + P.b / (2 * P.beta10) * (P.T ^ 3 / 6) +
          P.a / (2 * P.beta10) * (P.T ^ 2 / 2)) -
        P.beta10 * ((B1b P + P.d1) ^ 2 + (P.b / (2 * P.beta10)) ^ 2 * P.T ^ 5 / 20 +
          (P.a / (2 * P.beta10)) ^ 2 * P.T ^ 3 / 3 +
          P.b * (B1b P + P.d1) / P.beta10 * (P.T ^ 3 / 6) +
          P.a * (B1b P + P.d1) / (2 * P.beta10) * P.T ^ 2 +
          P.a * P.b / (4 * P.beta10 ^ 2) * (P.T ^ 4 / 8))
    profitPaper - profitFunctional P (x1b P) (u1b P) = 3024731 / 50 ∧
      profitPaper ≠ profitFunctional P (x1b P) (u1b P) := by
  intro P profitPaper
  have h1 := benchmark_model1b_profit_exact
  dsimp only [profitPaper]
  rw [show P = benchmarkProblem 0 from rfl, h1, B1b_def, devCost_def, benchmarkProblem_def]
  norm_num

end Papers.arxiv_2006_01740
