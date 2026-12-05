module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02911.GraphModels
public import Papers.arxiv_2002_02911.OptimalOrder

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Closed-Form Optimal-Order Formulas, Errata Counterexamples, and Concrete Graph Benchmarks

Closed-form characterizations of $(J^*, d^*)$ from Section 4.1, compiling counterexamples when
$1 \le \alpha^*(\overline{\varepsilon}, \rho)$ is omitted, and concrete evaluations on the
Section 5 metric graphs `lassoUnit`, `k5Graph`, and `k7Graph` of `arXiv:2002.02911v2`.

## Main declarations

- `Papers.arxiv_2002_02911.zero_lt_alphaStar_table54`,
  `Papers.arxiv_2002_02911.alphaStar_table54_lt_one`,
  `Papers.arxiv_2002_02911.not_thm_opt_d_unguarded`
- `Papers.arxiv_2002_02911.optJ_optD_eq_of_one_le_alphaStar`,
  `Papers.arxiv_2002_02911.thm_opt_d_of_one_le_alphaStar`,
  `Papers.arxiv_2002_02911.optJ_optD_repaired_eq`,
  `Papers.arxiv_2002_02911.thm_opt_d_repaired`
- `Papers.arxiv_2002_02911.optJ_optD_lassoUnit`,
  `Papers.arxiv_2002_02911.optJ_optD_k5Graph`,
  `Papers.arxiv_2002_02911.optJ_optD_k7Graph`

## Source correspondence

- `main.tex`: lines 527--547, lines 624, 638, 666,
  lines 706--723.

## Formalization Notes

-  (`main.tex` lines 527--547, Eqs.  and
  ) omits $1 \le \alpha^*(\overline{\varepsilon}, \rho)$: when
  $\alpha^* < 1$ (including $\rho = 2, \overline{\varepsilon} = 1/4$ in Section 5.4, line 709,
  realized by `cycleGraph 1`), $\lfloor \alpha^* \rfloor \le 0$ causes Eq.  to
  under-approximate $J^*$ (`not_thm_opt_d_unguarded`). Adding
  $1 \le \alpha^*(\overline{\varepsilon}, \rho)$ makes Eqs.  and
   hold verbatim (`thm_opt_d_of_one_le_alphaStar`), and clamping
  $d_1 = \max(1, \lfloor \alpha^* \rfloor)$, $d_2 = \max(1, \lceil \alpha^* \rceil)$ repairs the
  formulas for all $M, \rho, \overline{\varepsilon} > 0$ (`thm_opt_d_repaired`).
-/

public section

open Filter MeasureTheory MetricGraph Set
open scoped Topology

namespace Papers.arxiv_2002_02911

section OptimalOrderFormulas

private lemma exp_one_sixth_lt_two : Real.exp (1 / 6) < 2 := by
  have hexp1 : Real.exp 1 < 64 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp (1 / 6) ^ 6 < (2 : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num at hexp1 ⊢
    linarith
  exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) hpow

private lemma lambertW_one_gt_half : (1 / 2 : ℝ) < Real.lambertW 1 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hpow : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num at hexp1 ⊢; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hpow
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by linarith
  have hx : -Real.exp (-1) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  by_contra hle
  push Not at hle
  linarith [(Real.lambertW_le_iff hx (by norm_num)).mp hle]

private lemma lambertW_one_lt_three_fifths : Real.lambertW 1 < 3 / 5 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (5 / 3 : ℝ) ^ 5 < Real.exp (3 / 5) ^ 5 := by
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (5 / 3 : ℝ) ^ 5 < (2.7 : ℝ) ^ 3).trans
      (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
  have hexp_gt : 5 / 3 < Real.exp (3 / 5) := lt_of_pow_lt_pow_left₀ 5 (Real.exp_nonneg _) hpow
  have hmul : (1 : ℝ) < (3 / 5 : ℝ) * Real.exp (3 / 5) := by linarith
  have hx : -Real.exp (-1) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-1)]
  by_contra hle
  push Not at hle
  linarith [(Real.le_lambertW_iff hx (by norm_num)).mp hle]

/-- Table 5.4 lower bound (`main.tex` line 709, $\rho = 2, \overline{\varepsilon} = 1/4$):
$0 < \alpha^*(1/4, 2)$. -/
theorem zero_lt_alphaStar_table54 : 0 < alphaStar (1 / 4) 2 := by
  rw [alphaStar_pos_iff (by norm_num) (by norm_num)]
  linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 6)]

/-- Table 5.4 upper bound (`main.tex` line 709, $\rho = 2, \overline{\varepsilon} = 1/4$):
$\alpha^*(1/4, 2) < 1$, hence $\lfloor \alpha^*(1/4, 2) \rfloor = 0$. -/
theorem alphaStar_table54_lt_one : alphaStar (1 / 4) 2 < 1 := by
  rw [alphaStar_def]
  have hW : (1 / 2 : ℝ) < Real.lambertW 1 := lambertW_one_gt_half
  have hexp1 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h8 : (8 : ℝ) < Real.exp (5 / 2) := by
    have hpow : (8 : ℝ) ^ 2 < Real.exp (5 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (5 / 2 : ℝ) = (5 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (by norm_num : (8 : ℝ) ^ 2 < (2.5 : ℝ) ^ 5).trans
        (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_nonneg _) hpow
  have harg : Real.exp (1 / 6) * 2 / (1 / 4) < Real.exp (8 / 3) := by
    calc
      Real.exp (1 / 6) * 2 / (1 / 4) = 8 * Real.exp (1 / 6) := by ring
      _ < Real.exp (5 / 2) * Real.exp (1 / 6) := mul_lt_mul_of_pos_right h8 (Real.exp_pos _)
      _ = Real.exp (8 / 3) := by rw [← Real.exp_add]; congr 1; norm_num
  have hlog : Real.log (Real.exp (1 / 6) * 2 / (1 / 4)) < 8 / 3 := by
    have h := Real.log_lt_log (by positivity) harg
    rwa [Real.log_exp] at h
  have hdiv : Real.log (Real.exp (1 / 6) * 2 / (1 / 4)) / (2 * (1 + Real.lambertW 1)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv

/-- Disproof of the domain-unguarded version of `ε(M, ρ, d, J) ≤ ε̄` (`main.tex` line 528):
without the guard $M + \rho d < J$, even $\rho = 2, M = 1, \overline{\varepsilon} = 1/4, d = 1$
satisfies `remUpperBound 1 2 1 J ≤ 1 / 4` at both the boundary $J = 3 = M + \rho d$ (by
division by zero) and $J = 0 < M + \rho d$ (by negative-base even-power junk). -/
theorem remUpperBound_junk_without_domain_guard :
    (remUpperBound 1 2 1 3 ≤ 1 / 4 ∧ ¬ ((1 : ℝ) + 2 * 1 < 3)) ∧
    (remUpperBound 1 2 1 0 ≤ 1 / 4 ∧ ¬ ((1 : ℝ) + 2 * 1 < 0)) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · rw [remUpperBound_def]; norm_num
  · rw [remUpperBound_def,
      show ((0 : ℝ) - 1 - 2 * 1) ^ (2 * (1 : ℝ)) = 9 from by
        rw [show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      Real.one_rpow,
      show (2 : ℝ) ^ (2 * (1 : ℝ) + 1) = 8 from by
        rw [show (2 * (1 : ℝ) + 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
    have hexp : Real.exp (-2 * 1 + 1 / 6) < 1 / 4 := by
      have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpos : (4 : ℝ) < Real.exp (11 / 6) := by
        have h6 : (4 : ℝ) ^ 6 < Real.exp (11 / 6) ^ 6 := by
          rw [← Real.exp_nat_mul, show (6 : ℕ) * (11 / 6 : ℝ) = (11 : ℕ) * 1 by norm_num,
            Real.exp_nat_mul]
          exact (by norm_num : (4 : ℝ) ^ 6 < (2.7 : ℝ) ^ 11).trans
            (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))
        exact lt_of_pow_lt_pow_left₀ 6 (Real.exp_nonneg _) h6
      rw [show Real.exp (-2 * 1 + 1 / 6) = (Real.exp (11 / 6))⁻¹ from by
        rw [← Real.exp_neg]; congr 1; norm_num]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    nlinarith

/-- Compiling totalization-free disproof of unguarded  (`main.tex` lines
527--547) omitting the positivity threshold $1 \le \alpha^*(\overline{\varepsilon}, \rho)$:
1. At $M = 1, \rho = 1/4, \overline{\varepsilon} = 1/2$, we have $-1 < \alpha^* < 0$, so
   $\lfloor \alpha^* \rfloor = -1 \ne 0$ (well-defined outside `ℕ+`, with $2d = -2 \ne 0$) and
   $\lceil \alpha^* \rceil = 0 \le 0$. Evaluating Eq.  at the nonzero integer
   $d = \lfloor \alpha^* \rfloor = -1$ yields $\lceil \beta(-1) \rceil \le 1 < 2 \le J^*$,
   refuting Eq.  without invoking any $d = 0$ totalization.
2. At the same parameters, the candidate set $\{1, \dots, \lceil \alpha^* \rceil\}$ in
   Eq.  is empty.
3. On Table 5.4's parameters ($M = 1, \rho = 2, \overline{\varepsilon} = 1/4$),
   $\lfloor \alpha^*(1/4, 2) \rfloor = 0 \notin \mathbb{N}_+$ lands directly on the singular
   boundary $d = 0$ of $\beta(\overline{\varepsilon}, M, \rho, \cdot)$ where
   $\lim_{\alpha \to 0^+} \beta(1/4, 1, 2, \alpha) = +\infty$. -/
theorem not_thm_opt_d_unguarded :
    ¬ (∀ (M ρ εBar : ℝ), 0 < M → 0 < ρ → 0 < εBar → εBar < 1 →
        ∀ JStar : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar) →
          (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J) →
          ∀ d ∈ ({⌊alphaStar εBar ρ⌋, ⌈alphaStar εBar ρ⌉} : Finset ℤ), d ≠ 0 →
            (JStar : ℤ) ≤ Int.ceil (optBeta εBar M ρ (d : ℝ))) ∧
    (∀ JStar : ℕ, ¬ ((Finset.Icc (1 : ℤ) ⌈alphaStar (1 / 2) (1 / 4)⌉).filter
        (fun d : ℤ ↦ Int.ceil (optBeta (1 / 2) 1 (1 / 4) (d : ℝ)) = (JStar : ℤ))).Nonempty) ∧
    (⌊alphaStar (1 / 4) 2⌋ = 0 ∧
      Tendsto (optBeta (1 / 4) 1 2) (𝓝[>] (0 : ℝ)) atTop) := by
  have hneg1 : -1 < alphaStar (1 / 2) (1 / 4) := by
    rw [alphaStar_def]
    have hW : 0 < Real.lambertW 1 := Real.lambertW_pos one_pos
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num) hexp1
      rwa [Real.log_exp] at h
    have hlog_gt : -2 < Real.log (Real.exp (1 / 6) * (1 / 4) / (1 / 2)) := by
      rw [show Real.exp (1 / 6) * (1 / 4) / (1 / 2) = Real.exp (1 / 6) / 2 by ring,
        Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
      linarith
    have hquot : -1 < Real.log (Real.exp (1 / 6) * (1 / 4) / (1 / 2)) /
        (2 * (1 + Real.lambertW 1)) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    simpa [one_div, div_eq_inv_mul, mul_comm] using hquot
  have hlt0 : alphaStar (1 / 2) (1 / 4) < 0 := by
    rw [alphaStar_def]
    have hW : 0 < Real.lambertW 1 := Real.lambertW_pos one_pos
    have harg_lt : Real.exp (1 / 6) * (1 / 4) / (1 / 2) < 1 := by
      rw [show Real.exp (1 / 6) * (1 / 4) / (1 / 2) = Real.exp (1 / 6) / 2 by ring]
      linarith [exp_one_sixth_lt_two]
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by positivity) harg_lt)
  have hfl_neg1 : ⌊alphaStar (1 / 2) (1 / 4)⌋ = -1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hceil0 : ⌈alphaStar (1 / 2) (1 / 4)⌉ = 0 :=
    Int.ceil_eq_iff.mpr
      ⟨(by linarith : ((0 : ℤ) : ℝ) - 1 < alphaStar (1 / 2) (1 / 4)), by simpa using hlt0.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨JStar, hJ_ex, hJ_min, d, hd_feas, _⟩ :=
      exists_optJ_optD (M := 1) (ρ := 1 / 4) (εBar := 1 / 2) one_pos (by norm_num) (by norm_num)
    have hle := h 1 (1 / 4) (1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)
      JStar hJ_ex hJ_min (⌊alphaStar (1 / 2) (1 / 4)⌋)
      (Finset.mem_insert_self _ _) (by rw [hfl_neg1]; decide)
    have hJ2 : 2 ≤ (JStar : ℤ) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      have hdom := (isFeasibleOrder_def 1 (1 / 4) (1 / 2) d JStar).mp hd_feas |>.1
      have hlt_int : (1 : ℤ) < (JStar : ℤ) := by exact_mod_cast (by linarith : (1 : ℝ) < JStar)
      omega
    have hbeta_lt : optBeta (1 / 2) 1 (1 / 4) (⌊alphaStar (1 / 2) (1 / 4)⌋ : ℝ) < 1 := by
      rw [hfl_neg1, Int.cast_neg, Int.cast_one, optBeta_def]
      have hrpow_nn : 0 ≤ Real.exp (-1) *
          (Real.exp (1 / 6) * (1 / 4) / (1 / 2)) ^ (1 / (2 * (-1 : ℝ))) := by positivity
      nlinarith
    have hceil_le : Int.ceil (optBeta (1 / 2) 1 (1 / 4) (⌊alphaStar (1 / 2) (1 / 4)⌋ : ℝ)) ≤ 1 :=
      Int.ceil_le.mpr (by simpa using hbeta_lt.le)
    omega
  · intro JStar ⟨d, hd⟩
    rw [hceil0, Finset.mem_filter, Finset.mem_Icc] at hd
    omega
  · have hfl0 : ⌊alphaStar (1 / 4) 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; exact zero_lt_alphaStar_table54.le,
        by norm_num; exact alphaStar_table54_lt_one⟩
    refine ⟨hfl0, ?_⟩
    set C : ℝ := Real.exp (1 / 6) * 2 / (1 / 4)
    have hexp2_lt_C : Real.exp 2 < C := by
      have hexp1_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp2_lt8 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ hexp1_hi (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
      have hC_eq : C = 8 * Real.exp (1 / 6) := by dsimp [C]; ring
      have hexp_ge : (1 : ℝ) ≤ Real.exp (1 / 6) := Real.one_le_exp (by norm_num)
      linarith
    have hbound : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 + Real.exp (-1) * α⁻¹ ≤ optBeta (1 / 4) 1 2 α := by
      refine eventually_nhdsWithin_of_forall fun α hα ↦ ?_
      have hα_pos : 0 < α := Set.mem_Ioi.mp hα
      have hinv_nn : (0 : ℝ) ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
      have hexp_rpow : Real.exp (α⁻¹) ≤ C ^ (1 / (2 * α)) := by
        calc Real.exp (α⁻¹) = (Real.exp 2) ^ (1 / (2 * α)) := by
              rw [← Real.exp_mul]; congr 1; field_simp [hα_pos.ne']
          _ ≤ C ^ (1 / (2 * α)) :=
              Real.rpow_le_rpow (Real.exp_pos 2).le hexp2_lt_C.le (by positivity)
      have hquad : (α⁻¹) ^ 2 / 2 ≤ Real.exp (α⁻¹) := by
        have hsum := Real.sum_le_exp_of_nonneg hinv_nn 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      have hprod : α⁻¹ ≤ 2 * α * C ^ (1 / (2 * α)) := by
        have h1 : (α⁻¹) ^ 2 / 2 ≤ C ^ (1 / (2 * α)) := hquad.trans hexp_rpow
        calc α⁻¹ = 2 * α * ((α⁻¹) ^ 2 / 2) := by field_simp [hα_pos.ne']
          _ ≤ 2 * α * C ^ (1 / (2 * α)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [optBeta_def]
      calc 1 + Real.exp (-1) * α⁻¹
          ≤ 1 + Real.exp (-1) * (2 * α * C ^ (1 / (2 * α))) := by gcongr
        _ ≤ 1 + 2 * α + Real.exp (-1) * (2 * α * C ^ (1 / (2 * α))) := by linarith
        _ = 1 + 2 * α * (1 + Real.exp (-1) * C ^ (1 / (2 * α))) := by ring
    have hlim : Tendsto (fun α : ℝ ↦ 1 + Real.exp (-1) * α⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_const_nhds.add_atTop
        (Tendsto.const_mul_atTop (Real.exp_pos (-1)) tendsto_inv_nhdsGT_zero)
    exact tendsto_atTop_mono' _ hbound hlim

private lemma int_ceil_mono {a b : ℝ} (h : a ≤ b) : Int.ceil a ≤ Int.ceil b :=
  Int.ceil_le.mpr (h.trans (Int.le_ceil b))

/-- Universal characterization for `thm_opt_d_of_one_le_alphaStar`: under $M, \rho > 0$,
$\overline{\varepsilon} > 0$, and $1 \le \alpha^*(\overline{\varepsilon}, \rho)$, any minimal
feasible $(J^*, d^*)$ satisfies Eqs.  and  verbatim. -/
theorem optJ_optD_eq_of_one_le_alphaStar {M ρ εBar : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hε : 0 < εBar) (hα : 1 ≤ alphaStar εBar ρ)
    {JStar : ℕ} (hJ_ex : ∃ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar)
    (hJ_min : ∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J)
    {dStar : ℕ+} (hd_feas : IsFeasibleOrder M ρ εBar dStar JStar)
    (hd_min : ∀ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar → dStar ≤ d) :
    (JStar : ℤ) =
      min (Int.ceil (optBeta εBar M ρ (⌊alphaStar εBar ρ⌋ : ℝ)))
          (Int.ceil (optBeta εBar M ρ (⌈alphaStar εBar ρ⌉ : ℝ))) ∧
    ∃ hS : ((Finset.Icc (1 : ℤ) ⌈alphaStar εBar ρ⌉).filter
        (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).Nonempty,
      (dStar : ℤ) = ((Finset.Icc (1 : ℤ) ⌈alphaStar εBar ρ⌉).filter
        (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).min' hS := by
  have hα_pos : 0 < alphaStar εBar ρ := by linarith
  set k₁ : ℤ := ⌊alphaStar εBar ρ⌋
  set k₂ : ℤ := ⌈alphaStar εBar ρ⌉
  have hk₁_ge : 1 ≤ k₁ := Int.le_floor.mpr (by simpa using hα)
  have hk₂_ge : 1 ≤ k₂ := hk₁_ge.trans (Int.floor_le_ceil _)
  let d₁ : ℕ+ := ⟨k₁.toNat, Int.lt_toNat.mpr (by omega)⟩
  let d₂ : ℕ+ := ⟨k₂.toNat, Int.lt_toNat.mpr (by omega)⟩
  have hd₁_real : (d₁ : ℝ) = (k₁ : ℝ) := by
    have : (d₁ : ℤ) = k₁ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hd₂_real : (d₂ : ℝ) = (k₂ : ℝ) := by
    have : (d₂ : ℤ) = k₂ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hAnti := strictAntiOn_optBeta εBar M hρ hε
  have hMono := strictMonoOn_optBeta εBar M hρ hε
  rw [max_eq_right hα_pos.le] at hMono
  have hk₁_mem : (k₁ : ℝ) ∈ Set.Ioc 0 (alphaStar εBar ρ) :=
    ⟨by exact_mod_cast (by omega : 0 < k₁), Int.floor_le _⟩
  have hmin_all : ∀ d : ℕ+,
      min (Int.ceil (optBeta εBar M ρ k₁)) (Int.ceil (optBeta εBar M ρ k₂)) ≤
        Int.ceil (optBeta εBar M ρ d) := by
    intro d
    by_cases hle : (d : ℝ) ≤ alphaStar εBar ρ
    · have hβ : optBeta εBar M ρ k₁ ≤ optBeta εBar M ρ d :=
        hAnti.antitoneOn ⟨by exact_mod_cast d.pos, hle⟩ hk₁_mem
          (by exact_mod_cast Int.le_floor.mpr hle)
      exact (min_le_left _ _).trans (int_ceil_mono hβ)
    · push Not at hle
      have hβ : optBeta εBar M ρ k₂ ≤ optBeta εBar M ρ d :=
        hMono.monotoneOn (Int.le_ceil _) hle.le (by exact_mod_cast Int.ceil_le.mpr hle.le)
      exact (min_le_right _ _).trans (int_ceil_mono hβ)
  have hJ_le_ceil : ∀ d : ℕ+, (JStar : ℤ) ≤ Int.ceil (optBeta εBar M ρ d) := by
    intro d
    have h0 : 0 ≤ optBeta εBar M ρ d := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
      have := lt_optBeta_of_pos hρ hε hd_pos (M := M)
      have hρd : 0 < ρ * (d : ℝ) := mul_pos hρ hd_pos
      linarith
    let Jd : ℕ := Int.toNat (Int.ceil (optBeta εBar M ρ d))
    have hJd_eq : (Jd : ℤ) = Int.ceil (optBeta εBar M ρ d) :=
      Int.toNat_of_nonneg (Int.ceil_nonneg h0)
    have hfeas : IsFeasibleOrder M ρ εBar d Jd := by
      rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε, hJd_eq]
    exact (Int.ofNat_le.mpr (hJ_min Jd ⟨d, hfeas⟩)).trans_eq hJd_eq
  have hJStar_eq : (JStar : ℤ) =
      min (Int.ceil (optBeta εBar M ρ k₁)) (Int.ceil (optBeta εBar M ρ k₂)) := by
    refine le_antisymm (le_min ?_ ?_) ?_
    · simpa [hd₁_real] using hJ_le_ceil d₁
    · simpa [hd₂_real] using hJ_le_ceil d₂
    · obtain ⟨d, hd⟩ := hJ_ex
      rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε] at hd
      exact (hmin_all d).trans hd
  refine ⟨hJStar_eq, ?_⟩
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) k₂).filter
    (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))
  have hS : S.Nonempty := by
    rcases le_total (Int.ceil (optBeta εBar M ρ k₁)) (Int.ceil (optBeta εBar M ρ k₂)) with
      h12 | h21
    · refine ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₁_ge, Int.floor_le_ceil _⟩, ?_⟩⟩
      rw [hJStar_eq, min_eq_left h12]
    · refine ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₂_ge, le_rfl⟩, ?_⟩⟩
      rw [hJStar_eq, min_eq_right h21]
  refine ⟨hS, ?_⟩
  let m : ℤ := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
  let dm : ℕ+ := ⟨m.toNat, Int.lt_toNat.mpr (by omega)⟩
  have hdm_int : (dm : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hdm_feas : IsFeasibleOrder M ρ εBar dm JStar := by
    rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε]
    have : ((dm : ℕ+) : ℝ) = (m : ℝ) := by exact_mod_cast hdm_int
    rw [this, hm_mem.2]
  have hdStar_le_dm : (dStar : ℤ) ≤ m :=
    (Int.ofNat_le.mpr (hd_min dm hdm_feas)).trans_eq hdm_int
  have hdStar_mem_S : (dStar : ℤ) ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by exact_mod_cast dStar.pos, hdStar_le_dm.trans hm_mem.1.2⟩, ?_⟩
    have hd_ceil_le := (isFeasibleOrder_iff_ceil_optBeta_le hρ hε dStar JStar).mp hd_feas
    exact le_antisymm hd_ceil_le (hJ_le_ceil dStar)
  exact le_antisymm hdStar_le_dm (Finset.min'_le S (dStar : ℤ) hdStar_mem_S)

/-- Guarded version of `main.tex`
($1 \le \alpha^*(\overline{\varepsilon}, \rho)$): existence and exact verbatim formulas
 and  for $J^*$ and $d^*$. -/
theorem thm_opt_d_of_one_le_alphaStar {M ρ εBar : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hε : 0 < εBar) (hα : 1 ≤ alphaStar εBar ρ) :
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ εBar dStar JStar ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J) ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar → dStar ≤ d) ∧
      (JStar : ℤ) =
        min (Int.ceil (optBeta εBar M ρ (⌊alphaStar εBar ρ⌋ : ℝ)))
            (Int.ceil (optBeta εBar M ρ (⌈alphaStar εBar ρ⌉ : ℝ))) ∧
      ∃ hS : ((Finset.Icc (1 : ℤ) ⌈alphaStar εBar ρ⌉).filter
          (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).Nonempty,
        (dStar : ℤ) = ((Finset.Icc (1 : ℤ) ⌈alphaStar εBar ρ⌉).filter
          (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).min' hS := by
  obtain ⟨JStar, hJ_ex, hJ_min, dStar, hd_feas, hd_min⟩ := exists_optJ_optD hM hρ hε
  obtain ⟨hJ_eq, hd_eq⟩ :=
    optJ_optD_eq_of_one_le_alphaStar hM hρ hε hα hJ_ex hJ_min hd_feas hd_min
  exact ⟨JStar, dStar, hd_feas, hJ_min, hd_min, hJ_eq, hd_eq⟩

/-- Universal characterization for `thm_opt_d_repaired`: globally for all $M, \rho > 0$ and
$\overline{\varepsilon} > 0$, any minimal feasible $(J^*, d^*)$ satisfies the clamped formulas
with $d_1 = \max(1, \lfloor \alpha^* \rfloor)$ and $d_2 = \max(1, \lceil \alpha^* \rceil)$. -/
theorem optJ_optD_repaired_eq {M ρ εBar : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hε : 0 < εBar)
    {JStar : ℕ} (hJ_ex : ∃ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar)
    (hJ_min : ∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J)
    {dStar : ℕ+} (hd_feas : IsFeasibleOrder M ρ εBar dStar JStar)
    (hd_min : ∀ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar → dStar ≤ d) :
    let d₁ : ℕ := Int.toNat (max 1 ⌊alphaStar εBar ρ⌋)
    let d₂ : ℕ := Int.toNat (max 1 ⌈alphaStar εBar ρ⌉)
    (JStar : ℤ) =
      min (Int.ceil (optBeta εBar M ρ d₁)) (Int.ceil (optBeta εBar M ρ d₂)) ∧
    ∃ hS : ((Finset.Icc 1 d₂).filter
        (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).Nonempty,
      (dStar : ℕ) = ((Finset.Icc 1 d₂).filter
        (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).min' hS := by
  intro d₁ d₂
  by_cases hα : 1 ≤ alphaStar εBar ρ
  · obtain ⟨hJ_eq, hS_int, hd_eq⟩ :=
      optJ_optD_eq_of_one_le_alphaStar hM hρ hε hα hJ_ex hJ_min hd_feas hd_min
    have hfl_ge : 1 ≤ ⌊alphaStar εBar ρ⌋ := Int.le_floor.mpr (by simpa using hα)
    have hcl_ge : 1 ≤ ⌈alphaStar εBar ρ⌉ := hfl_ge.trans (Int.floor_le_ceil _)
    have hd₁_int : (d₁ : ℤ) = ⌊alphaStar εBar ρ⌋ := by
      dsimp [d₁]; rw [max_eq_right hfl_ge, Int.toNat_of_nonneg (by omega)]
    have hd₂_int : (d₂ : ℤ) = ⌈alphaStar εBar ρ⌉ := by
      dsimp [d₂]; rw [max_eq_right hcl_ge, Int.toNat_of_nonneg (by omega)]
    have hd₁_r : (d₁ : ℝ) = (⌊alphaStar εBar ρ⌋ : ℝ) := by exact_mod_cast hd₁_int
    have hd₂_r : (d₂ : ℝ) = (⌈alphaStar εBar ρ⌉ : ℝ) := by exact_mod_cast hd₂_int
    rw [hd₁_r, hd₂_r, ← hJ_eq]
    refine ⟨rfl, ?_⟩
    set S_int := (Finset.Icc (1 : ℤ) ⌈alphaStar εBar ρ⌉).filter
      (fun d : ℤ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))
    set S_nat := (Finset.Icc 1 d₂).filter
      (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))
    have hdStar_mem_int : (dStar : ℤ) ∈ S_int := hd_eq ▸ Finset.min'_mem S_int hS_int
    have hdStar_mem_nat : (dStar : ℕ) ∈ S_nat := by
      rw [Finset.mem_filter, Finset.mem_Icc] at hdStar_mem_int ⊢
      refine ⟨⟨dStar.pos, Int.ofNat_le.mp (hdStar_mem_int.1.2.trans hd₂_int.symm.le)⟩, ?_⟩
      simpa using hdStar_mem_int.2
    refine ⟨⟨dStar, hdStar_mem_nat⟩, ?_⟩
    have hm_int : ((S_nat.min' ⟨dStar, hdStar_mem_nat⟩ : ℕ) : ℤ) ∈ S_int := by
      have hmem := Finset.min'_mem S_nat ⟨dStar, hdStar_mem_nat⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hmem ⊢
      exact ⟨⟨by omega, (Int.ofNat_le.mpr hmem.1.2).trans hd₂_int.le⟩, by simpa using hmem.2⟩
    have hle1 : (dStar : ℤ) ≤ (S_nat.min' ⟨dStar, hdStar_mem_nat⟩ : ℕ) :=
      hd_eq ▸ Finset.min'_le S_int _ hm_int
    have hle2 : S_nat.min' ⟨dStar, hdStar_mem_nat⟩ ≤ (dStar : ℕ) :=
      Finset.min'_le S_nat dStar hdStar_mem_nat
    omega
  · push Not at hα
    have hfl_le0 : ⌊alphaStar εBar ρ⌋ ≤ 0 := by
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) ≤ (⌊alphaStar εBar ρ⌋ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      linarith [Int.floor_le (alphaStar εBar ρ)]
    have hcl_le1 : ⌈alphaStar εBar ρ⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using hα.le)
    have hd₁_eq : d₁ = 1 := by dsimp [d₁]; rw [max_eq_left (by omega)]; rfl
    have hd₂_eq : d₂ = 1 := by dsimp [d₂]; rw [max_eq_left hcl_le1]; rfl
    have hMono := strictMonoOn_optBeta εBar M hρ hε
    have hmax_le : max 0 (alphaStar εBar ρ) ≤ 1 := max_le (by norm_num) hα.le
    have hβ_one_le : ∀ d : ℕ+, optBeta εBar M ρ 1 ≤ optBeta εBar M ρ d := fun d ↦
      hMono.monotoneOn hmax_le (hmax_le.trans (by exact_mod_cast d.pos)) (by exact_mod_cast d.pos)
    have hJ_le_ceil1 : (JStar : ℤ) ≤ Int.ceil (optBeta εBar M ρ 1) := by
      have h0 : 0 ≤ optBeta εBar M ρ 1 := by
        have := lt_optBeta_of_pos hρ hε one_pos (M := M)
        linarith
      let J₁ : ℕ := Int.toNat (Int.ceil (optBeta εBar M ρ 1))
      have hJ₁_eq : (J₁ : ℤ) = Int.ceil (optBeta εBar M ρ 1) :=
        Int.toNat_of_nonneg (Int.ceil_nonneg h0)
      have hfeas : IsFeasibleOrder M ρ εBar 1 J₁ := by
        rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε, PNat.val_ofNat, Nat.cast_one, hJ₁_eq]
      exact (Int.ofNat_le.mpr (hJ_min J₁ ⟨1, hfeas⟩)).trans_eq hJ₁_eq
    have hceil1_le_J : Int.ceil (optBeta εBar M ρ 1) ≤ (JStar : ℤ) := by
      obtain ⟨d, hd⟩ := hJ_ex
      rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε] at hd
      exact (int_ceil_mono (hβ_one_le d)).trans hd
    have hJStar_eq : (JStar : ℤ) = Int.ceil (optBeta εBar M ρ 1) :=
      le_antisymm hJ_le_ceil1 hceil1_le_J
    have h1_feas : IsFeasibleOrder M ρ εBar 1 JStar := by
      rw [isFeasibleOrder_iff_ceil_optBeta_le hρ hε, PNat.val_ofNat, Nat.cast_one, ← hJStar_eq]
    have hdStar_eq1 : dStar = 1 := le_antisymm (hd_min 1 h1_feas) dStar.pos
    rw [hd₁_eq, hd₂_eq]
    refine ⟨by simpa using hJStar_eq, ?_⟩
    have hS : ((Finset.Icc 1 1).filter
        (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩⟩
      simpa using hJStar_eq.symm
    refine ⟨hS, ?_⟩
    have hm := Finset.min'_mem _ hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [hdStar_eq1]; simp only [PNat.val_ofNat]; omega

/-- Globally repaired version of `main.tex`  valid for ALL $M, \rho > 0$
and $\overline{\varepsilon} > 0$: using $d_1 = \max(1, \lfloor \alpha^* \rfloor)$ and
$d_2 = \max(1, \lceil \alpha^* \rceil)$, $J^* = \min(\lceil \beta(d_1) \rceil,
\lceil \beta(d_2) \rceil)$ and $d^*$ is the least $d \in \{1, \dots, d_2\}$ attaining $J^*$. -/
theorem thm_opt_d_repaired {M ρ εBar : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hε : 0 < εBar) :
    let d₁ : ℕ := Int.toNat (max 1 ⌊alphaStar εBar ρ⌋)
    let d₂ : ℕ := Int.toNat (max 1 ⌈alphaStar εBar ρ⌉)
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ εBar dStar JStar ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ εBar d J) → JStar ≤ J) ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ εBar d JStar → dStar ≤ d) ∧
      (JStar : ℤ) =
        min (Int.ceil (optBeta εBar M ρ d₁)) (Int.ceil (optBeta εBar M ρ d₂)) ∧
      ∃ hS : ((Finset.Icc 1 d₂).filter
          (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).Nonempty,
        (dStar : ℕ) = ((Finset.Icc 1 d₂).filter
          (fun d : ℕ ↦ Int.ceil (optBeta εBar M ρ (d : ℝ)) = (JStar : ℤ))).min' hS := by
  obtain ⟨JStar, hJ_ex, hJ_min, dStar, hd_feas, hd_min⟩ := exists_optJ_optD hM hρ hε
  obtain ⟨hJ_eq, hd_eq⟩ := optJ_optD_repaired_eq hM hρ hε hJ_ex hJ_min hd_feas hd_min
  exact ⟨JStar, dStar, hd_feas, hJ_min, hd_min, hJ_eq, hd_eq⟩

end OptimalOrderFormulas

/-! ### 6. Concrete Quantum-Graph Benchmarks (`lassoUnit`, `k5Graph`, `k7Graph`) -/

section ConcreteBenchmarks

private lemma rpow_half_exp_pow {a : ℝ} (ha : 0 < a) :
    (a ^ (1 / 2 : ℝ) * Real.exp (-11 / 12)) ^ 12 = a ^ 6 / Real.exp 1 ^ 11 := by
  rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 12,
    ← Real.rpow_mul ha.le, show (1 / 2 : ℝ) * (12 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.exp_nat_mul, show (12 : ℕ) * (-11 / 12 : ℝ) = -11 by norm_num, Real.exp_neg,
    ← Real.exp_nat_mul, show (11 : ℕ) * (1 : ℝ) = 11 by norm_num, div_eq_mul_inv]

private lemma rpow_quarter_exp_pow {a : ℝ} (ha : 0 < a) :
    (a ^ (1 / 4 : ℝ) * Real.exp (-23 / 24)) ^ 24 = a ^ 6 / Real.exp 1 ^ 23 := by
  rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 4 : ℝ)) 24,
    ← Real.rpow_mul ha.le, show (1 / 4 : ℝ) * (24 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.exp_nat_mul, show (24 : ℕ) * (-23 / 24 : ℝ) = -23 by norm_num, Real.exp_neg,
    ← Real.exp_nat_mul, show (23 : ℕ) * (1 : ℝ) = 23 by norm_num, div_eq_mul_inv]

private lemma rpow_half_gt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h_low : b ^ 12 * (2.7183 : ℝ) ^ 11 < a ^ 6) :
    b < a ^ (1 / 2 : ℝ) * Real.exp (-11 / 12) := by
  have hexp_hi : Real.exp 1 ^ 11 < (2.7183 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_nonneg _) (by norm_num)
  have h1 : b ^ 12 * Real.exp 1 ^ 11 < a ^ 6 := by nlinarith [pow_nonneg hb 12]
  refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
  rw [rpow_half_exp_pow ha]
  exact (lt_div_iff₀ (pow_pos (Real.exp_pos 1) 11)).mpr h1

private lemma rpow_half_lt {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (h_high : a ^ 6 < c ^ 12 * (2.7182 : ℝ) ^ 11) :
    a ^ (1 / 2 : ℝ) * Real.exp (-11 / 12) < c := by
  have hexp_lo : (2.7182 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have h1 : a ^ 6 < c ^ 12 * Real.exp 1 ^ 11 := by nlinarith [pow_nonneg hc 12]
  refine lt_of_pow_lt_pow_left₀ 12 hc ?_
  rw [rpow_half_exp_pow ha]
  exact (div_lt_iff₀ (pow_pos (Real.exp_pos 1) 11)).mpr h1

private lemma rpow_quarter_gt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h_low : b ^ 24 * (2.7183 : ℝ) ^ 23 < a ^ 6) :
    b < a ^ (1 / 4 : ℝ) * Real.exp (-23 / 24) := by
  have hexp_hi : Real.exp 1 ^ 23 < (2.7183 : ℝ) ^ 23 :=
    pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_nonneg _) (by norm_num)
  have h1 : b ^ 24 * Real.exp 1 ^ 23 < a ^ 6 := by nlinarith [pow_nonneg hb 24]
  refine lt_of_pow_lt_pow_left₀ 24 (by positivity) ?_
  rw [rpow_quarter_exp_pow ha]
  exact (lt_div_iff₀ (pow_pos (Real.exp_pos 1) 23)).mpr h1

private lemma rpow_quarter_lt {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (h_high : a ^ 6 < c ^ 24 * (2.7182 : ℝ) ^ 23) :
    a ^ (1 / 4 : ℝ) * Real.exp (-23 / 24) < c := by
  have hexp_lo : (2.7182 : ℝ) ^ 23 < Real.exp 1 ^ 23 :=
    pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
  have h1 : a ^ 6 < c ^ 24 * Real.exp 1 ^ 23 := by nlinarith [pow_nonneg hc 24]
  refine lt_of_pow_lt_pow_left₀ 24 hc ?_
  rw [rpow_quarter_exp_pow ha]
  exact (div_lt_iff₀ (pow_pos (Real.exp_pos 1) 23)).mpr h1

private lemma optBeta_one_quarter_eq (M : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    optBeta (1 / 4) M ρ 1 =
      M + ρ + ρ * ((4 * ρ) ^ (1 / 2 : ℝ) * Real.exp (-11 / 12)) := by
  rw [optBeta_def, mul_one, show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by norm_num,
    show Real.exp (1 / 6) * ρ / (1 / 4) = (4 * ρ) * Real.exp (1 / 6) by ring,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    show (1 / 6 : ℝ) * (1 / 2) = 1 / 12 by norm_num]
  have hexp : Real.exp (-1) * Real.exp (1 / 12) = Real.exp (-11 / 12) := by
    rw [← Real.exp_add]; congr 1; norm_num
  calc
    M + ρ * (1 + Real.exp (-1) * ((4 * ρ) ^ (1 / 2 : ℝ) * Real.exp (1 / 12)))
        = M + ρ + ρ * ((4 * ρ) ^ (1 / 2 : ℝ) * (Real.exp (-1) * Real.exp (1 / 12))) := by ring
    _ = M + ρ + ρ * ((4 * ρ) ^ (1 / 2 : ℝ) * Real.exp (-11 / 12)) := by rw [hexp]

private lemma optBeta_two_quarter_eq (M : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    optBeta (1 / 4) M ρ 2 =
      M + 2 * ρ + 2 * ρ * ((4 * ρ) ^ (1 / 4 : ℝ) * Real.exp (-23 / 24)) := by
  rw [optBeta_def, show (1 / (2 * (2 : ℝ)) : ℝ) = 1 / 4 by norm_num,
    show Real.exp (1 / 6) * ρ / (1 / 4) = (4 * ρ) * Real.exp (1 / 6) by ring,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    show (1 / 6 : ℝ) * (1 / 4) = 1 / 24 by norm_num]
  have hexp : Real.exp (-1) * Real.exp (1 / 24) = Real.exp (-23 / 24) := by
    rw [← Real.exp_add]; congr 1; norm_num
  calc
    M + ρ * 2 * (1 + Real.exp (-1) * ((4 * ρ) ^ (1 / 4 : ℝ) * Real.exp (1 / 24)))
        = M + 2 * ρ + 2 * ρ * ((4 * ρ) ^ (1 / 4 : ℝ) * (Real.exp (-1) * Real.exp (1 / 24))) := by
          ring
    _ = M + 2 * ρ + 2 * ρ * ((4 * ρ) ^ (1 / 4 : ℝ) * Real.exp (-23 / 24)) := by rw [hexp]

private lemma one_lt_alphaStar_lt_two_of_ten_le_le_21 {ρ : ℝ} (h10 : 10 ≤ ρ) (h21 : ρ ≤ 21) :
    1 < alphaStar (1 / 4) ρ ∧ alphaStar (1 / 4) ρ < 2 := by
  have hW_lo : (1 / 2 : ℝ) < Real.lambertW 1 := lambertW_one_gt_half
  have hW_hi : Real.lambertW 1 < 3 / 5 := lambertW_one_lt_three_fifths
  have hexp1_lo : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp1_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlow_exp : Real.exp (16 / 5) < Real.exp (1 / 6) * ρ / (1 / 4) := by
    have hpow : Real.exp (16 / 5) ^ 5 < (40 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (16 / 5 : ℝ) = (16 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1_hi (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
    have h40 : Real.exp (16 / 5) < 40 := lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
    calc
      Real.exp (16 / 5) < 40 := h40
      _ ≤ 4 * ρ := by linarith
      _ ≤ Real.exp (1 / 6) * (4 * ρ) :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
      _ = Real.exp (1 / 6) * ρ / (1 / 4) := by ring
  have hhigh_exp : Real.exp (1 / 6) * ρ / (1 / 4) < Real.exp 6 := by
    have h168 : (168 : ℝ) < Real.exp 6 := by
      rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (168 : ℝ) < (2.5 : ℝ) ^ 6).trans
        (pow_lt_pow_left₀ hexp1_lo (by norm_num) (by norm_num))
    calc
      Real.exp (1 / 6) * ρ / (1 / 4) = 4 * ρ * Real.exp (1 / 6) := by ring
      _ ≤ 4 * 21 * 2 := by gcongr; exact exp_one_sixth_lt_two.le
      _ < Real.exp 6 := by linarith
  have hlog_lo : 16 / 5 < Real.log (Real.exp (1 / 6) * ρ / (1 / 4)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hlow_exp; rwa [Real.log_exp] at h
  have hlog_hi : Real.log (Real.exp (1 / 6) * ρ / (1 / 4)) < 6 := by
    have h := Real.log_lt_log (by positivity) hhigh_exp; rwa [Real.log_exp] at h
  rw [alphaStar_def]
  constructor
  · have hdiv : 1 < Real.log (Real.exp (1 / 6) * ρ / (1 / 4)) / (2 * (1 + Real.lambertW 1)) := by
      rw [one_lt_div (by linarith)]; linarith
    simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv
  · have hdiv : Real.log (Real.exp (1 / 6) * ρ / (1 / 4)) / (2 * (1 + Real.lambertW 1)) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv

private lemma optJ_optD_of_one_lt_alphaStar_lt_two {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hα1 : 1 < alphaStar (1 / 4) ρ) (hα2 : alphaStar (1 / 4) ρ < 2)
    {J : ℕ} {d₀ : ℕ+} (hd₀ : d₀ = 1 ∨ d₀ = 2)
    (h1 : d₀ = 1 → Int.ceil (optBeta (1 / 4) M ρ 1) = (J : ℤ) ∧
      (J : ℤ) ≤ Int.ceil (optBeta (1 / 4) M ρ 2))
    (h2 : d₀ = 2 → Int.ceil (optBeta (1 / 4) M ρ 2) = (J : ℤ) ∧
      (J : ℤ) < Int.ceil (optBeta (1 / 4) M ρ 1)) :
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ (1 / 4) dStar JStar ∧
      (∀ J' : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d J') → JStar ≤ J') ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d JStar → dStar ≤ d) ∧
      JStar = J ∧ dStar = d₀ := by
  obtain ⟨JStar, dStar, hd_feas, hJ_min, hd_min, hJ_eq, hS, hd_eq⟩ :=
    thm_opt_d_of_one_le_alphaStar hM hρ (by norm_num) hα1.le
  have hfl : ⌊alphaStar (1 / 4) ρ⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hcl : ⌈alphaStar (1 / 4) ρ⌉ = 2 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; exact hα2.le⟩
  rw [hfl, hcl] at hJ_eq
  have hm_mem := Finset.min'_mem _ hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
  rcases hd₀ with rfl | rfl
  · obtain ⟨hc1, hc2⟩ := h1 rfl
    have hJStar : JStar = J := by
      have : (JStar : ℤ) = (J : ℤ) := by
        rw [hJ_eq]; simp only [Int.cast_one, Int.cast_ofNat]; rw [hc1, min_eq_left hc2]
      exact_mod_cast this
    have h1_mem : (1 : ℤ) ∈ (Finset.Icc (1 : ℤ) ⌈alphaStar (1 / 4) ρ⌉).filter
        (fun d : ℤ ↦ Int.ceil (optBeta (1 / 4) M ρ (d : ℝ)) = (JStar : ℤ)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by rw [hcl]; norm_num⟩, by simpa [hJStar] using hc1⟩
    have hle := Finset.min'_le _ 1 h1_mem
    have hdStar : dStar = 1 := by
      apply PNat.coe_injective
      have : (dStar : ℤ) = 1 := by linarith [hd_eq, hm_mem.1.1]
      exact_mod_cast this
    exact ⟨JStar, dStar, hd_feas, hJ_min, hd_min, hJStar, hdStar⟩
  · obtain ⟨hc2, hc1⟩ := h2 rfl
    have hJStar : JStar = J := by
      have : (JStar : ℤ) = (J : ℤ) := by
        rw [hJ_eq]; simp only [Int.cast_one, Int.cast_ofNat]; rw [hc2, min_eq_right hc1.le]
      exact_mod_cast this
    have hne1 : ((Finset.Icc (1 : ℤ) ⌈alphaStar (1 / 4) ρ⌉).filter
        (fun d : ℤ ↦ Int.ceil (optBeta (1 / 4) M ρ (d : ℝ)) = (JStar : ℤ))).min' hS ≠ 1 := by
      intro heq
      have hval := hm_mem.2
      rw [heq] at hval
      simp only [Int.cast_one] at hval
      linarith [show (JStar : ℤ) = (J : ℤ) from by exact_mod_cast hJStar]
    have hdStar : dStar = 2 := by
      apply PNat.coe_injective
      have hrange : (dStar : ℤ) = 2 := by
        have h1le := hm_mem.1.1
        have hle2 := hm_mem.1.2.trans_eq hcl
        omega
      exact_mod_cast hrange
    exact ⟨JStar, dStar, hd_feas, hJ_min, hd_min, hJStar, hdStar⟩

/-- Figure 1 benchmark (`main.tex` lines 624, 638): for `lassoUnit`
($M = 2$, $\rho = 2 \mathcal{L} / \ell_{\min} = 12$, $\overline{\varepsilon} = 1/4$),
the unique optimal parameters are $J^* = 48$ and $d^* = 1$. -/
theorem optJ_optD_lassoUnit :
    let M : ℝ := (Fintype.card Bool : ℝ)
    let ρ : ℝ := 2 * (1 / lassoUnit.minOrbitLength) * lassoUnit.totalLen
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ (1 / 4) dStar JStar ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d J) → JStar ≤ J) ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d JStar → dStar ≤ d) ∧
      JStar = 48 ∧ dStar = 1 := by
  intro M ρ
  have hM_eq : M = 2 := by simp [M]
  have hρ_eq : ρ = 12 := two_mul_inv_minOrbitLength_mul_totalLen_lassoUnit
  rw [hM_eq, hρ_eq]
  obtain ⟨hα1, hα2⟩ := one_lt_alphaStar_lt_two_of_ten_le_le_21 (ρ := 12) (by norm_num) (by norm_num)
  refine optJ_optD_of_one_lt_alphaStar_lt_two (by norm_num) (by norm_num) hα1 hα2
    (J := 48) (d₀ := 1) (Or.inl rfl) (fun _ ↦ ?_) (fun h ↦ by contradiction)
  have hlo1 := rpow_half_gt (a := 48) (b := 11 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hhi1 := rpow_half_lt (a := 48) (c := 17 / 6) (by norm_num) (by norm_num) (by norm_num)
  have hlo2 := rpow_quarter_gt (a := 48) (b := 11 / 12) (by norm_num) (by norm_num) (by norm_num)
  have hβ1_lo : (47 : ℝ) < optBeta (1 / 4) 2 12 1 := by
    rw [optBeta_one_quarter_eq 2 (by norm_num)]; norm_num at hlo1 ⊢; linarith
  have hβ1_hi : optBeta (1 / 4) 2 12 1 < 48 := by
    rw [optBeta_one_quarter_eq 2 (by norm_num)]; norm_num at hhi1 ⊢; linarith
  have hβ2_lo : (48 : ℝ) < optBeta (1 / 4) 2 12 2 := by
    rw [optBeta_two_quarter_eq 2 (by norm_num)]; norm_num at hlo2 ⊢; linarith
  exact ⟨Int.ceil_eq_iff.mpr ⟨by norm_num; exact hβ1_lo, by norm_num; exact hβ1_hi.le⟩,
    (Int.lt_ceil.mpr (by norm_num; exact hβ2_lo)).le⟩

/-- Figure 2 benchmark (`main.tex` line 666): for `k5Graph`
($M = 5$, $\rho = 2 \mathcal{L} / \ell_{\min} = 10$, $\overline{\varepsilon} = 1/4$),
the unique optimal parameters are $J^* = 41$ and $d^* = 1$. -/
theorem optJ_optD_k5Graph :
    let M : ℝ := (Fintype.card (Fin 5) : ℝ)
    let ρ : ℝ := 2 * (1 / k5Graph.minOrbitLength) * k5Graph.totalLen
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ (1 / 4) dStar JStar ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d J) → JStar ≤ J) ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d JStar → dStar ≤ d) ∧
      JStar = 41 ∧ dStar = 1 := by
  intro M ρ
  have hM_eq : M = 5 := by simp [M]
  have hρ_eq : ρ = 10 := two_mul_inv_minOrbitLength_mul_totalLen_k5Graph
  rw [hM_eq, hρ_eq]
  obtain ⟨hα1, hα2⟩ := one_lt_alphaStar_lt_two_of_ten_le_le_21 (ρ := 10) (by norm_num) (by norm_num)
  refine optJ_optD_of_one_lt_alphaStar_lt_two (by norm_num) (by norm_num) hα1 hα2
    (J := 41) (d₀ := 1) (Or.inl rfl) (fun _ ↦ ?_) (fun h ↦ by contradiction)
  have hlo1 := rpow_half_gt (a := 40) (b := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hhi1 := rpow_half_lt (a := 40) (c := 13 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hlo2 := rpow_quarter_gt (a := 40) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hβ1_lo : (40 : ℝ) < optBeta (1 / 4) 5 10 1 := by
    rw [optBeta_one_quarter_eq 5 (by norm_num)]; norm_num at hlo1 ⊢; linarith
  have hβ1_hi : optBeta (1 / 4) 5 10 1 < 41 := by
    rw [optBeta_one_quarter_eq 5 (by norm_num)]; norm_num at hhi1 ⊢; linarith
  have hβ2_lo : (41 : ℝ) < optBeta (1 / 4) 5 10 2 := by
    rw [optBeta_two_quarter_eq 5 (by norm_num)]; norm_num at hlo2 ⊢; linarith
  exact ⟨Int.ceil_eq_iff.mpr ⟨by norm_num; exact hβ1_lo, by norm_num; exact hβ1_hi.le⟩,
    (Int.lt_ceil.mpr (by norm_num; exact hβ2_lo)).le⟩

/-- Section 5.4 benchmark (`main.tex` lines 711, 723): for `k7Graph`
($M = 7$, $\rho = 2 \mathcal{L} / \ell_{\min} = 21$, $\overline{\varepsilon} = 1/4$),
the unique optimal parameters are $J^* = 98$ and $d^* = 2$. -/
theorem optJ_optD_k7Graph :
    let M : ℝ := (Fintype.card (Fin 7) : ℝ)
    let ρ : ℝ := 2 * (1 / k7Graph.minOrbitLength) * k7Graph.totalLen
    ∃ JStar : ℕ, ∃ dStar : ℕ+,
      IsFeasibleOrder M ρ (1 / 4) dStar JStar ∧
      (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d J) → JStar ≤ J) ∧
      (∀ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d JStar → dStar ≤ d) ∧
      JStar = 98 ∧ dStar = 2 := by
  intro M ρ
  have hM_eq : M = 7 := by simp [M]
  have hρ_eq : ρ = 21 := two_mul_inv_minOrbitLength_mul_totalLen_k7Graph
  rw [hM_eq, hρ_eq]
  obtain ⟨hα1, hα2⟩ := one_lt_alphaStar_lt_two_of_ten_le_le_21 (ρ := 21) (by norm_num) (by norm_num)
  refine optJ_optD_of_one_lt_alphaStar_lt_two (by norm_num) (by norm_num) hα1 hα2
    (J := 98) (d₀ := 2) (Or.inr rfl) (fun h ↦ by contradiction) (fun _ ↦ ?_)
  have hlo2 := rpow_quarter_gt (a := 84) (b := 8 / 7) (by norm_num) (by norm_num) (by norm_num)
  have hhi2 := rpow_quarter_lt (a := 84) (c := 7 / 6) (by norm_num) (by norm_num) (by norm_num)
  have hlo1 := rpow_half_gt (a := 84) (b := 10 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hβ2_lo : (97 : ℝ) < optBeta (1 / 4) 7 21 2 := by
    rw [optBeta_two_quarter_eq 7 (by norm_num)]; norm_num at hlo2 ⊢; linarith
  have hβ2_hi : optBeta (1 / 4) 7 21 2 < 98 := by
    rw [optBeta_two_quarter_eq 7 (by norm_num)]; norm_num at hhi2 ⊢; linarith
  have hβ1_lo : (98 : ℝ) < optBeta (1 / 4) 7 21 1 := by
    rw [optBeta_one_quarter_eq 7 (by norm_num)]; norm_num at hlo1 ⊢; linarith
  exact ⟨Int.ceil_eq_iff.mpr ⟨by norm_num; exact hβ2_lo, by norm_num; exact hβ2_hi.le⟩,
    Int.lt_ceil.mpr (by norm_num; exact hβ1_lo)⟩

end ConcreteBenchmarks

end Papers.arxiv_2002_02911
