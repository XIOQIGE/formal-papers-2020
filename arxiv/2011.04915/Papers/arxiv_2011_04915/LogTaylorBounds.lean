module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, "Correlation decay and the
   absence of zeros property of partition functions", arXiv:2011.04915,
   https://arxiv.org/abs/2011.04915, DOI: https://doi.org/10.1002/rsa.21083. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04915.RootPowerSums
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Analytic Log-Polynomials, Taylor Truncations, and Barvinok Disk Bounds

This module defines the canonical analytic branch of $\log p(z)$ near the origin for univariate
polynomials with nonvanishing constant term, proves its power-series and iterated-derivative
formulas in terms of reciprocal root power sums, constructs the truncated Taylor polynomial
$T_m(p, z)$ over $\mathbb{C}$ and $\mathbb{R}$, documents raw-formula discrepancies, and establishes
quantitative Barvinok zero-free disk approximation bounds.

## Main declarations

* `polyAnalyticLog`, `exp_polyAnalyticLog`, `hasSum_polyAnalyticLog`,
  `hasFPowerSeriesAt_polyAnalyticLog_zero`, `iteratedDeriv_polyAnalyticLog_zero`: canonical
  analytic branch of $\log p(z)$ near the origin and its power-series and iterated-derivative
  formulas.
* `iteratedDeriv_polyAnalyticLog_zero_ne_paperFormula`, `rawPaperTaylor`,
  `paperRawTaylor_ne_log_eval`: counterexamples to the paper's unadjusted derivative and Taylor
  formulas.
* `truncLogTaylor`, `truncLogTaylor_eq_sum_iteratedDeriv`, `realTruncLogTaylor`,
  `coe_realTruncLogTaylor`: repaired degree-$m$ Taylor polynomial $T_m(p, z)$ over $\mathbb{C}$
  and $\mathbb{R}$.
* `norm_polyAnalyticLog_sub_truncLogTaylor_le`, `abs_realTruncLogTaylor_one_sub_log_le`,
  `exp_realTruncLogTaylor_one_bounds`: quantitative Barvinok Taylor approximation bounds on
  zero-free disks of radius $R_0 > 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:T_mGz` — `truncLogTaylor`, `truncLogTaylor_eq_sum_iteratedDeriv`, `realTruncLogTaylor`
* `eq:f-in-roots` — `iteratedDeriv_polyAnalyticLog_zero` (repaired),
  `iteratedDeriv_polyAnalyticLog_zero_ne_paperFormula` (discrepancy witness)
* `eq:T-taylor` — `truncLogTaylor` (repaired), `rawPaperTaylor`, `paperRawTaylor_ne_log_eval`
  (discrepancy witness)
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open scoped Polynomial
open Polynomial

/-! ### Analytic log-polynomial, Taylor truncations, raw-formula discrepancies, and Barvinok
disk bounds -/

/-- The canonical analytic branch of $\log p(z)$ near $z = 0$ for a complex polynomial
$p \in \mathbb{C}[X]$, given by
$\log p(0) + \sum_{\zeta \in \mathrm{roots}(p)} \log(1 - z / \zeta)$. -/
noncomputable def polyAnalyticLog (p : ℂ[X]) (z : ℂ) : ℂ :=
  Complex.log (p.eval 0) + (p.roots.map fun ζ ↦ Complex.log (1 - z / ζ)).sum

lemma polyAnalyticLog_def (p : ℂ[X]) (z : ℂ) :
    polyAnalyticLog p z =
      Complex.log (p.eval 0) + (p.roots.map fun ζ ↦ Complex.log (1 - z / ζ)).sum :=
  rfl

@[simp, grind =]
lemma polyAnalyticLog_zero_right (p : ℂ[X]) :
    polyAnalyticLog p 0 = Complex.log (p.eval 0) := by
  simp [polyAnalyticLog]

@[simp, grind =]
lemma polyAnalyticLog_C (c : ℂ) (z : ℂ) :
    polyAnalyticLog (C c) z = Complex.log c := by
  simp [polyAnalyticLog]

@[simp, grind =]
lemma polyAnalyticLog_one (z : ℂ) :
    polyAnalyticLog (1 : ℂ[X]) z = 0 := by
  simp [polyAnalyticLog]

private lemma exp_multiset_sum (s : Multiset ℂ) :
    Complex.exp s.sum = (s.map Complex.exp).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

/-- Whenever $p(0) \neq 0$ and $|z| < |\zeta|$ for every root $\zeta$ of $p$, exponentiating
`polyAnalyticLog p z` recovers `p.eval z`. -/
theorem exp_polyAnalyticLog {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) {z : ℂ}
    (hz : ∀ ζ ∈ p.roots, ‖z‖ < ‖ζ‖) :
    Complex.exp (polyAnalyticLog p z) = p.eval z := by
  rw [polyAnalyticLog, Complex.exp_add, Complex.exp_log hp0, exp_multiset_sum, Multiset.map_map,
    eval_eq_eval_zero_mul_prod_one_sub_div hp0 z]
  congr 2
  refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_roots_of_eval_zero_ne_zero hp0 hζ
  have hlt : ‖z / ζ‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hζ0)).mpr (hz ζ hζ)
  have hne : 1 - z / ζ ≠ 0 := by
    intro h0
    have h1 : z / ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact Complex.exp_log hne

private lemma hasSum_multiset_sum {α : Type*} (s : Multiset α) (f : α → ℕ → ℂ) (g : α → ℂ)
    (h : ∀ a ∈ s, HasSum (f a) (g a)) :
    HasSum (fun k ↦ (s.map fun a ↦ f a k).sum) (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    simpa using ha.add hs

/-- **Power-series expansion of `polyAnalyticLog`**: if $p(0) \neq 0$ and $|z| < |\zeta|$ for
every complex root $\zeta$ of $p$, then
$$\sum_{k=0}^\infty -\frac{\mathrm{recipRootSum}(p, k + 1)}{k + 1} z^{k+1}
  = \mathrm{polyAnalyticLog}(p, z) - \log p(0).$$ -/
theorem hasSum_polyAnalyticLog {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) {z : ℂ}
    (hz : ∀ ζ ∈ p.roots, ‖z‖ < ‖ζ‖) :
    HasSum (fun k : ℕ ↦ -recipRootSum p (k + 1) / ((k + 1 : ℕ) : ℂ) * z ^ (k + 1))
      (polyAnalyticLog p z - Complex.log (p.eval 0)) := by
  have hmain := hasSum_multiset_sum p.roots
    (fun ζ k ↦ ζ⁻¹ ^ (k + 1) * (-1 / ((k + 1 : ℕ) : ℂ) * z ^ (k + 1)))
    (fun ζ ↦ Complex.log (1 - z / ζ)) fun ζ hζ ↦ ?_
  · have hval : polyAnalyticLog p z - Complex.log (p.eval 0) =
        (p.roots.map fun ζ ↦ Complex.log (1 - z / ζ)).sum := by
      simp [polyAnalyticLog]
    rw [hval]
    refine hmain.congr_fun fun k ↦ ?_
    rw [Multiset.sum_map_mul_right, ← recipRootSum_def]
    ring
  · have hζ0 : ζ ≠ 0 := ne_zero_of_mem_roots_of_eval_zero_ne_zero hp0 hζ
    have hlt : ‖z / ζ‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hζ0)).mpr (hz ζ hζ)
    have hneg := (Complex.hasSum_taylorSeries_neg_log' hlt).neg
    rw [neg_neg] at hneg
    refine hneg.congr_fun fun k ↦ ?_
    rw [div_eq_inv_mul z ζ, mul_pow, Nat.cast_add, Nat.cast_one]
    ring

private lemma exists_pos_le_norm_multiset : ∀ s : Multiset ℂ, (∀ ζ ∈ s, ζ ≠ 0) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ζ ∈ s, r₀ ≤ ‖ζ‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    exact ⟨1, one_pos, by simp⟩
  | cons a s ih =>
    intro hne
    have ha : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
    rcases ih (fun b hb ↦ hne b (Multiset.mem_cons_of_mem hb)) with ⟨r, hr, hs⟩
    refine ⟨min ‖a‖ r, lt_min (norm_pos_iff.mpr ha) hr, fun ζ hζ ↦ ?_⟩
    rcases Multiset.mem_cons.mp hζ with rfl | hζs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs ζ hζs)

private lemma norm_recipRootSum_mul_pow_le {p : ℂ[X]} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hroots : ∀ ζ ∈ p.roots, r₀ ≤ ‖ζ‖) (k : ℕ) :
    ‖recipRootSum p k‖ * r₀ ^ k ≤ (Multiset.card p.roots : ℝ) := by
  have h1 : ‖recipRootSum p k‖ * r₀ ^ k ≤
      ((p.roots.map fun ζ ↦ ‖ζ⁻¹ ^ k‖).sum) * r₀ ^ k := by
    rw [recipRootSum_def]
    gcongr
    exact (norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map]; rfl)
  have h2 : ((p.roots.map fun ζ ↦ ‖ζ⁻¹ ^ k‖).sum) * r₀ ^ k =
      (p.roots.map fun ζ ↦ (r₀ / ‖ζ‖) ^ k).sum := by
    rw [← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun ζ _ ↦ ?_
    rw [norm_pow, norm_inv, ← mul_pow, inv_mul_eq_div]
  have h3 : (p.roots.map fun ζ ↦ (r₀ / ‖ζ‖) ^ k).sum ≤
      (p.roots.map fun _ ↦ (1 : ℝ)).sum := by
    refine Multiset.sum_map_le_sum_map _ _ fun ζ hζ ↦ ?_
    have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hr₀ (hroots ζ hζ)
    exact pow_le_one₀ (by positivity) ((div_le_one hζ_pos).mpr (hroots ζ hζ))
  calc
    ‖recipRootSum p k‖ * r₀ ^ k ≤ (p.roots.map fun _ ↦ (1 : ℝ)).sum :=
      h1.trans (h2.le.trans h3)
    _ = (Multiset.card p.roots : ℝ) := by simp

/-- **Analytic power series of `polyAnalyticLog` at `0`**: for every $p \in \mathbb{C}[X]$ with
$p(0) \neq 0$, `polyAnalyticLog p` admits a convergent formal power series around $0$ with
constant term $\log p(0)$ and $k$-th coefficient $-\mathrm{recipRootSum}(p, k) / k$ for
$k \ge 1$. -/
theorem hasFPowerSeriesAt_polyAnalyticLog_zero {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) :
    HasFPowerSeriesAt (polyAnalyticLog p)
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
        if k = 0 then Complex.log (p.eval 0) else -recipRootSum p k / (k : ℂ)) 0 := by
  rcases exists_pos_le_norm_multiset p.roots
      (fun ζ hζ ↦ ne_zero_of_mem_roots_of_eval_zero_ne_zero hp0 hζ) with ⟨r₀, hr₀, hroots⟩
  let r_nn : NNReal := ⟨r₀, hr₀.le⟩
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then Complex.log (p.eval 0) else -recipRootSum p k / (k : ℂ)
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  refine ⟨(r_nn : ENNReal), ⟨?_, ?_, ?_⟩⟩
  · refine P.le_radius_of_bound (max ‖c 0‖ (Multiset.card p.roots : ℝ)) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases n with _ | k
    · simp [r_nn]
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hdiv : ‖c (k + 1)‖ ≤ ‖recipRootSum p (k + 1)‖ := by
        dsimp [c]
        rw [norm_div, norm_neg, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) hk1
      have hr_eq : (r_nn : ℝ) = r₀ := rfl
      calc
        ‖c (k + 1)‖ * (r_nn : ℝ) ^ (k + 1)
          ≤ ‖recipRootSum p (k + 1)‖ * r₀ ^ (k + 1) := by
            rw [hr_eq]
            gcongr
        _ ≤ (Multiset.card p.roots : ℝ) :=
            norm_recipRootSum_mul_pow_le hr₀ hroots (k + 1)
        _ ≤ max ‖c 0‖ (Multiset.card p.roots : ℝ) := le_max_right _ _
  · exact ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr hr₀)
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm] at hy
    have hy_roots : ∀ ζ ∈ p.roots, ‖y‖ < ‖ζ‖ := fun ζ hζ ↦ lt_of_lt_of_le hy (hroots ζ hζ)
    rw [zero_add]
    have hshift := hasSum_polyAnalyticLog hp0 hy_roots
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      hshift

@[simp, grind =]
lemma iteratedDeriv_polyAnalyticLog_zero_zero (p : ℂ[X]) :
    iteratedDeriv 0 (polyAnalyticLog p) 0 = Complex.log (p.eval 0) := by
  simp

/-- **Iterated derivative of `polyAnalyticLog` at `0`**: for every $p \in \mathbb{C}[X]$ with
$p(0) \neq 0$ and every integer $k \ge 1$,
$$f^{(k)}(0) = -(k - 1)! \,\mathrm{recipRootSum}(p, k).$$ -/
theorem iteratedDeriv_polyAnalyticLog_zero {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    iteratedDeriv k (polyAnalyticLog p) 0 = -((k - 1).factorial : ℂ) * recipRootSum p k := by
  rcases hasFPowerSeriesAt_polyAnalyticLog_zero hp0 with ⟨r, hpr⟩
  have hfact := hpr.factorial_smul (1 : ℂ) k
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfact, FormalMultilinearSeries.ofScalars_apply_eq]
  have hk_ne : k ≠ 0 := by omega
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred hk_ne]
  simp only [hk_ne, ↓reduceIte, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul, hfac]
  calc
    (k : ℂ) * ((k - 1).factorial : ℂ) * (-recipRootSum p k / (k : ℂ))
      = ((k : ℂ) / (k : ℂ)) * (-((k - 1).factorial : ℂ) * recipRootSum p k) := by ring
    _ = -((k - 1).factorial : ℂ) * recipRootSum p k := by rw [div_self hkC, one_mul]

/-- On $p(X) = 1 + \frac{1}{2} X$ at $k = 2$, $p(0) = 1 \neq 0$ and $f''(0) = -1/4$, whereas the
unadjusted formula $k! (-1)^k \mathrm{recipRootSum}(p, k)$ evaluates to $+1/2$. -/
theorem iteratedDeriv_polyAnalyticLog_zero_ne_paperFormula :
    iteratedDeriv 2 (polyAnalyticLog (1 + C (1 / 2 : ℂ) * X)) 0 ≠
      (Nat.factorial 2 : ℂ) * (-1 : ℂ) ^ 2 * recipRootSum (1 + C (1 / 2 : ℂ) * X) 2 := by
  let p : ℂ[X] := 1 + C (1 / 2 : ℂ) * X
  have hp_eq : p = 1 - C (-1 / 2 : ℂ) * X := by
    dsimp [p]
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, C_neg]
    ring
  have hp0 : p.eval 0 ≠ 0 := by
    simp [p]
  have hrec : recipRootSum p 2 = 1 / 4 := by
    rw [hp_eq, recipRootSum_one_sub_C_mul_X (by norm_num)]
    norm_num
  have hderiv : iteratedDeriv 2 (polyAnalyticLog p) 0 = -1 / 4 := by
    rw [iteratedDeriv_polyAnalyticLog_zero hp0 (by omega), hrec]
    norm_num
  change iteratedDeriv 2 (polyAnalyticLog p) 0 ≠
    (Nat.factorial 2 : ℂ) * (-1 : ℂ) ^ 2 * recipRootSum p 2
  rw [hderiv, hrec]
  norm_num

/-- The unadjusted degree-$m$ Taylor expression
$\sum_{k=0}^m z^k (-1)^k \mathrm{recipRootSum}(p, k)$. -/
noncomputable def rawPaperTaylor (p : ℂ[X]) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), z ^ k * (-1 : ℂ) ^ k * recipRootSum p k

lemma rawPaperTaylor_def (p : ℂ[X]) (m : ℕ) (z : ℂ) :
    rawPaperTaylor p m z = ∑ k ∈ Finset.range (m + 1), z ^ k * (-1 : ℂ) ^ k * recipRootSum p k :=
  rfl

@[simp, grind =]
lemma rawPaperTaylor_zero_left (p : ℂ[X]) (z : ℂ) :
    rawPaperTaylor p 0 z = (Multiset.card p.roots : ℂ) := by
  simp [rawPaperTaylor]

/-- On $p(X) = 1 + \frac{1}{2} X$ (which satisfies $p(0) = 1$, $p(1) = 3/2$, and is zero-free on
the closed disk $|z| \le 3/2$), exponentiating the real part of `rawPaperTaylor p m 1` strictly
exceeds $(1 + 1/2) p(1)$ for every truncation order $m \ge 1$. -/
theorem paperRawTaylor_ne_log_eval {m : ℕ} (hm : 1 ≤ m) :
    (∀ z : ℂ, ‖z‖ ≤ 3 / 2 → (1 + C (1 / 2 : ℂ) * X).eval z ≠ 0) ∧
      (1 + 1 / 2 : ℝ) * (3 / 2) <
        Real.exp (rawPaperTaylor (1 + C (1 / 2 : ℂ) * X) m 1).re := by
  let p : ℂ[X] := 1 + C (1 / 2 : ℂ) * X
  refine ⟨?_, ?_⟩
  · intro z hz h0
    have hev : (1 + C (1 / 2 : ℂ) * X).eval z = 1 + (1 / 2 : ℂ) * z := by simp
    rw [hev] at h0
    have hz_eq : z = -2 := by linear_combination 2 * h0
    rw [hz_eq] at hz
    norm_num at hz
  · have hp_eq : p = 1 - C (-1 / 2 : ℂ) * X := by
      dsimp [p]
      rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, C_neg]
      ring
    have hrec : ∀ k, recipRootSum p k = (-1 / 2 : ℂ) ^ k := fun k ↦ by
      rw [hp_eq, recipRootSum_one_sub_C_mul_X (by norm_num)]
    have hraw : rawPaperTaylor p m 1 =
        ((∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [rawPaperTaylor]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hrec k, one_pow, one_mul, ← mul_pow]
      congr 1
      norm_num
    have hre : (rawPaperTaylor p m 1).re = ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k := by
      rw [hraw, Complex.ofReal_re]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      omega
    have hge : (3 / 2 : ℝ) ≤ (rawPaperTaylor p m 1).re := by
      rw [hre]
      have hpair : ∑ k ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ k = 3 / 2 := by norm_num
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hexp1 : (3 / 2 : ℝ) + 1 < Real.exp (3 / 2) :=
      Real.add_one_lt_exp (by norm_num)
    have hexp2 : Real.exp (3 / 2) ≤ Real.exp (rawPaperTaylor p m 1).re :=
      Real.exp_le_exp.mpr hge
    change (1 + 1 / 2 : ℝ) * (3 / 2) < Real.exp (rawPaperTaylor p m 1).re
    linarith

/-- The repaired degree-$m$ Taylor polynomial $T_m(p, z)$ of $\log p(z)$ around $z = 0$ over
$\mathbb{C}$:
$$T_m(p, z) = \log p(0) - \sum_{k=1}^m \frac{\mathrm{recipRootSum}(p, k)}{k} z^k.$$ -/
noncomputable def truncLogTaylor (p : ℂ[X]) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.log (p.eval 0) - ∑ k ∈ Finset.Icc 1 m, recipRootSum p k / (k : ℂ) * z ^ k

lemma truncLogTaylor_def (p : ℂ[X]) (m : ℕ) (z : ℂ) :
    truncLogTaylor p m z =
      Complex.log (p.eval 0) - ∑ k ∈ Finset.Icc 1 m, recipRootSum p k / (k : ℂ) * z ^ k :=
  rfl

@[simp, grind =]
lemma truncLogTaylor_zero_left (p : ℂ[X]) (z : ℂ) :
    truncLogTaylor p 0 z = Complex.log (p.eval 0) := by
  simp [truncLogTaylor]

@[simp, grind =]
lemma truncLogTaylor_zero_right (p : ℂ[X]) (m : ℕ) :
    truncLogTaylor p m 0 = Complex.log (p.eval 0) := by
  rw [truncLogTaylor]
  have h0 : ∑ k ∈ Finset.Icc 1 m, recipRootSum p k / (k : ℂ) * (0 : ℂ) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [zero_pow (by omega), mul_zero]
  rw [h0, sub_zero]

/-- **Equivalence of `truncLogTaylor` with the Maclaurin partial sum of `polyAnalyticLog`**:
for every $p \in \mathbb{C}[X]$ with $p(0) \neq 0$,
$$T_m(p, z) = \sum_{k=0}^m \frac{f^{(k)}(0)}{k!} z^k.$$ -/
theorem truncLogTaylor_eq_sum_iteratedDeriv {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (m : ℕ) (z : ℂ) :
    truncLogTaylor p m z =
      ∑ k ∈ Finset.range (m + 1), (iteratedDeriv k (polyAnalyticLog p) 0 / (k.factorial : ℂ)) *
        z ^ k := by
  have h0mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have herase : (Finset.range (m + 1)).erase 0 = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase, iteratedDeriv_polyAnalyticLog_zero_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  rw [truncLogTaylor, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_ne : k ≠ 0 := by omega
  have hfac_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred hk_ne]
  rw [iteratedDeriv_polyAnalyticLog_zero hp0 hk.1, hfac]
  calc
    -(recipRootSum p k / (k : ℂ) * z ^ k)
      = (-recipRootSum p k / (k : ℂ)) * (((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          z ^ k := by rw [div_self hfac_ne, mul_one]; ring
    _ = -((k - 1).factorial : ℂ) * recipRootSum p k /
          ((k : ℂ) * ((k - 1).factorial : ℂ)) * z ^ k := by
        rw [div_mul_div_comm]
        ring

/-- The degree-$m$ Taylor polynomial $T_m(p, z)$ of $\log p(z)$ around $z = 0$ for a real
polynomial $p \in \mathbb{R}[X]$:
$$T_m(p, z) = \log p(0) - \sum_{k=1}^m \frac{\mathrm{realRecipRootSum}(p, k)}{k} z^k.$$ -/
noncomputable def realTruncLogTaylor (p : ℝ[X]) (m : ℕ) (z : ℝ) : ℝ :=
  Real.log (p.eval 0) - ∑ k ∈ Finset.Icc 1 m, realRecipRootSum p k / (k : ℝ) * z ^ k

lemma realTruncLogTaylor_def (p : ℝ[X]) (m : ℕ) (z : ℝ) :
    realTruncLogTaylor p m z =
      Real.log (p.eval 0) - ∑ k ∈ Finset.Icc 1 m, realRecipRootSum p k / (k : ℝ) * z ^ k :=
  rfl

/-- For a real polynomial $p$ with $p(0) = 1$, `realTruncLogTaylor p m z` simplifies to the
purely algebraic sum $-\sum_{k=1}^m \frac{\mathrm{realRecipRootSum}(p, k)}{k} z^k$. -/
lemma realTruncLogTaylor_of_eval_zero_eq_one {p : ℝ[X]} (hp0 : p.eval 0 = 1) (m : ℕ) (z : ℝ) :
    realTruncLogTaylor p m z =
      -∑ k ∈ Finset.Icc 1 m, realRecipRootSum p k / (k : ℝ) * z ^ k := by
  simp [realTruncLogTaylor, hp0]

/-- Exponentiating `realTruncLogTaylor p m z` when $p(0) > 0$ factors out $p(0)$ cleanly. -/
lemma exp_realTruncLogTaylor_eq_eval_zero_mul_exp {p : ℝ[X]} (hp0 : 0 < p.eval 0) (m : ℕ)
    (z : ℝ) :
    Real.exp (realTruncLogTaylor p m z) =
      p.eval 0 * Real.exp (-∑ k ∈ Finset.Icc 1 m, realRecipRootSum p k / (k : ℝ) * z ^ k) := by
  rw [realTruncLogTaylor, sub_eq_add_neg, Real.exp_add, Real.exp_log hp0]

@[simp, grind =]
lemma exp_realTruncLogTaylor_zero_left {p : ℝ[X]} (hp0 : 0 < p.eval 0) (z : ℝ) :
    Real.exp (realTruncLogTaylor p 0 z) = p.eval 0 := by
  simp [exp_realTruncLogTaylor_eq_eval_zero_mul_exp hp0]

@[simp, grind =]
lemma exp_realTruncLogTaylor_zero_right {p : ℝ[X]} (hp0 : 0 < p.eval 0) (m : ℕ) :
    Real.exp (realTruncLogTaylor p m 0) = p.eval 0 := by
  rw [exp_realTruncLogTaylor_eq_eval_zero_mul_exp hp0]
  have h0 : ∑ k ∈ Finset.Icc 1 m, realRecipRootSum p k / (k : ℝ) * (0 : ℝ) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [zero_pow (by omega), mul_zero]
  rw [h0, neg_zero, Real.exp_zero, mul_one]

/-- Scaling a real polynomial by a positive constant $c > 0$ multiplies
`Real.exp (realTruncLogTaylor p m z)` by $c$. -/
lemma exp_realTruncLogTaylor_C_mul {c : ℝ} (hc : 0 < c) {p : ℝ[X]} (hp0 : 0 < p.eval 0) (m : ℕ)
    (z : ℝ) :
    Real.exp (realTruncLogTaylor (C c * p) m z) = c * Real.exp (realTruncLogTaylor p m z) := by
  have hcp0 : 0 < (C c * p).eval 0 := by
    rw [eval_mul, eval_C]
    exact mul_pos hc hp0
  rw [exp_realTruncLogTaylor_eq_eval_zero_mul_exp hcp0,
    exp_realTruncLogTaylor_eq_eval_zero_mul_exp hp0, eval_mul, eval_C, mul_assoc]
  refine congrArg (fun x ↦ c * (p.eval 0 * Real.exp (-x))) ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realRecipRootSum_C_mul hc.ne']

/-- For any real polynomial $p \in \mathbb{R}[X]$ with $p(0) > 0$, coercing
`realTruncLogTaylor p m z` to $\mathbb{C}$ agrees with the complex truncated log-Taylor
polynomial of $p_{\mathbb{C}}$. -/
theorem coe_realTruncLogTaylor {p : ℝ[X]} (hp0 : 0 < p.eval 0) (m : ℕ) (z : ℝ) :
    ((realTruncLogTaylor p m z : ℝ) : ℂ) =
      truncLogTaylor (p.map (algebraMap ℝ ℂ)) m (z : ℂ) := by
  rw [realTruncLogTaylor, truncLogTaylor]
  push_cast
  have hev0 : (p.map (algebraMap ℝ ℂ)).eval 0 = ((p.eval 0 : ℝ) : ℂ) := by
    simpa [eval_map] using eval₂_hom (algebraMap ℝ ℂ) (0 : ℝ)
  rw [Complex.ofReal_log hp0.le, hev0]
  refine congrArg (Complex.log ((p.eval 0 : ℝ) : ℂ) - ·) ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_realRecipRootSum hp0.ne']

private lemma logTaylor_neg_eq_neg_sum_Icc (m : ℕ) (w : ℂ) :
    Complex.logTaylor (m + 1) (-w) = -∑ k ∈ Finset.Icc 1 m, w ^ k / (k : ℂ) := by
  have h0mem : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  rw [Complex.logTaylor, ← Finset.add_sum_erase _ _ h0mem]
  have herase : (Finset.range (m + 1)).erase 0 = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase]
  simp only [Nat.cast_zero, div_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : ℂ) ^ (k + 1) * (-w) ^ k = -(w ^ k) := by
    rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, ← pow_add,
      show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hsign, neg_div]

/-- Root-count form of the Barvinok zero-free disk Taylor error bound at $z = 1$: if
$p \in \mathbb{C}[X]$ has no complex zeros in the closed disk $|z| \le R_0$ with $R_0 > 1$, then
$$\|\mathrm{polyAnalyticLog}(p, 1) - T_m(p, 1)\|
  \le \frac{\#\mathrm{roots}(p)}{R_0 - 1} R_0^{-m}.$$ -/
theorem norm_polyAnalyticLog_sub_truncLogTaylor_le_card_roots {p : ℂ[X]} {R₀ : ℝ} (hR : 1 < R₀)
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R₀ → p.eval z ≠ 0) (m : ℕ) :
    ‖polyAnalyticLog p 1 - truncLogTaylor p m 1‖ ≤
      (Multiset.card p.roots : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m := by
  have hR_pos : 0 < R₀ := zero_lt_one.trans hR
  have hR_sub : 0 < R₀ - 1 := sub_pos.mpr hR
  have hsum_Icc : ∑ k ∈ Finset.Icc 1 m, recipRootSum p k / (k : ℂ) * (1 : ℂ) ^ k =
      -(p.roots.map fun ζ ↦ Complex.logTaylor (m + 1) (-ζ⁻¹)).sum := by
    have hswap : ∑ k ∈ Finset.Icc 1 m, recipRootSum p k / (k : ℂ) * (1 : ℂ) ^ k =
        ∑ k ∈ Finset.Icc 1 m, (p.roots.map fun ζ ↦ ζ⁻¹ ^ k / (k : ℂ)).sum := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, recipRootSum_def, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
      simp_rw [div_eq_mul_inv]
    rw [hswap]
    have hcomm : ∀ s : Multiset ℂ,
        ∑ k ∈ Finset.Icc 1 m, (s.map fun ζ ↦ ζ⁻¹ ^ k / (k : ℂ)).sum =
          -(s.map fun ζ ↦ Complex.logTaylor (m + 1) (-ζ⁻¹)).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih,
          logTaylor_neg_eq_neg_sum_Icc, neg_add_rev, neg_neg]
        ring
    exact hcomm p.roots
  have hdiff : polyAnalyticLog p 1 - truncLogTaylor p m 1 =
      (p.roots.map fun ζ ↦ Complex.log (1 - ζ⁻¹) - Complex.logTaylor (m + 1) (-ζ⁻¹)).sum := by
    rw [polyAnalyticLog, truncLogTaylor, hsum_Icc, sub_neg_eq_add]
    have h1div : (p.roots.map fun ζ : ℂ ↦ Complex.log (1 - 1 / ζ)) =
        p.roots.map fun ζ : ℂ ↦ Complex.log (1 - ζ⁻¹) := by
      refine Multiset.map_congr rfl fun ζ _ ↦ ?_
      rw [one_div]
    rw [h1div, add_sub_add_left_eq_sub, ← Multiset.sum_map_sub]
  rw [hdiff]
  have hterm : ∀ ζ ∈ p.roots,
      ‖Complex.log (1 - ζ⁻¹) - Complex.logTaylor (m + 1) (-ζ⁻¹)‖ ≤
        (1 / (R₀ - 1)) * (R₀⁻¹) ^ m := by
    intro ζ hζ
    have hζ_gt : R₀ < ‖ζ‖ := by
      by_contra! hle
      exact hzero ζ hle (isRoot_of_mem_roots hζ)
    have hζ_pos : 0 < ‖ζ‖ := hR_pos.trans hζ_gt
    have hinv_le : ‖ζ⁻¹‖ ≤ R₀⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hR_pos hζ_gt.le
    have hinv_lt : ‖-ζ⁻¹‖ < 1 := by
      rw [norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ (hR.trans hζ_gt)
    have hlog := Complex.norm_log_sub_logTaylor_le m hinv_lt
    rw [← sub_eq_add_neg 1 ζ⁻¹, norm_neg] at hlog
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1sub : (R₀ - 1) / R₀ ≤ 1 - ‖ζ⁻¹‖ := by
      have hdiv : (R₀ - 1) / R₀ = 1 - R₀⁻¹ := by
        rw [sub_div, div_self hR_pos.ne', one_div]
      linarith
    have h1sub_pos : 0 < (R₀ - 1) / R₀ := div_pos hR_sub hR_pos
    have hsub_pos : 0 < 1 - ‖ζ⁻¹‖ := lt_of_lt_of_le h1sub_pos h1sub
    have hstep1 : ‖ζ⁻¹‖ ^ (m + 1) * (1 - ‖ζ⁻¹‖)⁻¹ / ((m : ℝ) + 1) ≤
        ‖ζ⁻¹‖ ^ (m + 1) * (1 - ‖ζ⁻¹‖)⁻¹ :=
      div_le_self (by positivity) hm1
    have hinv_sub : (1 - ‖ζ⁻¹‖)⁻¹ ≤ ((R₀ - 1) / R₀)⁻¹ := inv_anti₀ h1sub_pos h1sub
    have hstep2 : ‖ζ⁻¹‖ ^ (m + 1) * (1 - ‖ζ⁻¹‖)⁻¹ ≤
        (R₀⁻¹) ^ (m + 1) * ((R₀ - 1) / R₀)⁻¹ := by
      gcongr
    have hsimp : (R₀⁻¹) ^ (m + 1) * ((R₀ - 1) / R₀)⁻¹ = (1 / (R₀ - 1)) * (R₀⁻¹) ^ m := by
      calc
        (R₀⁻¹) ^ (m + 1) * ((R₀ - 1) / R₀)⁻¹
          = (R₀⁻¹ * R₀ / (R₀ - 1)) * (R₀⁻¹) ^ m := by
              rw [pow_succ', inv_div]
              ring
        _ = (1 / (R₀ - 1)) * (R₀⁻¹) ^ m := by
              rw [inv_mul_cancel₀ hR_pos.ne']
    exact hlog.trans (hstep1.trans (hstep2.trans hsimp.le))
  calc
    ‖(p.roots.map fun ζ ↦ Complex.log (1 - ζ⁻¹) - Complex.logTaylor (m + 1) (-ζ⁻¹)).sum‖
      ≤ (p.roots.map fun ζ ↦
          ‖Complex.log (1 - ζ⁻¹) - Complex.logTaylor (m + 1) (-ζ⁻¹)‖).sum :=
        (norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map]; rfl)
    _ ≤ (p.roots.map fun _ ↦ (1 / (R₀ - 1)) * (R₀⁻¹) ^ m).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm
    _ = (Multiset.card p.roots : ℝ) * ((1 / (R₀ - 1)) * (R₀⁻¹) ^ m) := by simp
    _ = (Multiset.card p.roots : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m := by ring

/-- **Barvinok zero-free disk Taylor error bound over $\mathbb{C}$**: if $p \in \mathbb{C}[X]$
has degree at most $d$ and no complex zeros in the closed disk $|z| \le R_0$ with $R_0 > 1$, then
$$\|\mathrm{polyAnalyticLog}(p, 1) - T_m(p, 1)\| \le \frac{d}{R_0 - 1} R_0^{-m}.$$ -/
theorem norm_polyAnalyticLog_sub_truncLogTaylor_le {p : ℂ[X]} {d : ℕ} (hd : p.degree ≤ d)
    {R₀ : ℝ} (hR : 1 < R₀) (hzero : ∀ z : ℂ, ‖z‖ ≤ R₀ → p.eval z ≠ 0) (m : ℕ) :
    ‖polyAnalyticLog p 1 - truncLogTaylor p m 1‖ ≤ (d : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m := by
  have hcard : Multiset.card p.roots ≤ d := p.card_roots'.trans (natDegree_le_of_degree_le hd)
  have hR_pos : 0 < R₀ := zero_lt_one.trans hR
  have hR_sub : 0 < R₀ - 1 := sub_pos.mpr hR
  refine (norm_polyAnalyticLog_sub_truncLogTaylor_le_card_roots hR hzero m).trans ?_
  gcongr

/-- **Barvinok zero-free disk Taylor error bound over $\mathbb{R}$**: if $p \in \mathbb{R}[X]$
satisfies $p(0) > 0$, $p(1) > 0$, $\deg p \le d$, and its complexification $p_{\mathbb{C}}$ is
zero-free on the closed disk $|z| \le R_0$ with $R_0 > 1$, then
$$|T_m(p, 1) - \log p(1)| \le \frac{d}{R_0 - 1} R_0^{-m}.$$ -/
theorem abs_realTruncLogTaylor_one_sub_log_le {p : ℝ[X]} (hp0 : 0 < p.eval 0)
    (hp1 : 0 < p.eval 1) {d : ℕ} (hd : p.degree ≤ d) {R₀ : ℝ} (hR : 1 < R₀)
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R₀ → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) (m : ℕ) :
    |realTruncLogTaylor p m 1 - Real.log (p.eval 1)| ≤ (d : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m := by
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hev0 : pC.eval 0 = ((p.eval 0 : ℝ) : ℂ) := by
    simpa [pC, eval_map] using eval₂_hom (algebraMap ℝ ℂ) (0 : ℝ)
  have hpC0 : pC.eval 0 ≠ 0 := by
    rw [hev0]
    exact Complex.ofReal_ne_zero.mpr hp0.ne'
  have hdC : pC.degree ≤ d := degree_map_le.trans hd
  have hroots_gt : ∀ ζ ∈ pC.roots, ‖(1 : ℂ)‖ < ‖ζ‖ := by
    intro ζ hζ
    rw [norm_one]
    by_contra! hle
    exact hzero ζ (hle.trans hR.le) (isRoot_of_mem_roots hζ)
  have hexp := exp_polyAnalyticLog hpC0 hroots_gt
  have hev1 : pC.eval 1 = ((p.eval 1 : ℝ) : ℂ) := by
    simp [pC, eval_map]
  rw [hev1] at hexp
  have hnorm_exp : Real.exp (polyAnalyticLog pC 1).re = p.eval 1 := by
    rw [← Complex.norm_exp, hexp, Complex.norm_real, Real.norm_of_nonneg hp1.le]
  have hre_log : (polyAnalyticLog pC 1).re = Real.log (p.eval 1) := by
    rw [← hnorm_exp, Real.log_exp]
  have hre_trunc : (truncLogTaylor pC m 1).re = realTruncLogTaylor p m 1 := by
    have hcoe := coe_realTruncLogTaylor hp0 m 1
    rw [show p.map (algebraMap ℝ ℂ) = pC from rfl, Complex.ofReal_one] at hcoe
    rw [← hcoe, Complex.ofReal_re]
  calc
    |realTruncLogTaylor p m 1 - Real.log (p.eval 1)|
      = |(polyAnalyticLog pC 1 - truncLogTaylor pC m 1).re| := by
          rw [abs_sub_comm, ← hre_log, ← hre_trunc, Complex.sub_re]
    _ ≤ ‖polyAnalyticLog pC 1 - truncLogTaylor pC m 1‖ := Complex.abs_re_le_norm _
    _ ≤ (d : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m :=
          norm_polyAnalyticLog_sub_truncLogTaylor_le hdC hR hzero m

/-- **Multiplicative partition-function approximation from a zero-free disk**: under the
hypotheses of `abs_realTruncLogTaylor_one_sub_log_le`, for any $\varepsilon \in (0, 1)$, whenever
$\frac{d}{R_0 - 1} R_0^{-m} \le \min(\log(1 + \varepsilon), -\log(1 - \varepsilon))$, we have
$$(1 - \varepsilon) p(1) \le \exp(T_m(p, 1)) \le (1 + \varepsilon) p(1).$$ -/
theorem exp_realTruncLogTaylor_one_bounds {p : ℝ[X]} (hp0 : 0 < p.eval 0) (hp1 : 0 < p.eval 1)
    {d : ℕ} (hd : p.degree ≤ d) {R₀ : ℝ} (hR : 1 < R₀)
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R₀ → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : (d : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m ≤ min (Real.log (1 + ε)) (-Real.log (1 - ε))) :
    (1 - ε) * p.eval 1 ≤ Real.exp (realTruncLogTaylor p m 1) ∧
      Real.exp (realTruncLogTaylor p m 1) ≤ (1 + ε) * p.eval 1 := by
  have habs := (abs_realTruncLogTaylor_one_sub_log_le hp0 hp1 hd hR hzero m).trans hm
  rw [abs_sub_le_iff] at habs
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  refine ⟨?_, ?_⟩
  · have hlo : Real.log (1 - ε) + Real.log (p.eval 1) ≤ realTruncLogTaylor p m 1 := by
      have h2 := habs.2.trans (min_le_right _ _)
      linarith
    calc
      (1 - ε) * p.eval 1
        = Real.exp (Real.log (1 - ε) + Real.log (p.eval 1)) := by
            rw [Real.exp_add, Real.exp_log h1m, Real.exp_log hp1]
      _ ≤ Real.exp (realTruncLogTaylor p m 1) := Real.exp_le_exp.mpr hlo
  · have hhi : realTruncLogTaylor p m 1 ≤ Real.log (1 + ε) + Real.log (p.eval 1) := by
      have h1 := habs.1.trans (min_le_left _ _)
      linarith
    calc
      Real.exp (realTruncLogTaylor p m 1)
        ≤ Real.exp (Real.log (1 + ε) + Real.log (p.eval 1)) := Real.exp_le_exp.mpr hhi
      _ = (1 + ε) * p.eval 1 := by
            rw [Real.exp_add, Real.exp_log h1p, Real.exp_log hp1]

end Papers.arxiv_2011_04915
