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
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# New-Type Degenerate Bell Polynomials and Numbers

Formalizes the theory of new-type degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$
and numbers $\mathrm{Bel}_{n,\lambda}$ from Kim and Kim (`arXiv:2002.02665`, JMAA 2020,
`main.tex` lines 321–503), proved under standard Lean axioms.

## Main declarations

- `thetaOp`: Euler differential operator $\vartheta f(x) = x f'(x)$.
- `hasSum_newDegBellPoly`, `newDegBellPoly_eq_sum`, `newDegBellNum_eq_sum`,
  `newDegBellPoly_zero_left`, `tendsto_newDegBellPoly_zero`: generating function, explicit sum
  representations, and classical $\lambda \to 0$ limit.
- `newDegBellPoly_eq_iterate_thetaOp`, `hasSum_newDegBellPoly_dobinski`: Dobinski's formula in
  operator and infinite-series forms.
- `degPolyExp_zero_eq_newDegBellPoly_series`, `degPolyExp_eq_newDegBellPoly_series_of_inv_nat`,
  `degPolyExp_eq_cDegExp_mul_tsum_of_inv_nat`: sharp valid subcases of Corollary 7.
- `newDegBellPoly_succ`, `newDegBellPoly_succ_eq_deriv`, `deriv_newDegBellPoly`: recurrences and
  derivative identity.
- `sum_degenerateStirlingSecond_mul_inv_two_pow`, `integral_exp_neg_two_mul_degenerateBellPoly`:
  degenerate Stirling–Bernoulli identity and Laplace transform for partially degenerate Bell
  polynomials.
- `degPolyExp_neg_nat`, `mul_degPolyExp_one_neg_nat`, `degPolyExp_one_neg_nat`,
  `newDegBellPoly_eq_sub_degPolyExp`: negative-order evaluations and sharp inversion formula.

## Source correspondence

- `main.tex` (`arXiv:2002.02665`):
  - Eq. (35), line 325: `hasSum_newDegBellPoly`, `tendsto_newDegBellPoly_zero`.
  - Theorem 6 (Dobinski, Eqs. (36)–(37)): `thetaOp`, `newDegBellPoly_eq_iterate_thetaOp`,
    `hasSum_newDegBellPoly_dobinski`.
  - Corollary 7 (Eq. (38), valid subcases): `degPolyExp_zero_eq_newDegBellPoly_series`,
    `degPolyExp_eq_newDegBellPoly_series_of_inv_nat`, `degPolyExp_eq_cDegExp_mul_tsum_of_inv_nat`.
  - Theorems 8, 9, 10 (Eqs. (39)–(47)): `newDegBellPoly_succ`, `newDegBellPoly_succ_eq_deriv`,
    `deriv_newDegBellPoly`.
  - Theorem 11 (Eq. (48)): `newDegBellPoly_eq_sum`, `newDegBellNum_eq_sum`,
    `newDegBellPoly_zero_left`.
  - Theorems 12, 13 (Eqs. (49)–(50)): `integral_exp_neg_two_mul_degenerateBellPoly`,
    `sum_degenerateStirlingSecond_mul_inv_two_pow`.
  - Theorem 14 (Eq. (51)) & Eqs. (52)–(53): `degPolyExp_neg_nat`, `mul_degPolyExp_one_neg_nat`,
    `degPolyExp_one_neg_nat`, `newDegBellPoly_eq_sub_degPolyExp`.

## Formalization Notes

- Corollary 7 (`main.tex:350-355`, Eq. (38)) is false as a general identity (see
  `Papers/arxiv_2002_02665/ErrataCounterexamples.lean` and `README.md#formalization-notes`);
  the sharp valid regimes ($x = 0$, and $\lambda = 1 / m$ with $m < \|\delta\|$) are proved here.
- Line 502 (`main.tex:502`) omits a factor of $x$ in the second numerator; the corrected identity
  is proved in `newDegBellPoly_eq_sub_degPolyExp`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex NNReal ENNReal PowerSeries

namespace Papers.arxiv_2002_02665

/-! ### 1. Generating function (Eq. 35), Theorem 11 (Eq. 48), and $\lambda \to 0$ limit -/

section GeneratingAndSum

private lemma one_add_mul_ne_zero_of_eq_or_slitPlane {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) : 1 + lam * x ≠ 0 :=
  hx.elim (fun h ↦ by simp [h]) Complex.slitPlane_ne_zero

private lemma hasFPowerSeriesAt_ofScalars_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hsum : ∀ t : ℂ, ‖t‖ < r → HasSum (fun n : ℕ ↦ a n * t ^ n) (g t)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let r0 : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hr0_pos : (0 : ℝ≥0) < r0 := NNReal.coe_pos.mp (half_pos hr)
  have hr0_lt : (r0 : ℝ) < r := half_lt_self hr
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have ht_lt : ‖(ρ : ℂ)‖ < r := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg ρ)] using
        (mod_cast hρ : (ρ : ℝ) < r0).trans hr0_lt
    have hnorm := (hsum (ρ : ℂ) ht_lt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg ρ)]
  refine ⟨r0, ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < r := by
    have hy_r0 : ‖y‖ < r0 := by simpa [Metric.mem_eball, edist_zero_right] using hy
    exact hy_r0.trans hr0_lt
  exact (hsum y hy_lt).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma iteratedDeriv_zero_eq_of_eventually_hasSum {f g : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hfg : f =ᶠ[𝓝 0] g) {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : ℂ, ‖t‖ < r → HasSum (fun n : ℕ ↦ a n * t ^ n) (g t)) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * a n := by
  have heq := hf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_ofScalars_of_hasSum hr hsum) hfg
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff ℂ] at heq
  have hn := congrFun heq n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hn]
  field_simp [hfac]

/-- Eq. (35): exponential generating series of `newDegBellPoly lam x` near $t = 0$. -/
theorem hasSum_newDegBellPoly {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) :
    ∃ r > 0, ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun n : ℕ ↦ newDegBellPoly lam x n * t ^ n / (n.factorial : ℂ))
        (cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹) := by
  obtain ⟨r, hr⟩ := (analyticAt_cDegExp_mul_exp_mul_inv hx).hasFPowerSeriesAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℂ) hr.r_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hs := hr.hasSum (hball (by simpa [Metric.mem_ball, dist_zero_right] using ht))
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    newDegBellPoly_def, smul_eq_mul]
  ring

/-- Theorem 11 (Eq. 48): explicit sum expression for `newDegBellPoly lam x n` in terms of
Stirling numbers of the second kind and degenerate falling factorials. -/
theorem newDegBellPoly_eq_sum {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) (n : ℕ) :
    newDegBellPoly lam x n = ∑ k ∈ Finset.range (n + 1),
      degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k * (n.stirlingSecond k : ℂ) := by
  let w : ℂ := x / (1 + lam * x)
  let c : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range (m + 1),
    degenerateDescFactorial lam 1 k * w ^ k * (m.stirlingSecond k : ℂ)
  have ht_zero : Tendsto (fun t : ℂ ↦ ‖lam * (w * (Complex.exp t - 1))‖) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun t : ℂ ↦ ‖lam * (w * (Complex.exp t - 1))‖).tendsto 0
  have hr_zero : Tendsto (fun R : ℝ ↦ ‖lam * w‖ * (Real.exp R - 1)) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun R : ℝ ↦ ‖lam * w‖ * (Real.exp R - 1)).tendsto 0
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (ht_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hr_zero.eventually (gt_mem_nhds one_pos))
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt₁ : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)
  have hr_lt₂ : r < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)
  have hreal_exp : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr_pos.le)
  have hnorm_r : ‖lam * (w * ((Real.exp r - 1 : ℝ) : ℂ))‖ < 1 := by
    have hlt : ‖lam * w‖ * (Real.exp r - 1) < 1 := hball₂ (a := r) (by
      simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hr_pos] using hr_lt₂)
    rwa [← mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hreal_exp]
  let M : ℕ × ℕ → ℝ := fun p ↦
    ‖degenerateDescFactorial lam 1 p.1 * w ^ p.1‖ *
      ((p.2.stirlingSecond p.1 : ℝ) * r ^ p.2 / (p.2.factorial : ℝ))
  have hM_col : ∀ k : ℕ, HasSum (fun m ↦ M (k, m))
      (‖degenerateDescFactorial lam 1 k * w ^ k‖ * ((Real.exp r - 1) ^ k / (k.factorial : ℝ))) :=
    fun k ↦ (Real.hasSum_stirlingSecond_div_factorial k r).mul_left _
  have hM_outer : Summable (fun k : ℕ ↦ ∑' m, M (k, m)) := by
    refine (summable_pow_mul_norm_degExpTerm (Or.inr hnorm_r) 0).congr fun k ↦ ?_
    rw [(hM_col k).tsum_eq]
    have h1 : ‖((Real.exp r : ℂ) - 1) ^ k‖ = (Real.exp r - 1) ^ k := by
      rw [norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hreal_exp]
    simp only [pow_zero, one_mul, mul_pow, Complex.ofReal_sub, Complex.ofReal_one,
      norm_div, norm_mul, h1, Complex.norm_natCast]
    ring
  have hM_sum : Summable M :=
    (summable_prod_of_nonneg fun p ↦ by positivity).mpr ⟨fun k ↦ (hM_col k).summable, hM_outer⟩
  have hsum_eq : ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun m : ℕ ↦ c m / (m.factorial : ℂ) * t ^ m)
        (cDegExp lam 1 (w * (Complex.exp t - 1))) := fun t ht ↦ by
    have hlt_t : ‖lam * (w * (Complex.exp t - 1))‖ < 1 :=
      hball₁ (by simpa [Metric.mem_ball, dist_zero_right] using ht.trans hr_lt₁)
    let F : ℕ × ℕ → ℂ := fun p ↦ degenerateDescFactorial lam 1 p.1 * w ^ p.1 *
      ((p.2.stirlingSecond p.1 : ℂ) * t ^ p.2 / (p.2.factorial : ℂ))
    have hF_sum : Summable F := Summable.of_norm_bounded hM_sum fun p ↦ by
      dsimp [F, M]
      rw [norm_mul, norm_div, norm_mul (p.2.stirlingSecond p.1 : ℂ), norm_pow,
        Complex.norm_natCast, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht.le p.2)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (norm_nonneg _)
    have hF_col : ∀ k : ℕ, HasSum (fun m ↦ F (k, m))
        (degenerateDescFactorial lam 1 k * w ^ k *
          ((Complex.exp t - 1) ^ k / (k.factorial : ℂ))) := fun k ↦
      (Complex.hasSum_stirlingSecond_div_factorial k t).mul_left _
    have hF_outer : HasSum (fun k : ℕ ↦ ∑' m, F (k, m))
        (cDegExp lam 1 (w * (Complex.exp t - 1))) :=
      (hasSum_cDegExp (x := (1 : ℂ)) (Or.inr hlt_t)).congr_fun fun k ↦ by
        rw [(hF_col k).tsum_eq, mul_pow]; ring
    have hcomm := hF_sum.tsum_comm' (fun k ↦ (hF_col k).summable)
      (fun m ↦ hF_sum.prod_symm.prod_factor m)
    have htarget : HasSum (fun m : ℕ ↦ ∑' k : ℕ, F (k, m))
        (cDegExp lam 1 (w * (Complex.exp t - 1))) := by
      have hprod := hF_sum.prod_symm.prod.hasSum
      simp only [Prod.swap_prod_mk] at hprod
      rwa [hcomm, hF_outer.tsum_eq] at hprod
    refine htarget.congr_fun fun m ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · simp only [c, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [F, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  have hid := iteratedDeriv_zero_eq_of_eventually_hasSum
    (analyticAt_cDegExp_mul_exp_mul_inv hx) (cDegExp_mul_exp_mul_inv_eventuallyEq hx)
    hr_pos hsum_eq n
  rw [← newDegBellPoly_def] at hid
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hid, mul_div_cancel₀ _ hfac]

/-- Theorem 11 (special case $x = 1$): explicit sum formula for `newDegBellNum lam n`. -/
theorem newDegBellNum_eq_sum {lam : ℂ} (hlam : lam = 0 ∨ 1 + lam ∈ Complex.slitPlane) (n : ℕ) :
    newDegBellNum lam n = ∑ k ∈ Finset.range (n + 1),
      degenerateDescFactorial lam 1 k * (1 / (1 + lam)) ^ k * (n.stirlingSecond k : ℂ) := by
  rw [newDegBellNum_def, newDegBellPoly_eq_sum (by simpa using hlam)]
  simp

/-- Classical specialization at $\lambda = 0$:
$\mathrm{Bel}_{n,0}(x) = \sum_{k=0}^n S_2(n,k) x^k$. -/
theorem newDegBellPoly_zero_left (x : ℂ) (n : ℕ) :
    newDegBellPoly 0 x n = ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℂ) * x ^ k := by
  rw [newDegBellPoly_eq_sum (Or.inl rfl) n]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [degenerateDescFactorial_zero_left, mul_comm]

/-- Classical limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n,\lambda}(x) = \mathrm{Bel}_{n,0}(x)$
(`main.tex:325`). -/
theorem tendsto_newDegBellPoly_zero (x : ℂ) (n : ℕ) :
    Tendsto (fun lam : ℂ ↦ newDegBellPoly lam x n) (𝓝 0) (𝓝 (newDegBellPoly 0 x n)) := by
  have hev : ∀ᶠ lam : ℂ in 𝓝 0, 1 + lam * x ∈ Complex.slitPlane :=
    ((by fun_prop : Continuous fun lam : ℂ ↦ 1 + lam * x).tendsto 0).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hcongr : (fun lam : ℂ ↦ newDegBellPoly lam x n) =ᶠ[𝓝 0]
      fun lam : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k * (n.stirlingSecond k : ℂ) :=
    hev.mono fun _ hlam ↦ newDegBellPoly_eq_sum (Or.inr hlam) n
  have hlim : Tendsto
      (fun lam : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k * (n.stirlingSecond k : ℂ))
      (𝓝 0) (𝓝 (∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℂ) * x ^ k)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hdeg : Continuous (fun lam : ℂ ↦ degenerateDescFactorial lam 1 k) := by
      simp_rw [degenerateDescFactorial_def]
      exact continuous_finsetProd _ fun j _ ↦ by fun_prop
    have hdiv : ContinuousAt (fun lam : ℂ ↦ x / (1 + lam * x)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by simp)
    have hdeg0 : Tendsto (fun lam : ℂ ↦ degenerateDescFactorial lam 1 k) (𝓝 0) (𝓝 1) := by
      simpa [degenerateDescFactorial_zero_left] using hdeg.tendsto 0
    have hdiv0 : Tendsto (fun lam : ℂ ↦ x / (1 + lam * x)) (𝓝 0) (𝓝 x) := by
      simpa using hdiv.tendsto
    simpa [mul_comm (x ^ k)] using (hdeg0.mul (hdiv0.pow k)).mul_const (n.stirlingSecond k : ℂ)
  rw [newDegBellPoly_zero_left]
  exact hlim.congr' hcongr.symm

end GeneratingAndSum

/-! ### 2. Theorem 6 (Dobinski's formula) and sharp special cases of Corollary 7 -/

section DobinskiAndCor7

/-- Euler differential operator $\vartheta f(x) = x f'(x)$. -/
noncomputable def thetaOp (f : ℂ → ℂ) (x : ℂ) : ℂ := x * deriv f x

/-- Unapplied definitional equation for `thetaOp`. -/
theorem thetaOp_def (f : ℂ → ℂ) : thetaOp f = fun x ↦ x * deriv f x := by
  unfold thetaOp; rfl

/-- Pointwise evaluation of `thetaOp`. -/
@[simp, grind =]
theorem thetaOp_apply (f : ℂ → ℂ) (x : ℂ) : thetaOp f x = x * deriv f x := by
  rw [thetaOp_def]

private lemma isOpen_eq_or_slitPlane (lam : ℂ) :
    IsOpen {z : ℂ | lam = 0 ∨ 1 + lam * z ∈ Complex.slitPlane} := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have heq : {z : ℂ | lam = 0 ∨ 1 + lam * z ∈ Complex.slitPlane} =
        (fun z : ℂ ↦ 1 + lam * z) ⁻¹' Complex.slitPlane := by ext z; simp [hlam]
    rw [heq]
    exact Complex.isOpen_slitPlane.preimage (by fun_prop)

private lemma iteratedDeriv_comp_mul_exp_zero {U : Set ℂ} (hU : IsOpen U) :
    ∀ (n : ℕ) (f : ℂ → ℂ), AnalyticOnNhd ℂ f U → ∀ y ∈ U,
      iteratedDeriv n (fun t ↦ f (y * Complex.exp t)) 0 = (thetaOp^[n]) f y
  | 0, _, _, _, _ => by simp
  | n + 1, f, hf, y, hy => by
    have hev : ∀ᶠ t : ℂ in 𝓝 0, y * Complex.exp t ∈ U :=
      ((by fun_prop : Continuous fun t : ℂ ↦ y * Complex.exp t).tendsto 0).eventually
        (hU.mem_nhds (by simpa using hy))
    have hderiv_eq : deriv (fun t ↦ f (y * Complex.exp t)) =ᶠ[𝓝 0]
        fun t ↦ thetaOp f (y * Complex.exp t) := by
      filter_upwards [hev] with t ht
      have hcomp : HasDerivAt (fun t ↦ f (y * Complex.exp t))
          (deriv f (y * Complex.exp t) * (y * Complex.exp t)) t := by
        simpa [Function.comp_def] using (hf _ ht).differentiableAt.hasDerivAt.comp t
          (by simpa using (Complex.hasDerivAt_exp t).const_mul y)
      rw [hcomp.deriv, thetaOp_apply]
      ring
    have htheta : AnalyticOnNhd ℂ (thetaOp f) U := fun z hz ↦ by
      rw [thetaOp_def]
      exact analyticAt_id.mul (hf.deriv z hz)
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq n,
      iteratedDeriv_comp_mul_exp_zero hU n (thetaOp f) htheta y hy,
      Function.iterate_succ_apply]

/-- Theorem 6 (Dobinski's formula, operator form):
$\mathrm{Bel}_{n,\lambda}(x) = e_\lambda^{-1}(x) (x \frac{d}{dx})^n e_\lambda(x)$. -/
theorem newDegBellPoly_eq_iterate_thetaOp {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) (n : ℕ) :
    newDegBellPoly lam x n = (cDegExp lam 1 x)⁻¹ * (thetaOp^[n]) (cDegExp lam 1) x := by
  have hU := isOpen_eq_or_slitPlane lam
  have han : AnalyticOnNhd ℂ (cDegExp lam 1)
      {z : ℂ | lam = 0 ∨ 1 + lam * z ∈ Complex.slitPlane} := fun z hz ↦
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.Eventually.mono (hU.mem_nhds hz) fun _ hw ↦
        (hasDerivAt_cDegExp_one hw).differentiableAt)
  rw [newDegBellPoly_def,
    show (fun t : ℂ ↦ cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹) =
      fun t : ℂ ↦ (cDegExp lam 1 x)⁻¹ * cDegExp lam 1 (x * Complex.exp t) from
      funext fun _ ↦ mul_comm _ _,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_mul_exp_zero hU n (cDegExp lam 1) han x hx]

private lemma eq_or_slitPlane_of_dobinski_hyp {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) :
    lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane :=
  hx.elim (fun h ↦ h.imp id one_add_mul_mem_slitPlane_of_norm_lt_one) (fun h ↦ Or.inr h.1)

private lemma degenerateDescFactorial_add_index (lam x : ℂ) (j r : ℕ) :
    degenerateDescFactorial lam x (j + r) =
      degenerateDescFactorial lam x j * degenerateDescFactorial lam (x - (j : ℂ) * lam) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, degenerateDescFactorial_succ, degenerateDescFactorial_succ, ih, Nat.cast_add]
    ring

private lemma prod_natCast_sub_eq_descFactorial (d r : ℕ) :
    (∏ i ∈ Finset.range r, ((d : ℂ) - (i : ℂ))) = (d.descFactorial r : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hrd : r ≤ d
    · rw [Nat.cast_sub hrd]; ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hrd)]

private lemma hasSum_degDesc_add_index {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) (j : ℕ) :
    HasSum (fun r : ℕ ↦ degenerateDescFactorial lam 1 (j + r) * x ^ r / (r.factorial : ℂ))
      (degenerateDescFactorial lam 1 j * cDegExp lam 1 x * (1 + lam * x)⁻¹ ^ j) := by
  have hne := one_add_mul_ne_zero_of_eq_or_slitPlane (eq_or_slitPlane_of_dobinski_hyp hx)
  by_cases hj : degenerateDescFactorial lam 1 j = 0
  · simp [degenerateDescFactorial_add_index, hj, hasSum_zero]
  · rcases hx with hx0 | ⟨_, m, hm, rfl⟩
    · have hs := (hasSum_cDegExp (x := 1 - (j : ℂ) * lam) hx0).mul_left
        (degenerateDescFactorial lam 1 j)
      have heq : cDegExp lam (1 - (j : ℂ) * lam) x =
          cDegExp lam 1 x * (1 + lam * x)⁻¹ ^ j := by
        by_cases hlam : lam = 0
        · subst hlam; simp
        · rw [sub_eq_add_neg, cDegExp_add 1 (-((j : ℂ) * lam)) x hne,
            cDegExp_of_ne_zero hlam, cDegExp_of_ne_zero hlam,
            show (-((j : ℂ) * lam)) / lam = -(j : ℂ) from by field_simp [hlam],
            Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
      rw [heq, ← mul_assoc] at hs
      exact hs.congr_fun fun r ↦ by rw [degenerateDescFactorial_add_index]; ring
    · have hjm : j ≤ m := by
        by_contra hlt
        exact hj (degenerateDescFactorial_inv_nat_one_eq_zero hm (Nat.lt_of_not_ge hlt))
      let d : ℕ := m - j
      have hm_eq : m = j + d := (Nat.add_sub_of_le hjm).symm
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlam0 : (m : ℂ)⁻¹ ≠ 0 := inv_ne_zero hm0
      have hterm : ∀ r : ℕ, degenerateDescFactorial ((m : ℂ)⁻¹) (1 - (j : ℂ) * (m : ℂ)⁻¹) r *
          x ^ r / (r.factorial : ℂ) = (d.choose r : ℂ) * ((m : ℂ)⁻¹ * x) ^ r := fun r ↦ by
        rw [show (1 : ℂ) - (j : ℂ) * (m : ℂ)⁻¹ = (d : ℂ) * (m : ℂ)⁻¹ from by
          rw [show (d : ℂ) = (m : ℂ) - (j : ℂ) from by exact_mod_cast (rfl : d = m - j)]
          field_simp [hm0], degenerateDescFactorial_def]
        have hprod : (∏ i ∈ Finset.range r, ((d : ℂ) * (m : ℂ)⁻¹ - (i : ℂ) * (m : ℂ)⁻¹)) =
            (m : ℂ)⁻¹ ^ r * (d.descFactorial r : ℂ) := by
          calc ∏ i ∈ Finset.range r, ((d : ℂ) * (m : ℂ)⁻¹ - (i : ℂ) * (m : ℂ)⁻¹)
              = ∏ i ∈ Finset.range r, (m : ℂ)⁻¹ * ((d : ℂ) - (i : ℂ)) :=
                Finset.prod_congr rfl fun _ _ ↦ by ring
            _ = (m : ℂ)⁻¹ ^ r * (d.descFactorial r : ℂ) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
                  prod_natCast_sub_eq_descFactorial]
        have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_pow]
        field_simp [hr0]
      have hsum_fin : HasSum (fun r : ℕ ↦ (d.choose r : ℂ) * ((m : ℂ)⁻¹ * x) ^ r)
          ((1 + (m : ℂ)⁻¹ * x) ^ d) := by
        have hpow : (1 + (m : ℂ)⁻¹ * x) ^ d =
            ∑ r ∈ Finset.range (d + 1), (d.choose r : ℂ) * ((m : ℂ)⁻¹ * x) ^ r := by
          rw [add_comm, add_pow]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
        rw [hpow]
        exact hasSum_sum_of_ne_finset_zero fun r hr ↦ by
          simp [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hr))]
      have hpow_eq : (1 + (m : ℂ)⁻¹ * x) ^ d =
          cDegExp ((m : ℂ)⁻¹) 1 x * (1 + (m : ℂ)⁻¹ * x)⁻¹ ^ j := by
        rw [cDegExp_of_ne_zero hlam0, one_div, inv_inv, Complex.cpow_natCast, inv_pow,
          eq_mul_inv_iff_mul_eq₀ (pow_ne_zero j hne), ← pow_add, add_comm d j, ← hm_eq]
      rw [hpow_eq] at hsum_fin
      have hs := (hsum_fin.congr_fun hterm).mul_left (degenerateDescFactorial ((m : ℂ)⁻¹) 1 j)
      rw [← mul_assoc] at hs
      exact hs.congr_fun fun r ↦ by rw [degenerateDescFactorial_add_index]; ring

/-- Theorem 6 (Dobinski's formula, series form):
$\mathrm{Bel}_{n,\lambda}(x) =
e_\lambda^{-1}(x) \sum_{k=0}^\infty \frac{(1)_{k,\lambda} k^n x^k}{k!}$,
valid for $\lambda = 0$, $\|\lambda x\| < 1$, or terminating $\lambda = 1/m$ ($m \ge 1$) with
$1 + \lambda x \in \mathrm{slitPlane}$. -/
theorem hasSum_newDegBellPoly_dobinski {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (cDegExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 k * (k : ℂ) ^ n * x ^ k / (k.factorial : ℂ)))
      (newDegBellPoly lam x n) := by
  have hx_slit := eq_or_slitPlane_of_dobinski_hyp hx
  have hcexp0 : cDegExp lam 1 x ≠ 0 :=
    cDegExp_ne_zero (hx_slit.imp id Complex.slitPlane_ne_zero)
  have hterm_j : ∀ j : ℕ,
      HasSum (fun k : ℕ ↦ (cDegExp lam 1 x)⁻¹ *
          (degenerateDescFactorial lam 1 k * (k.descFactorial j : ℂ) * x ^ k / (k.factorial : ℂ)))
        (degenerateDescFactorial lam 1 j * (x / (1 + lam * x)) ^ j) := fun j ↦ by
    have hs := (hasSum_degDesc_add_index hx j).mul_left ((cDegExp lam 1 x)⁻¹ * x ^ j)
    have hid : ((cDegExp lam 1 x)⁻¹ * x ^ j) *
        (degenerateDescFactorial lam 1 j * cDegExp lam 1 x * (1 + lam * x)⁻¹ ^ j) =
        degenerateDescFactorial lam 1 j * (x / (1 + lam * x)) ^ j := by
      rw [div_eq_mul_inv, mul_pow]
      calc ((cDegExp lam 1 x)⁻¹ * x ^ j) *
            (degenerateDescFactorial lam 1 j * cDegExp lam 1 x * (1 + lam * x)⁻¹ ^ j)
          = ((cDegExp lam 1 x)⁻¹ * cDegExp lam 1 x) *
              (degenerateDescFactorial lam 1 j * (x ^ j * (1 + lam * x)⁻¹ ^ j)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hcexp0, one_mul]
    rw [hid] at hs
    refine ((add_right_injective j).hasSum_iff ?_).mp (hs.congr_fun fun r ↦ ?_)
    · intro k hk
      have hkj : k < j := by
        by_contra hle; exact hk ⟨k - j, Nat.add_sub_cancel' (Nat.le_of_not_lt hle)⟩
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
    · simp only [Function.comp_apply]
      have hfac : ((j + r).factorial : ℂ) =
          (r.factorial : ℂ) * ((j + r).descFactorial j : ℂ) := by
        exact_mod_cast (by
          have h := Nat.factorial_mul_descFactorial (n := j + r) (k := j) (Nat.le_add_right j r)
          rwa [Nat.add_sub_cancel_left] at h :
          r.factorial * (j + r).descFactorial j = (j + r).factorial).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hjrf : ((j + r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [pow_add, hfac]
      field_simp [hrf, hjrf]
  have hsum := hasSum_sum fun j (_ : j ∈ Finset.range (n + 1)) ↦
    (hterm_j j).mul_left (n.stirlingSecond j : ℂ)
  rw [show (∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℂ) *
      (degenerateDescFactorial lam 1 j * (x / (1 + lam * x)) ^ j)) =
      newDegBellPoly lam x n from by
    rw [newDegBellPoly_eq_sum hx_slit n]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hpow : (k : ℂ) ^ n = ∑ j ∈ Finset.range (n + 1),
      (n.stirlingSecond j : ℂ) * (k.descFactorial j : ℂ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
  rw [hpow]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sharp special case of Corollary 7 (Eq. 38) at $x = 0$: for $\mathrm{Re}(\delta) > 0$ (and
every $s \in \mathbb{C}$, in particular $\mathrm{Re}(s) > 0$),
$\sum_{n=0}^\infty \binom{-s}{n} \delta^{-(s+n)} \mathrm{Bel}_{n,\lambda}(0) =
e_\lambda(0,\delta \mid s)$. -/
theorem degPolyExp_zero_eq_newDegBellPoly_series (lam : ℂ) {δ : ℂ} (hδ : 0 < δ.re) (s : ℂ) :
    HasSum (fun n : ℕ ↦ Ring.choose (-s) n / δ ^ (s + n) * newDegBellPoly lam 0 n)
      (degPolyExp lam 0 δ s) := by
  rw [degPolyExp_zero_arg lam (forall_add_ne_zero_of_re_pos hδ) s,
    show δ ^ (-s) = Ring.choose (-s) 0 / δ ^ (s + (0 : ℕ)) * newDegBellPoly lam 0 0 from by
      simp [Complex.cpow_neg]]
  exact hasSum_single 0 fun n hn ↦ by simp [newDegBellPoly_zero_arg, hn]

private lemma cpow_add_nat_neg_eq_mul_of_re_pos {k : ℕ} {δ s : ℂ}
    (hδ : 0 < δ.re) (hk : ‖(k : ℂ) / δ‖ < 1) :
    ((k : ℂ) + δ) ^ (-s) = δ ^ (-s) * (1 + (k : ℂ) / δ) ^ (-s) := by
  have hδ0 : δ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hδ; linarith
  have h1re : 0 < (1 + (k : ℂ) / δ).re := by
    have hre : -((k : ℂ) / δ).re ≤ ‖(k : ℂ) / δ‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1ne : 1 + (k : ℂ) / δ ≠ 0 := by intro h; rw [h, Complex.zero_re] at h1re; linarith
  have hmul_eq : δ * (1 + (k : ℂ) / δ) = (k : ℂ) + δ := by field_simp [hδ0]; ring
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hδ))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1re))
  rw [← hmul_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hδ0 h1ne),
    Complex.cpow_def_of_ne_zero hδ0, Complex.cpow_def_of_ne_zero h1ne,
    Complex.log_mul hδ0 h1ne ⟨by linarith, by linarith⟩, add_mul, Complex.exp_add]

/-- Sharp special case of Corollary 7 (Eq. 38) at $\lambda = 1/m$ ($m \ge 1$): when
$\mathrm{Re}(\delta) > 0$, $m < \|\delta\|$, and $1 + x/m \in \mathrm{slitPlane}$,
$\sum_{n=0}^\infty \binom{-s}{n} \delta^{-(s+n)} \mathrm{Bel}_{n,1/m}(x) =
e_{1/m}^{-1}(x) e_{1/m}(x, \delta \mid s)$. -/
theorem degPolyExp_eq_newDegBellPoly_series_of_inv_nat {m : ℕ} (hm : 1 ≤ m) {x δ s : ℂ}
    (hδ : 0 < δ.re) (hnorm : (m : ℝ) < ‖δ‖)
    (hx : 1 + (m : ℂ)⁻¹ * x ∈ Complex.slitPlane) :
    HasSum (fun n : ℕ ↦ Ring.choose (-s) n / δ ^ (s + n) * newDegBellPoly ((m : ℂ)⁻¹) x n)
      ((cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ * degPolyExp ((m : ℂ)⁻¹) x δ s) := by
  have hδ0 : δ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hδ; linarith
  have hdob : ((m : ℂ)⁻¹ = 0 ∨ ‖(m : ℂ)⁻¹ * x‖ < 1) ∨
      (1 + (m : ℂ)⁻¹ * x ∈ Complex.slitPlane ∧ ∃ m' : ℕ, 1 ≤ m' ∧ (m : ℂ)⁻¹ = (m' : ℂ)⁻¹) :=
    Or.inr ⟨hx, m, hm, rfl⟩
  have hterm_k : ∀ k ∈ Finset.range (m + 1),
      HasSum (fun n : ℕ ↦ Ring.choose (-s) n / δ ^ (s + n) *
          ((cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ *
            (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * (k : ℂ) ^ n * x ^ k / (k.factorial : ℂ))))
        ((cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ * (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * x ^ k /
          ((k.factorial : ℂ) * ((k : ℂ) + δ) ^ s))) := fun k hk ↦ by
    have hlt : ‖(k : ℂ) / δ‖ < 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_lt_one (norm_pos_iff.mpr hδ0)).mpr
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_lt hnorm)
    have hbin := (Complex.hasSum_choose_mul_pow (-s) hlt).mul_left
      ((cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ *
        (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * x ^ k / (k.factorial : ℂ)) * δ ^ (-s))
    have hlim_eq : ((cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ *
          (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * x ^ k / (k.factorial : ℂ)) * δ ^ (-s)) *
          (1 + (k : ℂ) / δ) ^ (-s) =
        (cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ * (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * x ^ k /
          ((k.factorial : ℂ) * ((k : ℂ) + δ) ^ s)) := by
      rw [mul_assoc _ (δ ^ (-s)), ← cpow_add_nat_neg_eq_mul_of_re_pos hδ hlt, Complex.cpow_neg]
      ring
    rw [hlim_eq] at hbin
    refine hbin.congr_fun fun n ↦ ?_
    rw [div_pow, Complex.cpow_add _ _ hδ0, Complex.cpow_natCast, Complex.cpow_neg]
    ring
  have hsum := hasSum_sum hterm_k
  have hpoly_eq : ∑ k ∈ Finset.range (m + 1), (cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ *
      (degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * x ^ k /
        ((k.factorial : ℂ) * ((k : ℂ) + δ) ^ s)) =
      (cDegExp ((m : ℂ)⁻¹) 1 x)⁻¹ * degPolyExp ((m : ℂ)⁻¹) x δ s := by
    rw [← Finset.mul_sum, degPolyExp_of_forall_add_ne_zero _ _ (forall_add_ne_zero_of_re_pos hδ),
      tsum_eq_sum]
    intro k hk
    simp [degenerateDescFactorial_inv_nat_one_eq_zero hm (not_lt.mp (Finset.mem_range.not.mp hk))]
  rw [hpoly_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [← Finset.mul_sum, ← (hasSum_newDegBellPoly_dobinski hdob n).tsum_eq, tsum_eq_sum]
  intro k hk
  simp [degenerateDescFactorial_inv_nat_one_eq_zero hm (not_lt.mp (Finset.mem_range.not.mp hk))]

/-- `tsum` form of `degPolyExp_eq_newDegBellPoly_series_of_inv_nat`. -/
theorem degPolyExp_eq_cDegExp_mul_tsum_of_inv_nat {m : ℕ} (hm : 1 ≤ m) {x δ s : ℂ}
    (hδ : 0 < δ.re) (hnorm : (m : ℝ) < ‖δ‖)
    (hx : 1 + (m : ℂ)⁻¹ * x ∈ Complex.slitPlane) :
    degPolyExp ((m : ℂ)⁻¹) x δ s = cDegExp ((m : ℂ)⁻¹) 1 x *
      ∑' n : ℕ, Ring.choose (-s) n / δ ^ (s + n) * newDegBellPoly ((m : ℂ)⁻¹) x n := by
  have hcexp0 : cDegExp ((m : ℂ)⁻¹) 1 x ≠ 0 :=
    cDegExp_ne_zero (Or.inr (Complex.slitPlane_ne_zero hx))
  rw [(degPolyExp_eq_newDegBellPoly_series_of_inv_nat hm hδ hnorm hx).tsum_eq,
    mul_inv_cancel_left₀ hcexp0]

end DobinskiAndCor7

/-! ### 3. Theorems 8, 9, and 10 (Eqs. 39–47) -/

section RecurrenceAndDeriv

private lemma iteratedDeriv_cexp (k : ℕ) : iteratedDeriv k Complex.exp = Complex.exp := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', Complex.deriv_exp, ih]

private lemma iteratedDeriv_const_add_mul_exp (a b : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ a + b * Complex.exp t) 0 = if k = 0 then a + b else b := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_const_add (Nat.succ_pos k), iteratedDeriv_const_mul_field,
      iteratedDeriv_cexp, Complex.exp_zero, mul_one]
    simp

/-- Theorem 8 (Eqs. 39–41): recurrence
$\mathrm{Bel}_{n+1,\lambda}(x) = x \sum_{l=0}^n \binom{n}{l} (\mathrm{Bel}_{l,\lambda}(x) -
\lambda \mathrm{Bel}_{l+1,\lambda}(x))$. -/
theorem newDegBellPoly_succ {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) (n : ℕ) :
    newDegBellPoly lam x (n + 1) =
      x * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℂ) * (newDegBellPoly lam x l - lam * newDegBellPoly lam x (l + 1)) := by
  let f : ℂ → ℂ := fun t ↦ cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_cDegExp_mul_exp_mul_inv hx
  have hev_slit : ∀ᶠ t : ℂ in 𝓝 0, lam = 0 ∨ 1 + lam * (x * Complex.exp t) ∈ Complex.slitPlane :=
    hx.elim (fun h ↦ Filter.Eventually.of_forall fun _ ↦ Or.inl h) fun hsp ↦
      (((by fun_prop : Continuous fun t : ℂ ↦ 1 + lam * (x * Complex.exp t)).tendsto 0).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by simpa using hsp))).mono fun _ ↦ Or.inr
  have heq : (fun t : ℂ ↦ deriv f t * (1 + (lam * x) * Complex.exp t)) =ᶠ[𝓝 0]
      fun t : ℂ ↦ f t * (x * Complex.exp t) := by
    filter_upwards [hev_slit] with t ht
    have hne_t := one_add_mul_ne_zero_of_eq_or_slitPlane ht
    have hf_deriv : HasDerivAt f
        ((cDegExp lam 1 (x * Complex.exp t) * (1 + lam * (x * Complex.exp t))⁻¹ *
          (x * Complex.exp t)) * (cDegExp lam 1 x)⁻¹) t := by
      simpa [f, Function.comp_def] using
        ((hasDerivAt_cDegExp_one ht).comp t
          (by simpa using (Complex.hasDerivAt_exp t).const_mul x)).mul_const
          (cDegExp lam 1 x)⁻¹
    rw [hf_deriv.deriv]
    dsimp [f]
    calc (cDegExp lam 1 (x * Complex.exp t) * (1 + lam * (x * Complex.exp t))⁻¹ *
          (x * Complex.exp t)) * (cDegExp lam 1 x)⁻¹ * (1 + lam * x * Complex.exp t)
        = ((1 + lam * (x * Complex.exp t))⁻¹ * (1 + lam * (x * Complex.exp t))) *
            (cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹ * (x * Complex.exp t)) := by
          ring
      _ = _ := by rw [inv_mul_cancel₀ hne_t, one_mul]
  have hid := heq.iteratedDeriv_eq n
  have h1_cd : ContDiffAt ℂ n (fun t : ℂ ↦ 1 + (lam * x) * Complex.exp t) 0 :=
    (contDiff_const.add (contDiff_const.mul Complex.contDiff_exp)).contDiffAt.of_le le_top
  have h2_cd : ContDiffAt ℂ n (fun t : ℂ ↦ x * Complex.exp t) 0 :=
    (contDiff_const.mul Complex.contDiff_exp).contDiffAt.of_le le_top
  rw [show (fun t : ℂ ↦ deriv f t * (1 + (lam * x) * Complex.exp t)) =
      deriv f * fun t ↦ 1 + (lam * x) * Complex.exp t from rfl,
    show (fun t : ℂ ↦ f t * (x * Complex.exp t)) = f * fun t ↦ x * Complex.exp t from rfl,
    iteratedDeriv_mul (hf_an.deriv.contDiffAt.of_le le_top) h1_cd,
    iteratedDeriv_mul (hf_an.contDiffAt.of_le le_top) h2_cd] at hid
  have hlhs : ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * iteratedDeriv l (deriv f) 0 *
        iteratedDeriv (n - l) (fun t ↦ 1 + (lam * x) * Complex.exp t) 0 =
      newDegBellPoly lam x (n + 1) +
        lam * x * ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
    rw [Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_const_add_mul_exp, ite_eq_left rfl,
      Nat.choose_self, Nat.cast_one, one_mul, ← iteratedDeriv_succ', ← newDegBellPoly_def]
    have hlt_sum : ∑ l ∈ Finset.range n, (n.choose l : ℂ) * iteratedDeriv l (deriv f) 0 *
          iteratedDeriv (n - l) (fun t ↦ 1 + (lam * x) * Complex.exp t) 0 =
        lam * x * ∑ l ∈ Finset.range n, (n.choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [iteratedDeriv_const_add_mul_exp,
        ite_eq_right (fun h ↦ absurd h (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hl))),
        ← iteratedDeriv_succ', ← newDegBellPoly_def]
      ring
    rw [hlt_sum, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    ring
  have hrhs : ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * iteratedDeriv l f 0 *
        iteratedDeriv (n - l) (fun t ↦ x * Complex.exp t) 0 =
      x * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * newDegBellPoly lam x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp, Complex.exp_zero, mul_one,
      ← newDegBellPoly_def]
    ring
  rw [hlhs, hrhs] at hid
  rw [eq_sub_of_add_eq hid, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def ratBellPoly (lam : ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    degenerateDescFactorial lam 1 k * (y / (1 + lam * y)) ^ k * (n.stirlingSecond k : ℂ)

private noncomputable def ratBellDeriv (lam : ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    degenerateDescFactorial lam 1 k * (k : ℂ) * (y / (1 + lam * y)) ^ (k - 1) *
      (1 + lam * y)⁻¹ ^ 2 * (n.stirlingSecond k : ℂ)

private lemma hasDerivAt_ratBellPoly {lam y : ℂ} (hy : 1 + lam * y ≠ 0) (n : ℕ) :
    HasDerivAt (ratBellPoly lam n) (ratBellDeriv lam n y) y := by
  have hu : HasDerivAt (fun z : ℂ ↦ z / (1 + lam * z)) ((1 + lam * y)⁻¹ ^ 2) y := by
    have hden : HasDerivAt (fun z : ℂ ↦ 1 + lam * z) lam y := by
      simpa using ((hasDerivAt_id y).const_mul lam).const_add 1
    refine ((hasDerivAt_id y).div hden hy).congr_deriv ?_
    simp only [id_eq]
    field_simp [hy]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦
    ((hu.pow k).const_mul (degenerateDescFactorial lam 1 k)).mul_const (n.stirlingSecond k : ℂ)
  exact hsum.congr_deriv (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma deriv_newDegBellPoly_eq_ratBellDeriv {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) (n : ℕ) :
    deriv (fun y : ℂ ↦ newDegBellPoly lam y n) x = ratBellDeriv lam n x := by
  have hne := one_add_mul_ne_zero_of_eq_or_slitPlane hx
  have hev : (fun y : ℂ ↦ newDegBellPoly lam y n) =ᶠ[𝓝 x] ratBellPoly lam n :=
    hx.elim (fun h ↦ Filter.Eventually.of_forall fun _ ↦ newDegBellPoly_eq_sum (Or.inl h) n)
      fun hsp ↦ (((by fun_prop : Continuous fun y : ℂ ↦ 1 + lam * y).tendsto x).eventually
        (Complex.isOpen_slitPlane.mem_nhds hsp)).mono fun _ hy ↦
        newDegBellPoly_eq_sum (Or.inr hy) n
  rw [hev.deriv_eq, (hasDerivAt_ratBellPoly hne n).deriv]

/-- Theorem 9 (Eq. 44): differential recurrence
$\mathrm{Bel}_{n+1,\lambda}(x) = \frac{x}{1+\lambda x}
(\mathrm{Bel}_{n,\lambda}'(x) + \mathrm{Bel}_{n,\lambda}(x) +
\lambda x \mathrm{Bel}_{n,\lambda}'(x))$. -/
theorem newDegBellPoly_succ_eq_deriv {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) (n : ℕ) :
    newDegBellPoly lam x (n + 1) = (x / (1 + lam * x)) *
      (deriv (fun y : ℂ ↦ newDegBellPoly lam y n) x + newDegBellPoly lam x n +
        lam * x * deriv (fun y : ℂ ↦ newDegBellPoly lam y n) x) := by
  have hne := one_add_mul_ne_zero_of_eq_or_slitPlane hx
  rw [newDegBellPoly_eq_sum hx (n + 1), deriv_newDegBellPoly_eq_ratBellDeriv hx n,
    newDegBellPoly_eq_sum hx n]
  let u : ℂ := x / (1 + lam * x)
  have hinv : (1 + lam * x)⁻¹ = 1 - lam * u := by dsimp [u]; field_simp [hne]; ring
  have hu_mul : x * (1 + lam * x)⁻¹ ^ 2 = u * (1 - lam * u) := by rw [← hinv]; dsimp [u]; ring
  have h1 : (x / (1 + lam * x)) * (ratBellDeriv lam n x +
      (∑ k ∈ Finset.range (n + 1), degenerateDescFactorial lam 1 k * u ^ k *
        (n.stirlingSecond k : ℂ)) + lam * x * ratBellDeriv lam n x) =
      x * ratBellDeriv lam n x + u * ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * u ^ k * (n.stirlingSecond k : ℂ) := by
    rw [show ratBellDeriv lam n x +
          (∑ k ∈ Finset.range (n + 1), degenerateDescFactorial lam 1 k * u ^ k *
            (n.stirlingSecond k : ℂ)) + lam * x * ratBellDeriv lam n x =
        (1 + lam * x) * ratBellDeriv lam n x +
          ∑ k ∈ Finset.range (n + 1), degenerateDescFactorial lam 1 k * u ^ k *
            (n.stirlingSecond k : ℂ) from by ring, mul_add]
    congr 1
    calc (x / (1 + lam * x)) * ((1 + lam * x) * ratBellDeriv lam n x)
        = ((1 + lam * x)⁻¹ * (1 + lam * x)) * (x * ratBellDeriv lam n x) := by ring
      _ = x * ratBellDeriv lam n x := by rw [inv_mul_cancel₀ hne, one_mul]
  have hx_deriv : x * ratBellDeriv lam n x =
      ∑ k ∈ Finset.range (n + 1),
        (k : ℂ) * degenerateDescFactorial lam 1 k * u ^ k * (n.stirlingSecond k : ℂ) -
      ∑ k ∈ Finset.range (n + 1),
        (k : ℂ) * lam * degenerateDescFactorial lam 1 k * u ^ (k + 1) *
          (n.stirlingSecond k : ℂ) := by
    dsimp [ratBellDeriv]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      change x * (degenerateDescFactorial lam 1 (k + 1) * ((k + 1 : ℕ) : ℂ) * u ^ k *
          (1 + lam * x)⁻¹ ^ 2 * (n.stirlingSecond (k + 1) : ℂ)) = _
      rw [show x * (degenerateDescFactorial lam 1 (k + 1) * ((k + 1 : ℕ) : ℂ) * u ^ k *
            (1 + lam * x)⁻¹ ^ 2 * (n.stirlingSecond (k + 1) : ℂ)) =
          degenerateDescFactorial lam 1 (k + 1) * ((k + 1 : ℕ) : ℂ) * u ^ k *
            (x * (1 + lam * x)⁻¹ ^ 2) * (n.stirlingSecond (k + 1) : ℂ) from by ring, hu_mul]
      rw [pow_succ, pow_succ]
      ring
  have hcomb : (u * ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * u ^ k * (n.stirlingSecond k : ℂ)) -
      ∑ k ∈ Finset.range (n + 1),
        (k : ℂ) * lam * degenerateDescFactorial lam 1 k * u ^ (k + 1) *
          (n.stirlingSecond k : ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 (k + 1) * u ^ (k + 1) * (n.stirlingSecond k : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degenerateDescFactorial_succ, pow_succ]; ring
  have hs1 : ∑ k ∈ Finset.range (n + 1),
      (k : ℂ) * degenerateDescFactorial lam 1 k * u ^ k * (n.stirlingSecond k : ℂ) =
      ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) * degenerateDescFactorial lam 1 (k + 1) *
        u ^ (k + 1) * (n.stirlingSecond (k + 1) : ℂ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  rw [h1, hx_deriv, sub_add_eq_add_sub, add_sub_assoc, hcomb, hs1, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]; ring

/-- Theorem 10 (Eq. 47): derivative formula
$\mathrm{Bel}_{n,\lambda}'(x) = \frac{1}{1+\lambda x} \sum_{l=0}^{n-1} \binom{n}{l}
(\mathrm{Bel}_{l,\lambda}(x) - \lambda \mathrm{Bel}_{l+1,\lambda}(x))$ for all $n \in \mathbb{N}$
(valid at $x = 0$ as well by continuity, and vacuously $0 = 0$ at $n = 0$). -/
theorem deriv_newDegBellPoly {lam x : ℂ} (n : ℕ)
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) :
    deriv (fun y : ℂ ↦ newDegBellPoly lam y n) x = (1 / (1 + lam * x)) *
      ∑ l ∈ Finset.range n, (n.choose l : ℂ) *
        (newDegBellPoly lam x l - lam * newDegBellPoly lam x (l + 1)) := by
  have hne := one_add_mul_ne_zero_of_eq_or_slitPlane hx
  have hev_nz : ∀ y : ℂ, (lam = 0 ∨ 1 + lam * y ∈ Complex.slitPlane) → y ≠ 0 →
      ratBellDeriv lam n y = (1 / (1 + lam * y)) *
        ∑ l ∈ Finset.range n, (n.choose l : ℂ) *
          (ratBellPoly lam l y - lam * ratBellPoly lam (l + 1) y) := fun y hy hy0 ↦ by
    have hny := one_add_mul_ne_zero_of_eq_or_slitPlane hy
    have h9 := newDegBellPoly_succ_eq_deriv hy n
    have h8 := newDegBellPoly_succ hy n
    rw [deriv_newDegBellPoly_eq_ratBellDeriv hy n] at h9
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h8
    have h9' : (1 + lam * y) * newDegBellPoly lam y (n + 1) =
        y * ((1 + lam * y) * ratBellDeriv lam n y + newDegBellPoly lam y n) := by
      rw [h9]; field_simp [hny]; ring
    have hmul : y * ((1 + lam * y) * ratBellDeriv lam n y) =
        y * ∑ l ∈ Finset.range n, (n.choose l : ℂ) *
          (newDegBellPoly lam y l - lam * newDegBellPoly lam y (l + 1)) := by
      linear_combination h8 - h9'
    have hcancel := mul_left_cancel₀ hy0 hmul
    have hrat : ∀ m : ℕ, newDegBellPoly lam y m = ratBellPoly lam m y :=
      newDegBellPoly_eq_sum hy
    simp_rw [hrat] at hcancel
    rw [← hcancel]; field_simp [hny]
  have hcont_rat : ∀ m : ℕ, ContinuousAt (ratBellPoly lam m) x := fun m ↦
    tendsto_finsetSum _ fun k _ ↦ (continuousAt_const.mul ((continuousAt_id.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hne).pow k)).mul
      continuousAt_const
  have hcont_lhs : ContinuousAt (ratBellDeriv lam n) x := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hdiv := continuousAt_id.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hne
    have hinv := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀ hne
    exact (((continuousAt_const.mul continuousAt_const).mul (hdiv.pow (k - 1))).mul
      (hinv.pow 2)).mul continuousAt_const
  have hcont_rhs : ContinuousAt (fun y : ℂ ↦ (1 / (1 + lam * y)) *
      ∑ l ∈ Finset.range n, (n.choose l : ℂ) *
        (ratBellPoly lam l y - lam * ratBellPoly lam (l + 1) y)) x :=
    ((continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hne).mul
      (tendsto_finsetSum _ fun l _ ↦
        continuousAt_const.mul ((hcont_rat l).sub (continuousAt_const.mul (hcont_rat (l + 1))))))
  by_cases hx0 : x = 0
  · have hev_slit : ∀ᶠ y : ℂ in 𝓝 x, lam = 0 ∨ 1 + lam * y ∈ Complex.slitPlane :=
      hx.elim (fun h ↦ Filter.Eventually.of_forall fun _ ↦ Or.inl h) fun hsp ↦
        (((by fun_prop : Continuous fun y : ℂ ↦ 1 + lam * y).tendsto x).eventually
          (Complex.isOpen_slitPlane.mem_nhds hsp)).mono fun _ ↦ Or.inr
    have hev_eq : ratBellDeriv lam n =ᶠ[𝓝[≠] x] fun y : ℂ ↦ (1 / (1 + lam * y)) *
        ∑ l ∈ Finset.range n, (n.choose l : ℂ) *
          (ratBellPoly lam l y - lam * ratBellPoly lam (l + 1) y) := by
      filter_upwards [nhdsWithin_le_nhds hev_slit, self_mem_nhdsWithin] with y hy hyx
      exact hev_nz y hy (by simpa [hx0] using hyx)
    have hlim_eq := tendsto_nhds_unique hcont_lhs.continuousWithinAt.tendsto
      (hcont_rhs.continuousWithinAt.tendsto.congr' hev_eq.symm)
    rw [deriv_newDegBellPoly_eq_ratBellDeriv hx n, hlim_eq]
    simp_rw [newDegBellPoly_eq_sum hx]; rfl
  · rw [deriv_newDegBellPoly_eq_ratBellDeriv hx n, hev_nz x hx hx0]
    simp_rw [newDegBellPoly_eq_sum hx]; rfl

end RecurrenceAndDeriv

/-! ### 4. Theorems 12 and 13 (Eqs. 49–50) -/

section IntegralsAndBernoulli

/-- Theorem 13 (Eq. 50): algebraic identity
$\sum_{k=0}^n (-1)^k 2^{-k-1} k! S_{2,\lambda}(n, k) =
\frac{\beta_{n+1,\lambda} - 2^{n+1}\beta_{n+1,\lambda/2}}{n+1}$ over any field of
characteristic zero. -/
theorem sum_degenerateStirlingSecond_mul_inv_two_pow {K : Type*} [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (2 : K) ^ (-(k : ℤ) - 1) * (k.factorial : K) *
          degenerateStirlingSecond lam n k =
      (Bernoulli.degenerateBernoulliNum lam (n + 1) -
        (2 : K) ^ (n + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (n + 1)) /
        ((n + 1 : ℕ) : K) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hrescale_degExp : PowerSeries.rescale (2 : K) (PowerSeries.degExp (lam / 2) 1) =
      (PowerSeries.degExp lam 1) ^ 2 := by
    rw [sq, ← PowerSeries.degExp_add, one_add_one_eq_two]
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      Algebra.smul_def, Algebra.smul_def, eq_ratCast,
      ← show (2 : K) ^ k * degenerateDescFactorial (lam / 2) 1 k =
        degenerateDescFactorial lam 2 k from by
          rw [pow_mul_degenerateDescFactorial, mul_div_cancel₀ _ h2, mul_one]]
    ring
  let B : K⟦X⟧ := PowerSeries.degenerateBernoulliNumberSeries lam -
    PowerSeries.rescale (2 : K) (PowerSeries.degenerateBernoulliNumberSeries (lam / 2))
  have hdeg_B : (PowerSeries.degExp lam 1 - 1) *
      ((PowerSeries.degExp lam 1 + 1) * B) = (PowerSeries.degExp lam 1 - 1) * PowerSeries.X := by
    have h1 := PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one lam
    have h2s := congrArg (PowerSeries.rescale (2 : K))
      (PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one (lam / 2))
    rw [map_mul, map_sub, map_one, hrescale_degExp, PowerSeries.rescale_X] at h2s
    calc (PowerSeries.degExp lam 1 - 1) * ((PowerSeries.degExp lam 1 + 1) * B)
        = (PowerSeries.degenerateBernoulliNumberSeries lam * (PowerSeries.degExp lam 1 - 1)) *
            (PowerSeries.degExp lam 1 + 1) -
          (PowerSeries.rescale (2 : K) (PowerSeries.degenerateBernoulliNumberSeries (lam / 2)) *
            (PowerSeries.degExp lam 1 ^ 2 - 1)) := by dsimp [B]; ring
      _ = PowerSeries.X * (PowerSeries.degExp lam 1 + 1) -
            PowerSeries.C (2 : K) * PowerSeries.X := by
          rw [h1, h2s]
      _ = _ := by rw [map_ofNat]; ring
  have hXB : (PowerSeries.degExp lam 1 + 1) * B = PowerSeries.X := by
    have hX_eq := congrArg (PowerSeries.degenerateBernoulliNumberSeries lam * ·) hdeg_B
    rw [← mul_assoc (PowerSeries.degenerateBernoulliNumberSeries lam),
      ← mul_assoc (PowerSeries.degenerateBernoulliNumberSeries lam),
      PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one] at hX_eq
    ext k
    simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (k + 1)) hX_eq
  let u : K⟦X⟧ := PowerSeries.degExp lam 1 - 1
  let r : K⟦X⟧ := -(PowerSeries.C (2 : K)⁻¹ * u)
  let S : K⟦X⟧ := PowerSeries.C (2 : K)⁻¹ * ∑ k ∈ Finset.range (n + 1), r ^ k
  have hS_mul : (PowerSeries.degExp lam 1 + 1) * S = 1 - r ^ (n + 1) := by
    have h2_eq : PowerSeries.degExp lam 1 + 1 = PowerSeries.C (2 : K) * (1 - r) := by
      dsimp [r, u]
      rw [mul_sub, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h2, map_one, one_mul,
        map_ofNat]
      ring
    rw [h2_eq]
    calc PowerSeries.C (2 : K) * (1 - r) *
          (PowerSeries.C (2 : K)⁻¹ * ∑ k ∈ Finset.range (n + 1), r ^ k)
        = (PowerSeries.C (2 : K) * PowerSeries.C (2 : K)⁻¹) *
            ((1 - r) * ∑ k ∈ Finset.range (n + 1), r ^ k) := by ring
      _ = 1 - r ^ (n + 1) := by
          rw [← map_mul, mul_inv_cancel₀ h2, map_one, one_mul, ← neg_sub r 1, neg_mul,
            mul_geom_sum, neg_sub]
  have hcoeff := congrArg (PowerSeries.coeff (n + 1))
    (show B - B * r ^ (n + 1) = PowerSeries.X * S by
      calc B - B * r ^ (n + 1) = B * (1 - r ^ (n + 1)) := by ring
        _ = ((PowerSeries.degExp lam 1 + 1) * B) * S := by rw [← hS_mul]; ring
        _ = PowerSeries.X * S := by rw [hXB])
  have hvanish : PowerSeries.coeff (n + 1) (B * r ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_add := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · have hcB : PowerSeries.coeff 0 B = 0 := by
        dsimp [B]
        rw [map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_degenerateBernoulliNumberSeries,
          PowerSeries.constantCoeff_degenerateBernoulliNumberSeries, sub_self]
      rw [hp1, hcB, zero_mul]
    · have hr_pow : r ^ (n + 1) = PowerSeries.C ((-(2 : K)⁻¹) ^ (n + 1)) * u ^ (n + 1) := by
        dsimp [r]
        rw [show -(PowerSeries.C (2 : K)⁻¹ * u) = PowerSeries.C (-(2 : K)⁻¹) * u from by
          rw [map_neg]; ring, mul_pow, ← map_pow]
      have hcu : PowerSeries.coeff p.2 (u ^ (n + 1)) = 0 := by
        dsimp [u]
        rw [PowerSeries.degExp_one_sub_one_pow, PowerSeries.coeff_smul,
          PowerSeries.coeff_degStirlingSecondPow,
          degenerateStirlingSecond_eq_zero_of_lt lam (by omega), mul_zero, smul_zero]
      rw [hr_pow, PowerSeries.coeff_C_mul, hcu, mul_zero, mul_zero]
  have hcoeff_B : PowerSeries.coeff (n + 1) B =
      algebraMap ℚ K (((n + 1).factorial : ℚ)⁻¹) *
        (Bernoulli.degenerateBernoulliNum lam (n + 1) -
          (2 : K) ^ (n + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (n + 1)) := by
    dsimp [B]
    rw [map_sub, PowerSeries.coeff_rescale, ← PowerSeries.degenerateBernoulliSeries_zero_right,
      ← PowerSeries.degenerateBernoulliSeries_zero_right,
      PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degenerateBernoulliSeries,
      ← Bernoulli.degenerateBernoulliNum_def, ← Bernoulli.degenerateBernoulliNum_def]
    ring
  have hcoeff_S : PowerSeries.coeff (n + 1) (PowerSeries.X * S) =
      algebraMap ℚ K ((n.factorial : ℚ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (2 : K) ^ (-(k : ℤ) - 1) * (k.factorial : K) *
          degenerateStirlingSecond lam n k := by
    rw [PowerSeries.coeff_succ_X_mul]
    dsimp [S]
    rw [PowerSeries.coeff_C_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrk : r ^ k = PowerSeries.C ((-1 : K) ^ k * (2 : K)⁻¹ ^ k) * u ^ k := by
      dsimp [r]
      rw [show -(PowerSeries.C (2 : K)⁻¹ * u) = PowerSeries.C ((-1 : K) * (2 : K)⁻¹) * u from by
        rw [map_mul, map_neg, map_one]; ring, mul_pow, ← map_pow, mul_pow]
    rw [hrk, PowerSeries.coeff_C_mul]
    dsimp [u]
    rw [PowerSeries.degExp_one_sub_one_pow, PowerSeries.coeff_smul,
      PowerSeries.coeff_degStirlingSecondPow, smul_eq_mul, one_div,
      show (2 : K) ^ (-(k : ℤ) - 1) = (2 : K)⁻¹ * (2 : K)⁻¹ ^ k from by
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) from by omega, zpow_add₀ h2, zpow_neg_one,
          zpow_neg, zpow_natCast, ← inv_pow]]
    ring
  rw [map_sub, hvanish, sub_zero, hcoeff_B, hcoeff_S] at hcoeff
  have hn_fac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_pos : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmul_fac := congrArg ((n.factorial : K) * ·) hcoeff.symm
  rw [← mul_assoc, show (n.factorial : K) * algebraMap ℚ K ((n.factorial : ℚ)⁻¹) = 1 from by
      rw [map_inv₀, map_natCast, mul_inv_cancel₀ hn_fac], one_mul] at hmul_fac
  rw [hmul_fac, ← mul_assoc,
    show (n.factorial : K) * algebraMap ℚ K (((n + 1).factorial : ℚ)⁻¹) =
        ((n + 1 : ℕ) : K)⁻¹ from by
      rw [map_inv₀, map_natCast, Nat.factorial_succ, Nat.cast_mul]; field_simp [hn_fac, hn1_pos]]
  ring

/-- Theorem 12 (Eq. 49): Laplace integral
$\int_0^\infty e^{-2x} \mathrm{bel}_{n,\lambda}(-x)\,dx =
\frac{\beta_{n+1,\lambda} - 2^{n+1}\beta_{n+1,\lambda/2}}{n+1}$. -/
theorem integral_exp_neg_two_mul_degenerateBellPoly (lam : ℝ) (n : ℕ) :
    ∫ x : ℝ in Ioi 0, Real.exp (-2 * x) * degenerateBellPoly lam (-x) n =
      (Bernoulli.degenerateBernoulliNum lam (n + 1) -
        (2 : ℝ) ^ (n + 1) * Bernoulli.degenerateBernoulliNum (lam / 2) (n + 1)) /
        ((n + 1 : ℕ) : ℝ) := by
  have hint : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x) * x ^ k) (Ioi 0) := fun k ↦ by
    refine (Real.GammaIntegral_convergent (s := (k + 1 : ℝ)) (by positivity)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := hx.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx0 k)),
      add_sub_cancel_right, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hx0 k)
  have heq : (fun x : ℝ ↦ Real.exp (-2 * x) * degenerateBellPoly lam (-x) n) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (degenerateStirlingSecond lam n k * (-1 : ℝ) ^ k) * (Real.exp (-2 * x) * x ^ k) := by
    ext x
    rw [degenerateBellPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k from by rw [neg_eq_neg_one_mul, mul_pow]]
    ring
  rw [heq, integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
  have hterm : ∀ k : ℕ,
      ∫ x : ℝ in Ioi 0,
        (degenerateStirlingSecond lam n k * (-1 : ℝ) ^ k) * (Real.exp (-2 * x) * x ^ k) =
      (-1 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ) - 1) * (k.factorial : ℝ) *
        degenerateStirlingSecond lam n k := fun k ↦ by
    have hk_cast : (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hzpow : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
    rw [integral_const_mul,
      setIntegral_congr_fun (g := fun x : ℝ ↦ x ^ ((k + 1 : ℝ) - 1) * Real.exp (-(2 * x)))
        measurableSet_Ioi (fun x _ ↦ by
          dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]; ring_nf),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k + 1 : ℝ)) (r := 2) (by positivity)
        (by positivity),
      Real.Gamma_nat_eq_factorial, one_div, hk_cast, Real.rpow_natCast, inv_pow,
      ← zpow_natCast (2 : ℝ) (k + 1), ← zpow_neg, hzpow]
    ring
  simp_rw [hterm]
  exact sum_degenerateStirlingSecond_mul_inv_two_pow lam n

end IntegralsAndBernoulli

/-! ### 5. Theorem 14 (Eq. 51) and sharp `main.tex:502` repair (Eqs. 52–53) -/

section NegIntOrders

/-- Theorem 14 (part 1): polynomial evaluation at negative integer orders $s = -p$
($p \in \mathbb{N}$, in particular $p \ge 1$) for $\mathrm{Re}(\delta) > 0$ under the standard
Dobinski convergence/truncation domain. -/
theorem degPolyExp_neg_nat {lam x δ : ℂ} (hδ : 0 < δ.re) (p : ℕ)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) :
    degPolyExp lam x δ (-(p : ℂ)) = cDegExp lam 1 x *
      ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) * δ ^ (p - k) * newDegBellPoly lam x k := by
  have hx_slit := eq_or_slitPlane_of_dobinski_hyp hx
  have hcexp0 : cDegExp lam 1 x ≠ 0 := cDegExp_ne_zero (hx_slit.imp id Complex.slitPlane_ne_zero)
  have hs1 := hasSum_degPolyExp (forall_add_ne_zero_of_re_pos hδ) (hx.imp id (fun h ↦ h.2))
    (s := -(p : ℂ))
  have hs2 := hasSum_sum fun k (_ : k ∈ Finset.range (p + 1)) ↦
    (hasSum_newDegBellPoly_dobinski hx k).mul_left
      (cDegExp lam 1 x * (p.choose k : ℂ) * δ ^ (p - k))
  rw [show (∑ k ∈ Finset.range (p + 1), cDegExp lam 1 x * (p.choose k : ℂ) * δ ^ (p - k) *
      newDegBellPoly lam x k) = cDegExp lam 1 x * ∑ k ∈ Finset.range (p + 1),
      (p.choose k : ℂ) * δ ^ (p - k) * newDegBellPoly lam x k from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hs2
  have hcongr : (fun n : ℕ ↦ ∑ k ∈ Finset.range (p + 1),
      cDegExp lam 1 x * (p.choose k : ℂ) * δ ^ (p - k) * ((cDegExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 n * (n : ℂ) ^ k * x ^ n / (n.factorial : ℂ)))) =
      fun n : ℕ ↦ degenerateDescFactorial lam 1 n * x ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ (-(p : ℂ))) := by
    ext n
    have hbin : ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) * δ ^ (p - k) * (n : ℂ) ^ k =
        ((n : ℂ) + δ) ^ p := by
      rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc ∑ k ∈ Finset.range (p + 1), cDegExp lam 1 x * (p.choose k : ℂ) * δ ^ (p - k) *
          ((cDegExp lam 1 x)⁻¹ *
            (degenerateDescFactorial lam 1 n * (n : ℂ) ^ k * x ^ n / (n.factorial : ℂ)))
        = (cDegExp lam 1 x * (cDegExp lam 1 x)⁻¹) *
            (degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)) *
            ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) * δ ^ (p - k) * (n : ℂ) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [mul_inv_cancel₀ hcexp0, one_mul, hbin, Complex.cpow_neg, Complex.cpow_natCast,
            div_mul_eq_div_div, div_inv_eq_mul]
  rw [hcongr] at hs2
  exact hs1.unique hs2

/-- Cleared-denominator identity for Theorem 14 (part 2, Eq. 51), valid for all $x \in \mathbb{C}$
(including $x = 0$) and all $p \in \mathbb{N}$ in the Dobinski domain. -/
theorem mul_degPolyExp_one_neg_nat {lam x : ℂ} (p : ℕ)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) :
    x * degPolyExp lam x 1 (-(p : ℂ)) =
      cDegExp lam 1 x * newDegBellPoly lam x (p + 1) +
        lam * x * cDegExp lam 1 x *
          ∑ l ∈ Finset.range (p + 1), (p.choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
  have hx_slit := eq_or_slitPlane_of_dobinski_hyp hx
  rw [degPolyExp_neg_nat (δ := 1) (by simp) p hx]
  have h1 : x * ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℂ) * (1 : ℂ) ^ (p - k) * newDegBellPoly lam x k =
      newDegBellPoly lam x (p + 1) +
        lam * x * ∑ l ∈ Finset.range (p + 1),
          (p.choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
    rw [newDegBellPoly_succ hx_slit p, Finset.mul_sum, Finset.mul_sum]
    simp only [one_pow, mul_one, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [show ∑ l ∈ Finset.range (p + 1),
        lam * x * ((p.choose l : ℂ) * newDegBellPoly lam x (l + 1)) =
        ∑ l ∈ Finset.range (p + 1),
          x * ((p.choose l : ℂ) * (lam * newDegBellPoly lam x (l + 1))) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, sub_add_cancel]
  rw [mul_left_comm, h1]; ring

/-- Theorem 14 (part 2, Eq. 51): for $\delta = 1$, $p \in \mathbb{N}$ (in particular $p \ge 1$),
and $x \neq 0$, $e_\lambda(x, 1 \mid -p) = \frac{e_\lambda(x)}{x} \mathrm{Bel}_{p+1,\lambda}(x) +
\lambda e_\lambda(x) \sum_{l=0}^p \binom{p}{l} \mathrm{Bel}_{l+1,\lambda}(x)$. -/
theorem degPolyExp_one_neg_nat {lam x : ℂ} (p : ℕ) (hx0 : x ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) :
    degPolyExp lam x 1 (-(p : ℂ)) =
      cDegExp lam 1 x / x * newDegBellPoly lam x (p + 1) +
        lam * cDegExp lam 1 x *
          ∑ l ∈ Finset.range (p + 1), (p.choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
  refine mul_left_cancel₀ hx0 ?_
  rw [mul_degPolyExp_one_neg_nat p hx]
  field_simp [hx0]

/-- Sharp repair of `main.tex:502` (restoring the missing factor of $x$ in the second numerator):
for $p \ge 2$ and $x \neq 0$,
$\mathrm{Bel}_{p,\lambda}(x) =
\frac{x e_\lambda^{-1}(x)}{1 + \lambda x} e_\lambda(x, 1 \mid 1 - p) -
\frac{\lambda x}{1 + \lambda x} \sum_{l=0}^{p-2} \binom{p-1}{l}
\mathrm{Bel}_{l+1,\lambda}(x)$. -/
theorem newDegBellPoly_eq_sub_degPolyExp {lam x : ℂ} {p : ℕ} (hp : 2 ≤ p) (hx0 : x ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨
      (1 + lam * x ∈ Complex.slitPlane ∧ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)) :
    newDegBellPoly lam x p =
      (x * (cDegExp lam 1 x)⁻¹ / (1 + lam * x)) * degPolyExp lam x 1 (1 - (p : ℂ)) -
        (lam * x / (1 + lam * x)) *
          ∑ l ∈ Finset.range (p - 1), ((p - 1).choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
  have hx_slit := eq_or_slitPlane_of_dobinski_hyp hx
  have hne := one_add_mul_ne_zero_of_eq_or_slitPlane hx_slit
  have hcexp0 : cDegExp lam 1 x ≠ 0 := cDegExp_ne_zero (hx_slit.imp id Complex.slitPlane_ne_zero)
  have hp1 : 1 ≤ p := Nat.le_of_succ_le hp
  have hsucc : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
  have h51 := degPolyExp_one_neg_nat (p - 1) hx0 hx
  rw [show -((p - 1 : ℕ) : ℂ) = 1 - (p : ℂ) from by rw [Nat.cast_sub hp1, Nat.cast_one]; ring,
    hsucc] at h51
  have hsplit : ∑ l ∈ Finset.range p, ((p - 1).choose l : ℂ) * newDegBellPoly lam x (l + 1) =
      (∑ l ∈ Finset.range (p - 1), ((p - 1).choose l : ℂ) * newDegBellPoly lam x (l + 1)) +
        newDegBellPoly lam x p := by
    nth_rw 1 [← hsucc]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hsucc]
  rw [hsplit] at h51
  have h53 : x * (cDegExp lam 1 x)⁻¹ * degPolyExp lam x 1 (1 - (p : ℂ)) =
      (1 + lam * x) * newDegBellPoly lam x p +
        lam * x * ∑ l ∈ Finset.range (p - 1),
          ((p - 1).choose l : ℂ) * newDegBellPoly lam x (l + 1) := by
    rw [h51]; field_simp [hx0, hcexp0]; ring
  refine mul_left_cancel₀ hne ?_
  rw [eq_sub_of_add_eq h53.symm, mul_sub, ← mul_assoc _ _ (degPolyExp _ _ _ _),
    mul_div_cancel₀ _ hne, ← mul_assoc, mul_div_cancel₀ _ hne]

end NegIntOrders

end Papers.arxiv_2002_02665
