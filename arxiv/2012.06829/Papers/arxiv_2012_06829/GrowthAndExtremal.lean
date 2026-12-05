module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Bohr radius for certain close-to-convex harmonic mappings", arXiv:2012.06829
   (v1), https://arxiv.org/abs/2012.06829. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06829.ClassPH0
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

/-!
# Growth Estimates, Extremal Function, and Root Criteria for $\mathcal{P}_{\mathcal{H}}^0(\alpha)$

This module proves the growth estimates of Lemma 1.9 for the Li–Ponnusamy harmonic class
$\mathcal{P}_{\mathcal{H}}^0(\alpha)$, constructs the sharpness extremal mapping $f_\alpha$ and a
genuinely non-analytic harmonic witness, and provides reusable logarithmic power-series identities
and a unique-root criterion on $(0, 1)$.

## Main declarations

* `Papers.arxiv_2012_06829.hasSum_pow_div_add_one`, `hasSum_pow_div_add_two`,
  `hasSum_pow_div_add_three`, `hasSum_pow_div_add_N`, `hasSum_alternating_pow_div_add_two`:
  real logarithmic tail series identities.
* `Papers.arxiv_2012_06829.distLowerBound`, `distLowerBound_pos`,
  `existsUnique_root_Ioo_of_continuousOn_strictMono`, `le_zero_iff_le_of_strictMonoOn_root`,
  `pos_of_gt_root_of_strictMonoOn`: shared boundary-distance constant and root characterization.
* `Papers.arxiv_2012_06829.IsInClassPH0.norm_h_le`, `norm_harmonicMap_le`,
  `norm_harmonicMap_le_tsum`, `lower_bound_le_norm_harmonicMap`, `tsum_le_norm_harmonicMap`:
  growth bounds (Lemma 1.9).
* `Papers.arxiv_2012_06829.extremalAnalytic`, `isInClassPH0_extremalAnalytic`,
  `isInClassPH0_nonanalytic_witness`, `norm_taylorCoeffAtZero_extremalAnalytic_ge_two`,
  `lemma_1_8_sharp`, `norm_extremalAnalytic_ofReal`, `norm_extremalAnalytic_neg_ofReal`,
  `lemma_1_9_sharp`: sharpness extremal and non-analytic harmonic witnesses.

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`).

* Lemma 1.8 sharpness (`lem-1.8`): `norm_taylorCoeffAtZero_extremalAnalytic_ge_two`,
  `lemma_1_8_sharp`.
* Lemma 1.9 (`lem-1.9`, `e-1.10`): `IsInClassPH0.tsum_le_norm_harmonicMap`,
  `IsInClassPH0.norm_harmonicMap_le_tsum`, `norm_extremalAnalytic_ofReal`,
  `norm_extremalAnalytic_neg_ofReal`, `lemma_1_9_sharp`.
* Section 6 (`e-6.7`): `extremalAnalytic`, `isInClassPH0_extremalAnalytic`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_06829

/-! ### Logarithmic Power Series and Unique-Root Criterion -/

section SeriesAndRoots

/-- Real logarithmic power series $\sum_{n=0}^\infty \frac{r^{n+1}}{n+1} = -\ln(1 - r)$
for $|r| < 1$. -/
theorem hasSum_pow_div_add_one {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - r)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one hr

/-- Shifted logarithmic series $\sum_{n=0}^\infty \frac{r^{n+2}}{n+2} = -(r + \ln(1 - r))$
for $|r| < 1$. -/
theorem hasSum_pow_div_add_two {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 2) / (n + 2 : ℝ)) (-(r + Real.log (1 - r))) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_div_add_one hr)
  convert h using 1
  · ext n; push_cast; ring
  · simp only [Finset.sum_range_one]; ring

/-- Shifted logarithmic series
$\sum_{n=0}^\infty \frac{r^{n+3}}{n+3} = -(r + r^2 / 2 + \ln(1 - r))$ for $|r| < 1$. -/
theorem hasSum_pow_div_add_three {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 3) / (n + 3 : ℝ))
      (-(r + r ^ 2 / 2 + Real.log (1 - r))) := by
  have h := (hasSum_nat_add_iff' 2).mpr (hasSum_pow_div_add_one hr)
  convert h using 1
  · ext n; push_cast; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring

/-- Tail logarithmic series
$\sum_{n=0}^\infty \frac{r^{n+N}}{n+N} = -(\ln(1 - r) + \sum_{k=1}^{N-1} \frac{r^k}{k})$
for $|r| < 1$ and $N \ge 1$. -/
theorem hasSum_pow_div_add_N {r : ℝ} (hr : |r| < 1) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ ↦ r ^ (n + N) / (n + N : ℝ))
      (-(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  have h := (hasSum_nat_add_iff' M).mpr (hasSum_pow_div_add_one hr)
  have hsum_eq : ∑ i ∈ Finset.range M, r ^ (i + 1) / (i + 1 : ℝ) =
      ∑ k ∈ Finset.Ico 1 (M + 1), r ^ k / (k : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 i]; push_cast; rfl
  convert h using 1
  · ext n; push_cast; ring_nf
  · rw [hsum_eq]; ring

/-- Alternating logarithmic series
$\sum_{n=0}^\infty \frac{(-1)^{n+1} r^{n+2}}{n+2} = \ln(1 + r) - r$ for $|r| < 1$. -/
theorem hasSum_alternating_pow_div_add_two {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (n + 2 : ℝ))
      (Real.log (1 + r) - r) := by
  have h := (hasSum_pow_div_add_two (r := -r) (by rwa [abs_neg])).neg
  have hfun : (fun n : ℕ ↦ -((-r) ^ (n + 2) / (n + 2 : ℝ))) =
      fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (n + 2 : ℝ) := by
    ext n; rw [neg_pow, pow_succ]; ring
  rw [hfun] at h
  convert h using 1
  rw [sub_neg_eq_add]; ring

/-- Divergence $-\ln(1 - r) \to +\infty$ as $r \to 1^-$. -/
theorem tendsto_neg_log_one_sub_atTop :
    Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
      have h0 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun r (hr : r < 1) ↦ sub_pos.mpr hr
  exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp h1

/-- The boundary distance lower bound $d_0(\alpha) = 1 + 2(1 - \alpha)(\ln 2 - 1)$. -/
noncomputable def distLowerBound (α : ℝ) : ℝ :=
  1 + 2 * (1 - α) * (Real.log 2 - 1)

/-- Definitional expansion of `distLowerBound`. -/
theorem distLowerBound_def (α : ℝ) :
    distLowerBound α = 1 + 2 * (1 - α) * (Real.log 2 - 1) := by rfl

/-- Positivity of `distLowerBound α` for `0 ≤ α`. -/
theorem distLowerBound_pos {α : ℝ} (hα0 : 0 ≤ α) :
    0 < distLowerBound α := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [distLowerBound_def]
  nlinarith

/-- A continuous strictly increasing function $H$ on $[0, 1)$ with $H(0) < 0$ and
$\lim_{r \to 1^-} H(r) = +\infty$ has a unique root $r_0 \in (0, 1)$, characterized by
$H(r) \le 0 \iff r \le r_0$ on $[0, 1)$. -/
theorem existsUnique_root_Ioo_of_continuousOn_strictMono {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Ico 0 1)) (hmono : StrictMonoOn H (Ico 0 1))
    (h0 : H 0 < 0) (htop : Tendsto H (𝓝[<] 1) atTop) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, H r₀ = 0 := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < H r := htop.eventually (eventually_gt_atTop 0)
  obtain ⟨b, hb_mem, hb_pos⟩ :=
    (hev.and (eventually_nhdsWithin_of_forall (s := Iio (1 : ℝ)) fun r hr ↦ hr)).and
      (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)) |>.exists
  have hb0 : 0 < b := hb_pos
  have hb1 : b < 1 := hb_mem.2
  have hHb : 0 < H b := hb_mem.1
  have hcont_Icc : ContinuousOn H (Icc 0 b) := hcont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb1⟩)
  have hmem : (0 : ℝ) ∈ Icc (H 0) (H b) := ⟨h0.le, hHb.le⟩
  obtain ⟨r₀, hr₀_Icc, hr₀_eq⟩ := intermediate_value_Icc hb0.le hcont_Icc hmem
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_Icc.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr₀_lt : r₀ < 1 := hr₀_Icc.2.trans_lt hb1
  refine ⟨r₀, ⟨⟨hr₀_pos, hr₀_lt⟩, hr₀_eq⟩, fun r ⟨hr_Ioo, hr_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · exact absurd (hmono ⟨hr_Ioo.1.le, hr_Ioo.2⟩ ⟨hr₀_pos.le, hr₀_lt⟩ hlt)
      (by rw [hr_eq, hr₀_eq]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hmono ⟨hr₀_pos.le, hr₀_lt⟩ ⟨hr_Ioo.1.le, hr_Ioo.2⟩ hgt)
      (by rw [hr_eq, hr₀_eq]; exact lt_irrefl 0)

/-- Sign characterization for the root of a strictly increasing function on $[0, 1)$. -/
theorem le_zero_iff_le_of_strictMonoOn_root {H : ℝ → ℝ} {r₀ : ℝ}
    (hmono : StrictMonoOn H (Ico 0 1)) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hHr₀ : H r₀ = 0)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H r ≤ 0 ↔ r ≤ r₀ := by
  rw [← hHr₀]
  exact hmono.le_iff_le hr ⟨hr₀.1.le, hr₀.2⟩

/-- Strict positivity to the right of the root of a strictly increasing function on $[0, 1)$. -/
theorem pos_of_gt_root_of_strictMonoOn {H : ℝ → ℝ} {r₀ : ℝ}
    (hmono : StrictMonoOn H (Ico 0 1)) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hHr₀ : H r₀ = 0)
    {r : ℝ} (hr_gt : r₀ < r) (hr_lt : r < 1) :
    0 < H r := by
  rw [← hHr₀]
  exact hmono ⟨hr₀.1.le, hr₀.2⟩ ⟨(hr₀.1.trans hr_gt).le, hr_lt⟩ hr_gt

end SeriesAndRoots

/-! ### Growth Estimates (Lemma 1.9) -/

section GrowthEstimates

variable {α : ℝ} {h g : ℂ → ℂ}

/-- Analytic-part growth upper bound
$|h(z)| \le |z| - 2(1-\alpha)(|z| + \ln(1 - |z|))$ for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$. -/
theorem IsInClassPH0.norm_h_le (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖h z‖ ≤ ‖z‖ - 2 * (1 - α) * (‖z‖ + Real.log (1 - ‖z‖)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr : |‖z‖| < 1 := by rwa [abs_norm]
  have hh := (hasSum_nat_add_iff' 2).mpr
    (Complex.hasSum_taylorCoeffAtZero_mul_pow hf.differentiableOn_h hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hf.taylorCoeffAtZero_h_zero, hf.taylorCoeffAtZero_h_one,
    zero_mul, one_mul, pow_one] at hh
  have hs_dom : HasSum (fun n : ℕ ↦ 2 * (1 - α) * (‖z‖ ^ (n + 2) / (n + 2 : ℝ)))
      (2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖)))) :=
    (hasSum_pow_div_add_two hzr).mul_left (2 * (1 - α))
  have hs_norm : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_dom.summable
    rw [norm_mul, norm_pow]
    have hc := hf.norm_taylorCoeff_h_le (n := n + 2) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) (n + 2))
    convert hmul using 1
    push_cast; ring
  have hsub_le : ‖h z - z‖ ≤ 2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖))) := by
    rw [← hh.tsum_eq]
    calc ‖∑' n : ℕ, Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n : ℕ, 2 * (1 - α) * (‖z‖ ^ (n + 2) / (n + 2 : ℝ)) := by
          refine hs_norm.tsum_le_tsum (fun n ↦ ?_) hs_dom.summable
          rw [norm_mul, norm_pow]
          have hc := hf.norm_taylorCoeff_h_le (n := n + 2) (by omega)
          have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) (n + 2))
          convert hmul using 1; push_cast; ring
      _ = 2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖))) := hs_dom.tsum_eq
  have htri : ‖h z‖ ≤ ‖z‖ + ‖h z - z‖ := by
    simpa [add_comm] using norm_add_le (h z - z) z
  linarith

/-- Closed-form upper growth estimate for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$:
$|f(z)| \le |z| - 2(1-\alpha)(|z| + \ln(1 - |z|))$. -/
theorem IsInClassPH0.norm_harmonicMap_le (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicMap h g z‖ ≤ ‖z‖ - 2 * (1 - α) * (‖z‖ + Real.log (1 - ‖z‖)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr : |‖z‖| < 1 := by rwa [abs_norm]
  have hsum := hf.hasSum_harmonicMap hz
  have hs_dom : HasSum (fun n : ℕ ↦ 2 * (1 - α) * (‖z‖ ^ (n + 2) / (n + 2 : ℝ)))
      (2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖)))) :=
    (hasSum_pow_div_add_two hzr).mul_left (2 * (1 - α))
  have hterm : ∀ n : ℕ,
      ‖Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2) +
          starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2))‖ ≤
        2 * (1 - α) * (‖z‖ ^ (n + 2) / (n + 2 : ℝ)) := by
    intro n
    have h1 := norm_add_le (Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2))
      (starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2)))
    rw [Complex.norm_conj, norm_mul, norm_mul, norm_pow, ← add_mul] at h1
    have hc := hf.norm_taylorCoeff_add_le (n := n + 2) (by omega)
    have h2 := mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) (n + 2))
    refine h1.trans (h2.trans_eq ?_)
    push_cast; ring
  have hs_norm : Summable (fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2) +
        starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_dom.summable
  have hsub_le : ‖harmonicMap h g z - z‖ ≤ 2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖))) := by
    rw [← hsum.tsum_eq]
    calc ‖∑' n : ℕ, (Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2) +
              starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2)))‖
        ≤ ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 2) * z ^ (n + 2) +
              starRingEnd ℂ (Complex.taylorCoeffAtZero g (n + 2) * z ^ (n + 2))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n : ℕ, 2 * (1 - α) * (‖z‖ ^ (n + 2) / (n + 2 : ℝ)) :=
          hs_norm.tsum_le_tsum hterm hs_dom.summable
      _ = 2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖))) := hs_dom.tsum_eq
  have htri : ‖harmonicMap h g z‖ ≤ ‖z‖ + ‖harmonicMap h g z - z‖ := by
    simpa [add_comm] using norm_add_le (harmonicMap h g z - z) z
  linarith

/-- **Upper growth estimate (series form, Lemma 1.9)**: for
$f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$,
$|f(z)| \le |z| + \sum_{n=2}^\infty \frac{2(1-\alpha)}{n}|z|^n$. -/
theorem IsInClassPH0.norm_harmonicMap_le_tsum (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicMap h g z‖ ≤
      ‖z‖ + ∑' n : ℕ, (2 * (1 - α) / (n + 2 : ℝ)) * ‖z‖ ^ (n + 2) := by
  have hzr : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hs : HasSum (fun n : ℕ ↦ (2 * (1 - α) / (n + 2 : ℝ)) * ‖z‖ ^ (n + 2))
      (2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖)))) :=
    ((hasSum_pow_div_add_two hzr).mul_left (2 * (1 - α))).congr_fun fun n ↦ by ring
  rw [hs.tsum_eq]
  linarith [hf.norm_harmonicMap_le hz]

/-- **Lower growth estimate (closed form, Lemma 1.9)**: for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$,
$|z| + 2(1-\alpha)(\ln(1 + |z|) - |z|) \le |f(z)|$. -/
theorem IsInClassPH0.lower_bound_le_norm_harmonicMap (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * (1 - α) * (Real.log (1 + ‖z‖) - ‖z‖) ≤ ‖harmonicMap h g z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := starRingEnd ℂ z / z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self hr_pos.ne']
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hint := hf.harmonicMap_sub_eq_segment_integral h0mem hz
  rw [hf.harmonicMap_zero, sub_zero] at hint
  simp only [zero_add, sub_zero] at hint
  have hdiv : harmonicMap h g z / z =
      ∫ t in (0 : ℝ)..1,
        (deriv h ((t : ℂ) * z) + u * starRingEnd ℂ (deriv g ((t : ℂ) * z))) := by
    rw [hint, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [map_mul, u]
    field_simp [hz0]
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, hr_pos, hr_lt]
  have hcont_c : ContinuousOn (fun t : ℝ ↦
      deriv h ((t : ℂ) * z) + u * starRingEnd ℂ (deriv g ((t : ℂ) * z))) (uIcc 0 1) := by
    have hγ : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (uIcc 0 1) := by fun_prop
    exact (hf.analyticOnNhd_h.deriv.continuousOn.comp hγ hseg).add
      (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn
        (hf.analyticOnNhd_g.deriv.continuousOn.comp hγ hseg)))
  have hre : (harmonicMap h g z / z).re =
      ∫ t in (0 : ℝ)..1,
        (deriv h ((t : ℂ) * z) + u * starRingEnd ℂ (deriv g ((t : ℂ) * z))).re := by
    rw [hdiv]
    exact (Complex.reCLM.intervalIntegral_comp_comm hcont_c.intervalIntegrable).symm
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖)) ≤
        (deriv h ((t : ℂ) * z) + u * starRingEnd ℂ (deriv g ((t : ℂ) * z))).re := by
    intro t ht
    have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := hseg t (by rwa [uIcc_of_le zero_le_one])
    have hp := hf.isNormalizedCaratheodory_caratheodoryAux (lam := starRingEnd ℂ u)
      (by rw [Complex.norm_conj, hu_norm])
    obtain ⟨hp_car, hp_zero⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
    have hlow := hp_car.re_zero_mul_one_sub_div_one_add_le_re htz
    rw [hp_zero, Complex.one_re, one_mul, norm_mul, Complex.norm_of_nonneg ht.1] at hlow
    have h1a : 0 < 1 - α := hf.one_sub_alpha_pos
    rw [caratheodoryAux_apply, Complex.div_ofReal_re, le_div_iff₀ h1a] at hlow
    have hre_conj : (u * starRingEnd ℂ (deriv g ((t : ℂ) * z))).re =
        (starRingEnd ℂ u * deriv g ((t : ℂ) * z)).re := by
      have := Complex.conj_re (u * starRingEnd ℂ (deriv g ((t : ℂ) * z)))
      simpa only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] using this.symm
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hlow
    rw [Complex.add_re, hre_conj]
    linarith
  have hcont_low : ContinuousOn (fun t : ℝ ↦
      α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun t ht ↦ ?_
    linarith [mul_nonneg ht.1 hr_pos.le]
  have hint_le : ∫ t in (0 : ℝ)..1, (α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖))) ≤
      (harmonicMap h g z / z).re := by
    rw [hre]
    exact intervalIntegral.integral_mono_on zero_le_one hcont_low.intervalIntegrable
      (Complex.continuous_re.comp_continuousOn hcont_c).intervalIntegrable hpoint
  have hcalc : ‖z‖ * ∫ t in (0 : ℝ)..1, (α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖))) =
      ‖z‖ + 2 * (1 - α) * (Real.log (1 + ‖z‖) - ‖z‖) := by
    let Φ : ℝ → ℝ := fun t ↦
      (2 * α - 1) * t * ‖z‖ + 2 * (1 - α) * Real.log (1 + t * ‖z‖)
    have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt Φ (‖z‖ * (α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖)))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + t * ‖z‖ := by linarith [mul_nonneg ht.1 hr_pos.le]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * α - 1) * s * ‖z‖) ((2 * α - 1) * ‖z‖) t := by
        simpa [mul_assoc, mul_comm] using
          ((hasDerivAt_id t).const_mul (2 * α - 1)).mul_const ‖z‖
      have hd_inner : HasDerivAt (fun s : ℝ ↦ 1 + s * ‖z‖) ‖z‖ t := by
        simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_add 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - α) * Real.log (1 + s * ‖z‖))
          (2 * (1 - α) * (‖z‖ / (1 + t * ‖z‖))) t :=
        (hd_inner.log hpos.ne').const_mul (2 * (1 - α))
      refine (hd1.add hd2).congr_deriv ?_
      have h1 : (2 * α - 1) + 2 * (1 - α) / (1 + t * ‖z‖) =
          α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖)) := by
        apply mul_right_cancel₀ hpos.ne'
        rw [add_mul, div_mul_cancel₀ _ hpos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
        ring
      calc (2 * α - 1) * ‖z‖ + 2 * (1 - α) * (‖z‖ / (1 + t * ‖z‖))
          = ‖z‖ * ((2 * α - 1) + 2 * (1 - α) / (1 + t * ‖z‖)) := by ring
        _ = ‖z‖ * (α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖))) := by rw [h1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      ((continuousOn_const.mul hcont_low).intervalIntegrable)
    rw [← intervalIntegral.integral_const_mul, hftc]
    simp only [Φ, one_mul, zero_mul, add_zero, Real.log_one, mul_zero]; ring
  have hnorm_ge : ‖z‖ * (harmonicMap h g z / z).re ≤ ‖harmonicMap h g z‖ := by
    have h1 := Complex.re_le_norm (harmonicMap h g z / z)
    rw [norm_div] at h1
    exact (le_div_iff₀ hr_pos).mp h1 |> fun h ↦ by linarith
  calc ‖z‖ + 2 * (1 - α) * (Real.log (1 + ‖z‖) - ‖z‖)
      = ‖z‖ * ∫ t in (0 : ℝ)..1, (α + (1 - α) * ((1 - t * ‖z‖) / (1 + t * ‖z‖))) := hcalc.symm
    _ ≤ ‖z‖ * (harmonicMap h g z / z).re :=
        mul_le_mul_of_nonneg_left hint_le hr_pos.le
    _ ≤ ‖harmonicMap h g z‖ := hnorm_ge

/-- **Lower growth estimate (series form, Lemma 1.9)**: for
$f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and $z \in \mathbb{D}$,
$|z| + \sum_{n=2}^\infty \frac{2(1-\alpha)(-1)^{n-1}}{n}|z|^n \le |f(z)|$. -/
theorem IsInClassPH0.tsum_le_norm_harmonicMap (hf : IsInClassPH0 α h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + ∑' n : ℕ, (2 * (1 - α) * (-1 : ℝ) ^ (n + 1) / (n + 2 : ℝ)) * ‖z‖ ^ (n + 2) ≤
      ‖harmonicMap h g z‖ := by
  have hzr : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hs : HasSum (fun n : ℕ ↦ (2 * (1 - α) * (-1 : ℝ) ^ (n + 1) / (n + 2 : ℝ)) *
        ‖z‖ ^ (n + 2)) (2 * (1 - α) * (Real.log (1 + ‖z‖) - ‖z‖)) :=
    ((hasSum_alternating_pow_div_add_two hzr).mul_left (2 * (1 - α))).congr_fun fun n ↦ by ring
  rw [hs.tsum_eq]
  exact hf.lower_bound_le_norm_harmonicMap hz

end GrowthEstimates

/-! ### Extremal Function $f_\alpha$ and Non-Analytic Witness -/

section ExtremalAndWitnesses

/-- The analytic extremal function
$f_\alpha(z) = (1 - \alpha)(-z - 2\log(1 - z)) + \alpha z$ for
$\mathcal{P}_{\mathcal{H}}^0(\alpha)$. -/
noncomputable def extremalAnalytic (α : ℝ) (z : ℂ) : ℂ :=
  ((1 - α : ℝ) : ℂ) * (-z - 2 * Complex.log (1 - z)) + (α : ℂ) * z

/-- Definitional expansion of `extremalAnalytic`. -/
theorem extremalAnalytic_def (α : ℝ) :
    extremalAnalytic α =
      fun z ↦ ((1 - α : ℝ) : ℂ) * (-z - 2 * Complex.log (1 - z)) + (α : ℂ) * z := by rfl

/-- Evaluation formula for `extremalAnalytic`. -/
@[simp]
theorem extremalAnalytic_apply (α : ℝ) (z : ℂ) :
    extremalAnalytic α z =
      ((1 - α : ℝ) : ℂ) * (-z - 2 * Complex.log (1 - z)) + (α : ℂ) * z := by rfl

/-- Value at the origin: `extremalAnalytic α 0 = 0`. -/
theorem extremalAnalytic_zero (α : ℝ) : extremalAnalytic α 0 = 0 := by
  simp [extremalAnalytic_apply]

/-- For every $z \in \mathbb{D}$, `1 - z` lies in the slit plane. -/
private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hz]

/-- Derivative of `extremalAnalytic α` on `Metric.ball 0 1`:
$f_\alpha'(z) = \alpha + (1 - \alpha)\frac{1 + z}{1 - z}$. -/
theorem hasDerivAt_extremalAnalytic (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremalAnalytic α)
      ((α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z) / (1 - z))) z := by
  have hslit := one_sub_mem_slitPlane hz
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-1 / (1 - z)) z := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z :=
      (hasDerivAt_id z).const_sub (1 : ℂ)
    exact hd1.clog hslit
  have hd_body : HasDerivAt (fun w : ℂ ↦ -w - 2 * Complex.log (1 - w))
      (-1 - 2 * (-1 / (1 - z))) z :=
    (hasDerivAt_id z).neg.sub (hd_log.const_mul 2)
  have hd_full : HasDerivAt (extremalAnalytic α)
      (((1 - α : ℝ) : ℂ) * (-1 - 2 * (-1 / (1 - z))) + (α : ℂ) * 1) z :=
    (hd_body.const_mul ((1 - α : ℝ) : ℂ)).add ((hasDerivAt_id z).const_mul (α : ℂ))
  refine hd_full.congr_deriv ?_
  field_simp [h1z]; ring

/-- Closed form of `deriv (extremalAnalytic α) z` for `z ∈ Metric.ball 0 1`. -/
theorem deriv_extremalAnalytic (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalAnalytic α) z = (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + z) / (1 - z)) :=
  (hasDerivAt_extremalAnalytic α hz).deriv

/-- The extremal function $(f_\alpha, 0)$ belongs to $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ for
every `0 ≤ α < 1`. -/
theorem isInClassPH0_extremalAnalytic {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsInClassPH0 α (extremalAnalytic α) 0 := by
  refine isInClassPH0_iff.mpr ⟨hα0, hα1,
    fun z hz ↦ (hasDerivAt_extremalAnalytic α hz).differentiableAt.differentiableWithinAt,
    differentiableOn_const 0, extremalAnalytic_zero α, ?_, rfl, deriv_const 0 0, fun z hz ↦ ?_⟩
  · rw [deriv_extremalAnalytic α (mem_ball_self zero_lt_one)]
    push_cast; ring
  · rw [show deriv (0 : ℂ → ℂ) z = 0 from deriv_const z 0, norm_zero,
      deriv_extremalAnalytic α hz, add_sub_cancel_left]
    rw [show (((1 - α : ℝ) : ℂ) * ((1 + z) / (1 - z))).re =
        (1 - α) * ((1 + z) / (1 - z)).re by simp]
    have hre_pos : 0 < ((1 + z) / (1 - z)).re := by
      have hc := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
      simpa [Complex.cayleyCaratheodoryKernel_apply] using hc
    exact mul_pos (sub_pos.mpr hα1) hre_pos

/-- Concrete genuinely non-analytic harmonic witness $f(z) = z + \overline{\frac{1-\alpha}{4} z^2}$
belonging to $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ for every `0 ≤ α < 1`. -/
theorem isInClassPH0_nonanalytic_witness {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsInClassPH0 α id (fun z : ℂ ↦ (((1 - α) / 4 : ℝ) : ℂ) * z ^ 2) := by
  have hd_g : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ (((1 - α) / 4 : ℝ) : ℂ) * w ^ 2)
      ((((1 - α) / 4 : ℝ) : ℂ) * (2 * z)) z := fun z ↦ by
    simpa [pow_one] using ((hasDerivAt_pow 2 z).const_mul (((1 - α) / 4 : ℝ) : ℂ))
  refine isInClassPH0_iff.mpr ⟨hα0, hα1, differentiableOn_id,
    fun z _ ↦ (hd_g z).differentiableAt.differentiableWithinAt, rfl, by simp [deriv_id'],
    by simp, by rw [(hd_g 0).deriv]; simp, fun z hz ↦ ?_⟩
  rw [(hd_g z).deriv, congr_fun (deriv_id' (𝕜 := ℂ)) z, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re]
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ (1 - α) / 4),
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- Power-series expansion of `extremalAnalytic α` on `Metric.ball 0 1`. -/
theorem hasSum_extremalAnalytic (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ) else if n = 1 then 1 else ((2 * (1 - α) / (n : ℝ) : ℝ) : ℂ)) *
          z ^ n)
      (extremalAnalytic α z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog := TauCeti.Polylog.hasSum_polylog_one hz1
  rw [TauCeti.Polylog.polylog_one] at hlog
  have hshift := (hasSum_nat_add_iff' 1).mpr hlog
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hshift
  have hscaled := hshift.mul_left ((2 * (1 - α) : ℝ) : ℂ)
  have hterm_eq : (fun n : ℕ ↦ ((2 * (1 - α) : ℝ) : ℂ) * (z ^ (n + 1 + 1) / (↑(n + 1) + 1))) =
      fun n : ℕ ↦ ((2 * (1 - α) / (n + 2 : ℝ) : ℝ) : ℂ) * z ^ (n + 2) := by
    ext n; push_cast; ring
  rw [hterm_eq] at hscaled
  have hval : ((2 * (1 - α) : ℝ) : ℂ) * (-Complex.log (1 - z) - z) =
      extremalAnalytic α z - z := by
    rw [extremalAnalytic_apply]; push_cast; ring
  rw [hval] at hscaled
  refine (hasSum_nat_add_iff' 2 (g := extremalAnalytic α z)).mp ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
    zero_mul, one_mul, pow_one, Nat.reduceEqDiff]
  exact hscaled.congr_fun fun n ↦ by simp

/-- Exact Maclaurin coefficients of `extremalAnalytic α` for `n ≥ 2`:
$a_n(f_\alpha) = \frac{2(1-\alpha)}{n}$. -/
theorem taylorCoeffAtZero_extremalAnalytic_ge_two (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Complex.taylorCoeffAtZero (extremalAnalytic α) n =
      ((2 * (1 - α) / (n : ℝ) : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else if m = 1 then 1 else ((2 * (1 - α) / (m : ℝ) : ℝ) : ℂ)
  have hp : HasFPowerSeriesAt (extremalAnalytic α) (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    hasFPowerSeriesAt_iff.mpr <| eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun z hz ↦ by
      rw [zero_add]
      exact (hasSum_extremalAnalytic α hz).congr_fun fun m ↦ by simp [c, mul_comm]
  have hc_eq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff n)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
  have htc : Complex.taylorCoeffAtZero (extremalAnalytic α) n = c n := by
    simpa [Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using hc_eq
  rw [htc]
  simp [c, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Sharpness of Lemma 1.8: for `α < 1` and `n ≥ 2`,
$|a_n(f_\alpha)| = \frac{2(1-\alpha)}{n}$. -/
theorem norm_taylorCoeffAtZero_extremalAnalytic_ge_two {α : ℝ} (hα1 : α < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffAtZero (extremalAnalytic α) n‖ = 2 * (1 - α) / (n : ℝ) := by
  rw [taylorCoeffAtZero_extremalAnalytic_ge_two α hn,
    Complex.norm_of_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg n))]

/-- Real evaluation of `extremalAnalytic α` on $(-1, 1)$:
$f_\alpha(x) = x - 2(1 - \alpha)(x + \ln(1 - x))$. -/
theorem extremalAnalytic_ofReal (α : ℝ) {x : ℝ} (hx : x < 1) :
    extremalAnalytic α (x : ℂ) =
      ((x - 2 * (1 - α) * (x + Real.log (1 - x)) : ℝ) : ℂ) := by
  rw [extremalAnalytic_apply, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (sub_pos.mpr hx).le]
  push_cast; ring

/-- Sharpness of the upper bound in Lemma 1.9: for `α < 1` and `0 ≤ r < 1`,
$|f_\alpha(r)| = r - 2(1 - \alpha)(r + \ln(1 - r))$. -/
theorem norm_extremalAnalytic_ofReal {α : ℝ} (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖extremalAnalytic α (r : ℂ)‖ = r - 2 * (1 - α) * (r + Real.log (1 - r)) := by
  rw [extremalAnalytic_ofReal α hr1]
  have hnonneg : 0 ≤ r - 2 * (1 - α) * (r + Real.log (1 - r)) := by
    have hlog_le : Real.log (1 - r) ≤ -r := by
      have := Real.log_le_sub_one_of_pos (sub_pos.mpr hr1)
      linarith
    nlinarith
  exact Complex.norm_of_nonneg hnonneg

/-- Sharpness of the lower bound in Lemma 1.9: for `0 ≤ α < 1` and `0 ≤ r < 1`,
$|f_\alpha(-r)| = r + 2(1 - \alpha)(\ln(1 + r) - r)$. -/
theorem norm_extremalAnalytic_neg_ofReal {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖extremalAnalytic α (-(r : ℂ))‖ = r + 2 * (1 - α) * (Real.log (1 + r) - r) := by
  have hx : -r < 1 := by linarith
  have heq : extremalAnalytic α (-(r : ℂ)) =
      -((r + 2 * (1 - α) * (Real.log (1 + r) - r) : ℝ) : ℂ) := by
    rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl, extremalAnalytic_ofReal α hx,
      sub_neg_eq_add]
    push_cast; ring
  rw [heq, norm_neg]
  have hnonneg : 0 ≤ r + 2 * (1 - α) * (Real.log (1 + r) - r) := by
    have hlog : Real.log (1 + r) ≥ r - r ^ 2 / 2 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2 / 2))
            (t ^ 2 / (1 + t)) t := by
        intro t ht
        rw [uIcc_of_le hr0] at ht
        have hpos : 0 < 1 + t := by linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
          ((hasDerivAt_id t).const_add 1).log hpos.ne'
        have hd2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (hasDerivAt_id t).sub hp
        refine (hd1.sub hd2).congr_deriv ?_
        field_simp [hpos.ne']; ring
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + t)) (uIcc 0 r) := by
        rw [uIcc_of_le hr0]
        exact (continuousOn_id.pow 2).div (continuousOn_const.add continuousOn_id)
          fun t ht ↦ by linarith [ht.1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..r, t ^ 2 / (1 + t) :=
        intervalIntegral.integral_nonneg hr0 fun t ht ↦
          div_nonneg (sq_nonneg t) (by linarith [ht.1])
      rw [hftc] at hnn
      simp only [add_zero, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero] at hnn
      linarith
    nlinarith
  exact Complex.norm_of_nonneg hnonneg

/-- Sharpness of Lemma 1.8: for `α < 1` and `n ≥ 2`, the extremal pair
`(extremalAnalytic α, 0)` attains equality in all three coefficient bounds (i)–(iii). -/
theorem lemma_1_8_sharp {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) :
    (‖Complex.taylorCoeffAtZero (extremalAnalytic α) n‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) n‖ = 2 * (1 - α) / (n : ℝ)) ∧
      (|‖Complex.taylorCoeffAtZero (extremalAnalytic α) n‖ -
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) n‖| = 2 * (1 - α) / (n : ℝ)) ∧
      (‖Complex.taylorCoeffAtZero (extremalAnalytic α) n‖ = 2 * (1 - α) / (n : ℝ)) := by
  have ha := norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 hn
  have hb : ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) n‖ = 0 := by
    change ‖Complex.taylorCoeffAtZero (fun _ : ℂ ↦ (0 : ℂ)) n‖ = 0
    simp [Complex.taylorCoeffAtZero_const]
  refine ⟨?_, ?_, ha⟩
  · rw [ha, hb, add_zero]
  · rw [ha, hb, sub_zero, abs_of_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg n))]

/-- Sharpness of Lemma 1.9: for `0 ≤ α < 1` and `0 ≤ r < 1`, the extremal mapping
`(extremalAnalytic α, 0)` attains equality in both the lower and upper growth estimates of
Eq. `(1.10)` at `z = -r` and `z = r`, respectively. -/
theorem lemma_1_9_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (‖-(r : ℂ)‖ + ∑' n : ℕ,
        (2 * (1 - α) * (-1 : ℝ) ^ (n + 1) / (n + 2 : ℝ)) * ‖-(r : ℂ)‖ ^ (n + 2) =
      ‖harmonicMap (extremalAnalytic α) 0 (-(r : ℂ))‖) ∧
    (‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ =
      ‖(r : ℂ)‖ + ∑' n : ℕ, (2 * (1 - α) / (n + 2 : ℝ)) * ‖(r : ℂ)‖ ^ (n + 2)) := by
  have hzr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hs_neg : HasSum
      (fun n : ℕ ↦ (2 * (1 - α) * (-1 : ℝ) ^ (n + 1) / (n + 2 : ℝ)) * r ^ (n + 2))
      (2 * (1 - α) * (Real.log (1 + r) - r)) :=
    ((hasSum_alternating_pow_div_add_two hzr).mul_left (2 * (1 - α))).congr_fun fun n ↦ by ring
  have hs_pos : HasSum
      (fun n : ℕ ↦ (2 * (1 - α) / (n + 2 : ℝ)) * r ^ (n + 2))
      (2 * (1 - α) * (-(r + Real.log (1 - r)))) :=
    ((hasSum_pow_div_add_two hzr).mul_left (2 * (1 - α))).congr_fun fun n ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [harmonicMap_zero_right, norm_neg, Complex.norm_of_nonneg hr0,
      norm_extremalAnalytic_neg_ofReal hα0 hα1 hr0 hr1, hs_neg.tsum_eq]
  · rw [harmonicMap_zero_right, Complex.norm_of_nonneg hr0,
      norm_extremalAnalytic_ofReal hα1 hr0 hr1, hs_pos.tsum_eq]
    ring

end ExtremalAndWitnesses

end Papers.arxiv_2012_06829
