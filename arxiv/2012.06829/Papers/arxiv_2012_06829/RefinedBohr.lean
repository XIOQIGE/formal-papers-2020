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

public import Papers.arxiv_2012_06829.Geometry
public import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Refined Bohr Inequalities for $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ and Cited Analytic Theorems

Formalization of Section 4 of Ahamed–Allu–Halder (Theorems 2.19, 2.22, and 2.25, plus the errata
counterexample for printed `(2.27)`) and the two cited analytic theorems (`him-thm-1.5` of
Kayumov–Ponnusamy and `him-thm-4.1` of Ponnusamy–Vijayakumar–Wirths).

## Main declarations

* `refinedBohrEq7`, `existsUnique_root_refinedBohrEq7`, `theorem_2_19`, `theorem_2_19_sharp`:
  Theorem 2.19 (`th-2.19`, `e-2.20`, `e-2.21`).
* `refinedBohrQ`, `refinedBohrEq8`, `existsUnique_root_refinedBohrEq8`, `theorem_2_22`,
  `theorem_2_22_sharp`: Theorem 2.22 (`th-2.22`, `e-2.23`, `e-2.24`).
* `refinedBohrR`, `refinedBohrEq9`, `existsUnique_root_refinedBohrEq9`, `theorem_2_25`,
  `theorem_2_25_sharp`, `refinedBohrEq9Printed`, `theorem_2_25_printed_no_root`: repaired
  Theorem 2.25 (`th-2.25`, `e-2.26`, `e-6.31`) and no-root counterexample for printed `(2.27)`.
* `existsUnique_root_bohrRogosinski_one`, `cited_bohr_rogosinski_one`,
  `cited_bohr_rogosinski_one_sharp`, `existsUnique_root_bohrRogosinski_two`,
  `cited_bohr_rogosinski_two`, `cited_bohr_rogosinski_two_sharp`: cited Theorem 1.5 (`him-thm-1.5`).
* `cited_refined_bohr_one`, `cited_refined_bohr_one_sharp`, `cited_refined_bohr_two`,
  `cited_refined_bohr_two_sharp`: cited Theorem 4.1 (`him-thm-4.1`).

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`): Section 1 (`him-thm-1.5`, `him-e-1.6`, `him-e-1.7`), Section 4
(`him-thm-4.1`, `th-2.19`, `th-2.22`, `th-2.25`), and Section 6 (`e-6.23`–`e-6.31`).

## Formalization Notes

* **Theorem 2.25 (`e-2.27`, L733)**: printed `(2.27)` omits `- 1` and replaces `R(r)` by
  `-(1 - c^2) r / (1 - c r)` vs. the proof's $H_9(r) = 0$ (L1042); for $\alpha = 0$ and $f = f_0$
  ($c = 1$), `refinedBohrEq9Printed 0 1 r > 0` on $(0, 1)$ (`theorem_2_25_printed_no_root`).
* **Cited Theorem 1.5 (`him-e-1.7`, L304)**: stray `+|b_n|` typo removed in
  `cited_bohr_rogosinski_two`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2012_06829

section Helpers

private lemma log_two_sub_two_mul {r : ℝ} (hr : r < 1) :
    Real.log (2 - 2 * r) = Real.log 2 + Real.log (1 - r) := by
  rw [show 2 - 2 * r = 2 * (1 - r) by ring, Real.log_mul two_ne_zero (sub_pos.mpr hr).ne']

private lemma continuousOn_log_two_sub_two_mul :
    ContinuousOn (fun r : ℝ ↦ Real.log (2 - 2 * r)) (Ico 0 1) :=
  (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
    fun r hr ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [hr.2]

private lemma neg_add_log_one_sub_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ -(x + Real.log (1 - x)) := by
  rw [← (hasSum_pow_div_add_two (by rw [abs_of_nonneg hx.1]; exact hx.2)).tsum_eq]
  exact tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hx.1 _) (by positivity)

private lemma monotoneOn_neg_add_log_one_sub :
    MonotoneOn (fun x : ℝ ↦ -(x + Real.log (1 - x))) (Ico 0 1) := by
  intro x hx y hy hxy; dsimp only
  have hx1 : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy1 : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  rw [← (hasSum_pow_div_add_two hx1).tsum_eq, ← (hasSum_pow_div_add_two hy1).tsum_eq]
  exact (hasSum_pow_div_add_two hx1).summable.tsum_le_tsum
    (fun _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy _) (by positivity))
    (hasSum_pow_div_add_two hy1).summable

private lemma neg_add_sq_div_two_add_log_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ -(x + x ^ 2 / 2 + Real.log (1 - x)) := by
  rw [← (hasSum_pow_div_add_three (by rw [abs_of_nonneg hx.1]; exact hx.2)).tsum_eq]
  exact tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hx.1 _) (by positivity)

private lemma monotoneOn_neg_add_sq_div_two_add_log :
    MonotoneOn (fun x : ℝ ↦ -(x + x ^ 2 / 2 + Real.log (1 - x))) (Ico 0 1) := by
  intro x hx y hy hxy; dsimp only
  have hx1 : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy1 : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  rw [← (hasSum_pow_div_add_three hx1).tsum_eq, ← (hasSum_pow_div_add_three hy1).tsum_eq]
  exact (hasSum_pow_div_add_three hx1).summable.tsum_le_tsum
    (fun _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy _) (by positivity))
    (hasSum_pow_div_add_three hy1).summable

private lemma tendsto_linear_sub_two_mul_log {α : ℝ} (hα1 : α < 1) :
    Tendsto (fun r : ℝ ↦ r - distLowerBound α + 2 * (1 - α) * (-(r + Real.log (1 - r))))
      (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun r : ℝ ↦ r - distLowerBound α - 2 * (1 - α) * r)
      (𝓝[<] 1) (𝓝 (1 - distLowerBound α - 2 * (1 - α) * 1)) :=
    ((by fun_prop : Continuous fun r : ℝ ↦
      r - distLowerBound α - 2 * (1 - α) * r).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact (h1.add_atTop (tendsto_neg_log_one_sub_atTop.const_mul_atTop
    (show 0 < 2 * (1 - α) by linarith))).congr fun r ↦ by ring

private lemma coeff_add_extremal {α : ℝ} (hα1 : α < 1) {k : ℕ} (hk : 2 ≤ k) :
    ‖Complex.taylorCoeffAtZero (extremalAnalytic α) k‖ +
      ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) k‖ = 2 * (1 - α) / (k : ℝ) := by
  rw [norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 hk,
    show Complex.taylorCoeffAtZero (0 : ℂ → ℂ) k = 0 by simp [Complex.taylorCoeffAtZero_def],
    norm_zero, add_zero]

private lemma tsum_coeff_add_ge_two_le {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) ≤
      2 * (1 - α) * (-(r + Real.log (1 - r))) := by
  have hdom := (hasSum_pow_div_add_two (by rwa [abs_of_nonneg hr0])).mul_left (2 * (1 - α))
  have hle : ∀ n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
      ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) ≤
      2 * (1 - α) * (r ^ (n + 2) / (n + 2 : ℝ)) := fun n ↦ by
    have hc := hf.norm_taylorCoeff_add_le (n := n + 2) (by omega); push_cast at hc
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 _)).trans_eq (by ring)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hdom.summable).tsum_le_tsum
    hle hdom.summable).trans_eq hdom.tsum_eq

private lemma tsum_coeff_add_extremal_ge_two {α : ℝ} (hα1 : α < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) =
      2 * (1 - α) * (-(r + Real.log (1 - r))) := by
  have hdom := (hasSum_pow_div_add_two (by rwa [abs_of_nonneg hr0])).mul_left (2 * (1 - α))
  refine (tsum_congr fun n ↦ ?_).trans hdom.tsum_eq
  rw [coeff_add_extremal hα1 (by omega)]; push_cast; ring

end Helpers

/-! ### Theorem 2.19: Refined Harmonic Bohr Inequality with Weighted Quadratic Tail -/

section Theorem2_19

/-- Defining equation $H_7(r)$ for the refined Bohr radius in Theorem 2.19 (`e-2.21`). -/
noncomputable def refinedBohrEq7 (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r) +
    (2 * (1 - α) / (1 - r ^ N)) * (r ^ 2 + Real.log (1 - r ^ 2)))
/-- Definitional expansion of `refinedBohrEq7`. -/
theorem refinedBohrEq7_def (α : ℝ) (N : ℕ) (r : ℝ) :
    refinedBohrEq7 α N r = r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r) +
      (2 * (1 - α) / (1 - r ^ N)) * (r ^ 2 + Real.log (1 - r ^ 2))) := by rfl

private lemma refinedBohrEq7_add_distLowerBound (α : ℝ) (N : ℕ) {r : ℝ} (hr1 : r < 1) :
    refinedBohrEq7 α N r + distLowerBound α =
      r + 2 * (1 - α) * (-(r + Real.log (1 - r))) +
        (4 * (1 - α) ^ 2 / (1 - r ^ N)) * (-(r ^ 2 + Real.log (1 - r ^ 2))) := by
  rw [refinedBohrEq7_def, distLowerBound_def, log_two_sub_two_mul hr1]; ring

private lemma strictMonoOn_refinedBohrEq7 {α : ℝ} (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (refinedBohrEq7 α N) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsq₁ : r₁ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero⟩
  have hsq₂ : r₂ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, pow_lt_one₀ hr₂.1 hr₂.2 two_ne_zero⟩
  have hden2 : 0 < 1 - r₂ ^ N := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 (by omega))
  have hprod := mul_le_mul
    (div_le_div_of_nonneg_left (show 0 ≤ 4 * (1 - α) ^ 2 by positivity) hden2
      (sub_le_sub_left (pow_le_pow_left₀ hr₁.1 hlt.le N) 1))
    (monotoneOn_neg_add_log_one_sub hsq₁ hsq₂ (pow_le_pow_left₀ hr₁.1 hlt.le 2))
    (neg_add_log_one_sub_nonneg hsq₁) (by positivity)
  linarith [refinedBohrEq7_add_distLowerBound α N hr₁.2,
    refinedBohrEq7_add_distLowerBound α N hr₂.2,
    mul_le_mul_of_nonneg_left (monotoneOn_neg_add_log_one_sub hr₁ hr₂ hlt.le)
      (show 0 ≤ 2 * (1 - α) by linarith)]

/-- Existence and uniqueness of the refined Bohr radius $r_N(\alpha) \in (0, 1)$ solving
`refinedBohrEq7 α N r₀ = 0` (`e-2.21`). -/
theorem existsUnique_root_refinedBohrEq7 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) : ∃! r₀ ∈ Ioo (0 : ℝ) 1, refinedBohrEq7 α N r₀ = 0 := by
  have hlog2 : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r ^ 2)) (Ico 0 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).log
      fun r hr ↦ (sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 two_ne_zero)).ne'
  have hfrac : ContinuousOn (fun r : ℝ ↦ 2 * (1 - α) / (1 - r ^ N)) (Ico 0 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow N))
      fun r hr ↦ (sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by omega))).ne'
  have hcont : ContinuousOn (refinedBohrEq7 α N) (Ico 0 1) :=
    (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).add continuousOn_log_two_sub_two_mul).add
        (hfrac.mul ((continuousOn_id.pow 2).add hlog2))))
  have h0 : refinedBohrEq7 α N 0 < 0 := by
    rw [show refinedBohrEq7 α N 0 = -distLowerBound α by
      rw [refinedBohrEq7_def, distLowerBound_def, zero_pow (by omega : N ≠ 0)]; simp; ring]
    linarith [distLowerBound_pos hα0]
  refine existsUnique_root_Ioo_of_continuousOn_strictMono hcont
    (strictMonoOn_refinedBohrEq7 hα1 hN) h0
    (tendsto_atTop_mono' (𝓝[<] 1) ?_ (tendsto_linear_sub_two_mul_log hα1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hden : 0 < 1 - r ^ N := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by omega))
  have hnn : 0 ≤ (4 * (1 - α) ^ 2 / (1 - r ^ N)) * (-(r ^ 2 + Real.log (1 - r ^ 2))) :=
    mul_nonneg (by positivity)
      (neg_add_log_one_sub_nonneg ⟨sq_nonneg _, pow_lt_one₀ hr.1.le hr.2 two_ne_zero⟩)
  linarith [refinedBohrEq7_add_distLowerBound α N hr.2]

/-- **Theorem 2.19 (`th-2.19`, `e-2.20`)**: for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$, $N \ge 1$, and $0 \le r \le r_N(\alpha)$,
$r + \sum_{n=2}^\infty (|a_n|+|b_n|)r^n + \frac{1}{1-r^N}\sum_{n=2}^\infty n(|a_n|+|b_n|)^2 r^{2n}
\le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_19 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 1 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : refinedBohrEq7 α N r₀ = 0) {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
      (1 / (1 - r ^ N)) * ∑' n : ℕ, (n + 2 : ℝ) *
        (‖Complex.taylorCoeffAtZero h (n + 2)‖ + ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2 *
        r ^ (2 * (n + 2)) ≤ boundaryDist h g := by
  have hr1 : r < 1 := hrr₀.trans_lt hr₀.2
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0 hr1 two_ne_zero
  have hdom2 := (hasSum_pow_div_add_two hr2).mul_left (4 * (1 - α) ^ 2)
  have hle2 : ∀ n : ℕ, (n + 2 : ℝ) *
      (‖Complex.taylorCoeffAtZero h (n + 2)‖ + ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2 *
      r ^ (2 * (n + 2)) ≤ 4 * (1 - α) ^ 2 * ((r ^ 2) ^ (n + 2) / (n + 2 : ℝ)) := fun n ↦ by
    have hc := hf.norm_taylorCoeff_add_le (n := n + 2) (by omega); push_cast at hc
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc 2) hpos.le) (pow_nonneg hr0 _)).trans_eq ?_
    rw [pow_mul]; field_simp [hpos.ne']; ring
  have hsum2 := ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle2 hdom2.summable).tsum_le_tsum
    hle2 hdom2.summable).trans_eq hdom2.tsum_eq
  have hden : 0 < 1 - r ^ N := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hmul2 := mul_le_mul_of_nonneg_left hsum2 (one_div_nonneg.mpr hden.le)
  have hH7 := (le_zero_iff_le_of_strictMonoOn_root (strictMonoOn_refinedBohrEq7 hf.alpha_lt_one hN)
    hr₀ hroot ⟨hr0, hr1⟩).mpr hrr₀
  have hrew : 1 / (1 - r ^ N) * (4 * (1 - α) ^ 2 * (-(r ^ 2 + Real.log (1 - r ^ 2)))) =
      (4 * (1 - α) ^ 2 / (1 - r ^ N)) * (-(r ^ 2 + Real.log (1 - r ^ 2))) := by ring
  linarith [tsum_coeff_add_ge_two_le hf hr0 hr1, refinedBohrEq7_add_distLowerBound α N hr1,
    hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.19**: for `extremalAnalytic α`, equality holds at $r_0$ and `(2.20)`
strictly fails for every $r \in (r_0, 1)$. -/
theorem theorem_2_19_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : refinedBohrEq7 α N r₀ = 0) :
    (r₀ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₀ ^ (n + 2) +
        (1 / (1 - r₀ ^ N)) * ∑' n : ℕ, (n + 2 : ℝ) *
          (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2 * r₀ ^ (2 * (n + 2)) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1, boundaryDist (extremalAnalytic α) 0 <
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
        (1 / (1 - r ^ N)) * ∑' n : ℕ, (n + 2 : ℝ) *
          (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) := by
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
        (1 / (1 - r ^ N)) * ∑' n : ℕ, (n + 2 : ℝ) *
          (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) =
        refinedBohrEq7 α N r + distLowerBound α := fun r hr ↦ by
    have hr2 : |r ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr.1 hr.2 two_ne_zero
    have hdom2 := (hasSum_pow_div_add_two hr2).mul_left (4 * (1 - α) ^ 2)
    have hsum2 : ∑' n : ℕ, (n + 2 : ℝ) *
        (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2 * r ^ (2 * (n + 2)) =
        4 * (1 - α) ^ 2 * (-(r ^ 2 + Real.log (1 - r ^ 2))) := by
      refine (tsum_congr fun n ↦ ?_).trans hdom2.tsum_eq
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [coeff_add_extremal hα1 (by omega), pow_mul]; push_cast; field_simp [hpos.ne']; ring
    rw [tsum_coeff_add_extremal_ge_two hα1 hr.1 hr.2, hsum2,
      refinedBohrEq7_add_distLowerBound α N hr.2]; ring
  rw [boundaryDist_extremalAnalytic hα0 hα1]
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn (strictMonoOn_refinedBohrEq7 hα1 hN) hr₀ hroot hr.1 hr.2]

end Theorem2_19

/-! ### Theorem 2.22: Refined Harmonic Bohr Inequality with $m$-th Power Tail -/

section Theorem2_22

/-- Auxiliary weight $Q_m(r) = \frac{1}{1 + c} + \frac{r^m}{1 - r^m}$ in Theorem 2.22. -/
noncomputable def refinedBohrQ (c : ℝ) (m : ℕ) (r : ℝ) : ℝ := 1 / (1 + c) + r ^ m / (1 - r ^ m)
/-- Definitional expansion of `refinedBohrQ`. -/
theorem refinedBohrQ_def (c : ℝ) (m : ℕ) (r : ℝ) :
    refinedBohrQ c m r = 1 / (1 + c) + r ^ m / (1 - r ^ m) := by rfl
/-- Defining equation $H_8(r)$ for the refined Bohr radius in Theorem 2.22 (`e-2.24`). -/
noncomputable def refinedBohrEq8 (α c : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) -
    2 ^ m * (1 - α) ^ m * refinedBohrQ c m r * (r ^ m + r ^ (2 * m) / 2 + Real.log (1 - r ^ m))
/-- Definitional expansion of `refinedBohrEq8`. -/
theorem refinedBohrEq8_def (α c : ℝ) (m : ℕ) (r : ℝ) :
    refinedBohrEq8 α c m r = r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) -
      2 ^ m * (1 - α) ^ m * refinedBohrQ c m r *
        (r ^ m + r ^ (2 * m) / 2 + Real.log (1 - r ^ m)) := by rfl

private lemma refinedBohrQ_nonneg {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 ≤ refinedBohrQ c m r := by
  have hr0 : 0 ≤ r := hr.1
  have h1 : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by omega))
  rw [refinedBohrQ_def]; positivity

private lemma monotoneOn_refinedBohrQ {c : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (refinedBohrQ c m) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hd1 : 0 < 1 - r₁ ^ m := sub_pos.mpr (pow_lt_one₀ hr₁.1 hr₁.2 (by omega))
  have hd2 : 0 < 1 - r₂ ^ m := sub_pos.mpr (pow_lt_one₀ hr₂.1 hr₂.2 (by omega))
  have hp : r₁ ^ m ≤ r₂ ^ m := pow_le_pow_left₀ hr₁.1 hle m
  rw [refinedBohrQ_def, refinedBohrQ_def]
  have hle' : r₁ ^ m * (1 - r₂ ^ m) ≤ r₂ ^ m * (1 - r₁ ^ m) := by nlinarith
  linarith [(div_le_div_iff₀ hd1 hd2).mpr hle']

private lemma refinedBohrEq8_add_distLowerBound (α c : ℝ) (m : ℕ) {r : ℝ} (hr1 : r < 1) :
    refinedBohrEq8 α c m r + distLowerBound α =
      r + 2 * (1 - α) * (-(r + Real.log (1 - r))) +
        2 ^ m * (1 - α) ^ m * refinedBohrQ c m r *
          (-(r ^ m + (r ^ m) ^ 2 / 2 + Real.log (1 - r ^ m))) := by
  rw [refinedBohrEq8_def, distLowerBound_def, log_two_sub_two_mul hr1,
    show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul]]; ring

private lemma strictMonoOn_refinedBohrEq8 {α c : ℝ} (hα1 : α < 1) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) : StrictMonoOn (refinedBohrEq8 α c m) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1a : 0 ≤ 1 - α := by linarith
  have hm₁ : r₁ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₁.1 _, pow_lt_one₀ hr₁.1 hr₁.2 (by omega)⟩
  have hm₂ : r₂ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₂.1 _, pow_lt_one₀ hr₂.1 hr₂.2 (by omega)⟩
  have hprod := mul_le_mul (monotoneOn_refinedBohrQ (c := c) hm hr₁ hr₂ hlt.le)
    (monotoneOn_neg_add_sq_div_two_add_log hm₁ hm₂ (pow_le_pow_left₀ hr₁.1 hlt.le m))
    (neg_add_sq_div_two_add_log_nonneg hm₁) (refinedBohrQ_nonneg hc hm hr₂)
  linarith [refinedBohrEq8_add_distLowerBound α c m hr₁.2,
    refinedBohrEq8_add_distLowerBound α c m hr₂.2,
    mul_le_mul_of_nonneg_left (monotoneOn_neg_add_log_one_sub hr₁ hr₂ hlt.le)
      (show 0 ≤ 2 * (1 - α) by linarith),
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 ^ m * (1 - α) ^ m by positivity)]

/-- Existence and uniqueness of the refined Bohr radius $r_m(\alpha) \in (0, 1)$ solving
`refinedBohrEq8 α c m r₀ = 0` (`e-2.24`). -/
theorem existsUnique_root_refinedBohrEq8 {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) : ∃! r₀ ∈ Ioo (0 : ℝ) 1, refinedBohrEq8 α c m r₀ = 0 := by
  have hcontQ : ContinuousOn (refinedBohrQ c m) (Ico 0 1) :=
    continuousOn_const.add ((continuousOn_id.pow m).div
      (continuousOn_const.sub (continuousOn_id.pow m))
      fun r hr ↦ (sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by omega))).ne')
  have hlogm : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r ^ m)) (Ico 0 1) :=
    (continuousOn_const.sub (continuousOn_id.pow m)).log
      fun r hr ↦ (sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by omega))).ne'
  have hcont : ContinuousOn (refinedBohrEq8 α c m) (Ico 0 1) :=
    ((continuousOn_id.sub continuousOn_const).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
        continuousOn_log_two_sub_two_mul))).sub
      ((continuousOn_const.mul hcontQ).mul
        (((continuousOn_id.pow m).add ((continuousOn_id.pow (2 * m)).div_const 2)).add hlogm))
  have h0 : refinedBohrEq8 α c m 0 < 0 := by
    rw [show refinedBohrEq8 α c m 0 = -distLowerBound α by
      rw [refinedBohrEq8_def, distLowerBound_def, zero_pow (by omega : m ≠ 0),
        zero_pow (by omega : 2 * m ≠ 0)]; simp; ring]
    linarith [distLowerBound_pos hα0]
  refine existsUnique_root_Ioo_of_continuousOn_strictMono hcont
    (strictMonoOn_refinedBohrEq8 hα1 hc hm) h0
    (tendsto_atTop_mono' (𝓝[<] 1) ?_ (tendsto_linear_sub_two_mul_log hα1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hrm : r ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr.1.le _, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  have h1a : 0 ≤ 1 - α := by linarith
  have hnn : 0 ≤ 2 ^ m * (1 - α) ^ m * refinedBohrQ c m r *
      (-(r ^ m + (r ^ m) ^ 2 / 2 + Real.log (1 - r ^ m))) :=
    mul_nonneg (mul_nonneg (by positivity) (refinedBohrQ_nonneg hc hm ⟨hr.1.le, hr.2⟩))
      (neg_add_sq_div_two_add_log_nonneg hrm)
  linarith [refinedBohrEq8_add_distLowerBound α c m hr.2]

/-- **Theorem 2.22 (`th-2.22`, `e-2.23`)**: for $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$, $m \ge 1$, $c = |a_2| + |b_2|$, and
$0 \le r \le r_m(\alpha)$,
$r + \sum_{n=2}^\infty (|a_n|+|b_n|)r^n + Q_m(r)\sum_{n=3}^\infty n^{m-1}(|a_n|+|b_n|)^m r^{mn}
\le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_22 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {m : ℕ} (hm : 1 ≤ m) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : refinedBohrEq8 α
      (‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖) m r₀ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
      refinedBohrQ (‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖) m r *
        ∑' n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
          (‖Complex.taylorCoeffAtZero h (n + 3)‖ + ‖Complex.taylorCoeffAtZero g (n + 3)‖) ^ m *
          r ^ (m * (n + 3)) ≤ boundaryDist h g := by
  set c : ℝ := ‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖
  have hc : 0 ≤ c := by positivity
  have hr1 : r < 1 := hrr₀.trans_lt hr₀.2
  have hrm : |r ^ m| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hr0 m)]; exact pow_lt_one₀ hr0 hr1 (by omega)
  have hdom2 := (hasSum_pow_div_add_three hrm).mul_left (2 ^ m * (1 - α) ^ m)
  have hle2 : ∀ n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
      (‖Complex.taylorCoeffAtZero h (n + 3)‖ + ‖Complex.taylorCoeffAtZero g (n + 3)‖) ^ m *
      r ^ (m * (n + 3)) ≤ 2 ^ m * (1 - α) ^ m * ((r ^ m) ^ (n + 3) / (n + 3 : ℝ)) := fun n ↦ by
    have hc3 := hf.norm_taylorCoeff_add_le (n := n + 3) (by omega); push_cast at hc3
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hpn : ((n : ℝ) + 3) ^ m = ((n : ℝ) + 3) ^ (m - 1) * ((n : ℝ) + 3) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc3 m) (by positivity)) (pow_nonneg hr0 _)).trans_eq ?_
    rw [div_pow, mul_pow, pow_mul, hpn]; field_simp [hpos.ne', (pow_pos hpos (m - 1)).ne']
  have hsum2 := ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle2 hdom2.summable).tsum_le_tsum
    hle2 hdom2.summable).trans_eq hdom2.tsum_eq
  have hmul2 := mul_le_mul_of_nonneg_left hsum2 (refinedBohrQ_nonneg hc hm ⟨hr0, hr1⟩)
  have hH8 := (le_zero_iff_le_of_strictMonoOn_root (strictMonoOn_refinedBohrEq8 hf.alpha_lt_one
    hc hm) hr₀ hroot ⟨hr0, hr1⟩).mpr hrr₀
  have hrew : refinedBohrQ c m r *
      (2 ^ m * (1 - α) ^ m * (-(r ^ m + (r ^ m) ^ 2 / 2 + Real.log (1 - r ^ m)))) =
      2 ^ m * (1 - α) ^ m * refinedBohrQ c m r *
        (-(r ^ m + (r ^ m) ^ 2 / 2 + Real.log (1 - r ^ m))) := by ring
  linarith [tsum_coeff_add_ge_two_le hf hr0 hr1, refinedBohrEq8_add_distLowerBound α c m hr1,
    hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.22**: for `extremalAnalytic α` (where $|a_2| + |b_2| = 1 - \alpha$),
equality holds at $r_0$ and `(2.23)` strictly fails for every $r \in (r_0, 1)$. -/
theorem theorem_2_22_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : refinedBohrEq8 α (1 - α) m r₀ = 0) :
    (r₀ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₀ ^ (n + 2) +
        refinedBohrQ (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) m r₀ *
          ∑' n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
            (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) ^ m * r₀ ^ (m * (n + 3)) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1, boundaryDist (extremalAnalytic α) 0 <
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
        refinedBohrQ (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) m r *
          ∑' n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
            (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) ^ m * r ^ (m * (n + 3)) := by
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
        refinedBohrQ (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) m r *
          ∑' n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
            (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) ^ m * r ^ (m * (n + 3)) =
        refinedBohrEq8 α (1 - α) m r + distLowerBound α := fun r hr ↦ by
    have hrm : |r ^ m| < 1 := by
      rw [abs_of_nonneg (pow_nonneg hr.1 m)]; exact pow_lt_one₀ hr.1 hr.2 (by omega)
    have hdom2 := (hasSum_pow_div_add_three hrm).mul_left (2 ^ m * (1 - α) ^ m)
    have hsum2 : ∑' n : ℕ, (n + 3 : ℝ) ^ (m - 1) *
        (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) ^ m * r ^ (m * (n + 3)) =
        2 ^ m * (1 - α) ^ m * (-(r ^ m + (r ^ m) ^ 2 / 2 + Real.log (1 - r ^ m))) := by
      refine (tsum_congr fun n ↦ ?_).trans hdom2.tsum_eq
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hpn : ((n : ℝ) + 3) ^ m = ((n : ℝ) + 3) ^ (m - 1) * ((n : ℝ) + 3) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [coeff_add_extremal hα1 (by omega)]; push_cast; rw [div_pow, mul_pow, pow_mul, hpn]
      field_simp [hpos.ne', (pow_pos hpos (m - 1)).ne']
    have hc2 : ‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖ = 1 - α := by
      rw [coeff_add_extremal hα1 le_rfl]; norm_num
    rw [hc2, tsum_coeff_add_extremal_ge_two hα1 hr.1 hr.2, hsum2,
      refinedBohrEq8_add_distLowerBound α (1 - α) m hr.2]; ring
  rw [boundaryDist_extremalAnalytic hα0 hα1]
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn
    (strictMonoOn_refinedBohrEq8 hα1 (by linarith) hm) hr₀ hroot hr.1 hr.2]

end Theorem2_22

/-! ### Theorem 2.25: Refined Harmonic Bohr Inequality and Printed Equation `(2.27)` Errata -/

section Theorem2_25

/-- Rational correction term $R(r) = \frac{(1 - (1 + c - c^2)) r}{1 - c r}$ in Theorem 2.25. -/
noncomputable def refinedBohrR (c r : ℝ) : ℝ := (1 - (1 + c - c ^ 2)) * r / (1 - c * r)
/-- Definitional expansion of `refinedBohrR`. -/
theorem refinedBohrR_def (c r : ℝ) :
    refinedBohrR c r = (1 - (1 + c - c ^ 2)) * r / (1 - c * r) := by rfl
/-- Repaired defining equation $H_9(r)$ (source proof L1042) for Theorem 2.25. -/
noncomputable def refinedBohrEq9 (α c r : ℝ) : ℝ :=
  r + refinedBohrR c r - 2 * (1 - α) * (r + r ^ 2 / 2 - 1 + Real.log (2 - 2 * r)) - 1
/-- Definitional expansion of `refinedBohrEq9`. -/
theorem refinedBohrEq9_def (α c r : ℝ) :
    refinedBohrEq9 α c r =
      r + refinedBohrR c r - 2 * (1 - α) * (r + r ^ 2 / 2 - 1 + Real.log (2 - 2 * r)) - 1 := by rfl

private lemma refinedBohrEq9_add_distLowerBound (α c : ℝ) {r : ℝ} (hr1 : r < 1) :
    refinedBohrEq9 α c r + distLowerBound α =
      r + refinedBohrR c r + 2 * (1 - α) * (-(r + r ^ 2 / 2 + Real.log (1 - r))) := by
  rw [refinedBohrEq9_def, distLowerBound_def, log_two_sub_two_mul hr1]; ring

private lemma continuousOn_refinedBohrEq9 {α c : ℝ} (hc1 : c ≤ 1) :
    ContinuousOn (refinedBohrEq9 α c) (Ico 0 1) := by
  have hR : ContinuousOn (refinedBohrR c) (Ico 0 1) :=
    (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun r hr ↦ by nlinarith [hr.1, hr.2]
  exact ((continuousOn_id.add hR).sub (continuousOn_const.mul
    (((continuousOn_id.add ((continuousOn_id.pow 2).div_const 2)).sub continuousOn_const).add
      continuousOn_log_two_sub_two_mul))).sub continuousOn_const

private lemma hasDerivAt_refinedBohrEq9 {α c r : ℝ} (hcr : 1 - c * r ≠ 0) (hr1 : r < 1) :
    HasDerivAt (refinedBohrEq9 α c)
      (1 - c * (1 - c) / (1 - c * r) ^ 2 + 2 * (1 - α) * r ^ 2 / (1 - r)) r := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have h2r : 2 - 2 * r ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 - (1 + c - c ^ 2)) * x) (1 - (1 + c - c ^ 2)) r := by
    simpa using (hasDerivAt_id r).const_mul (1 - (1 + c - c ^ 2))
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - c * x) (-c) r := by
    simpa using ((hasDerivAt_id r).const_mul c).const_sub 1
  have hdR : HasDerivAt (refinedBohrR c) ((1 - (1 + c - c ^ 2)) / (1 - c * r) ^ 2) r :=
    (hnum.div hden hcr).congr_deriv (by field_simp [hcr]; ring)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
    simpa using (hasDerivAt_pow 2 r).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 - 2 * x) (-2) r := by
    simpa using ((hasDerivAt_id r).const_mul 2).const_sub 2
  have hdLog := (((hasDerivAt_id r).add hsq).sub_const 1).add (h2.log h2r)
  exact ((((hasDerivAt_id r).add hdR).sub (hdLog.const_mul (2 * (1 - α)))).sub_const 1).congr_deriv
    (by field_simp [hcr, h1r, h2r]; ring)

private lemma strictMonoOn_refinedBohrEq9 {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hc1 : c ≤ 1 - α) : StrictMonoOn (refinedBohrEq9 α c) (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (0 : ℝ) 1)
    (continuousOn_refinedBohrEq9 (by linarith)) fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hcr_pos : 0 < 1 - c * r := by nlinarith [hr.1, hr.2]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  rw [(hasDerivAt_refinedBohrEq9 hcr_pos.ne' hr.2).deriv]
  by_cases hcr : c * r < 1 / 2
  · have hdiv : c * (1 - c) / (1 - c * r) ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hcr_pos)).mpr (by nlinarith [sq_nonneg (c - 1 / 2)])
    have hnn : 0 ≤ 2 * (1 - α) * r ^ 2 / (1 - r) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (sq_nonneg r)) h1r_pos.le
    linarith
  · push Not at hcr
    have hr_half : 1 / 2 ≤ r := by nlinarith [hr.1]
    have hnum : 1 / 2 ≤ 2 * (1 - α) * r ^ 2 := by nlinarith [hr.1]
    have hterm2 : 1 / (2 * (1 - r)) ≤ 2 * (1 - α) * r ^ 2 / (1 - r) := by
      rw [div_le_div_iff₀ (by positivity) h1r_pos]; nlinarith
    have hterm1 : c * (1 - c) / (1 - c * r) ^ 2 ≤ 1 / (4 * (1 - r)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hcr_pos) (by positivity)]
      nlinarith [sq_nonneg ((1 - c) - c * (1 - r))]
    have hpos : 0 < 1 / (4 * (1 - r)) := by positivity
    have hdiff : 1 / (2 * (1 - r)) - 1 / (4 * (1 - r)) = 1 / (4 * (1 - r)) := by
      field_simp [h1r_pos.ne']; ring
    linarith

/-- Existence and uniqueness of the refined Bohr radius $r_\alpha \in (0, 1)$ solving the
repaired equation `refinedBohrEq9 α c r₀ = 0` (`e-6.31`). -/
theorem existsUnique_root_refinedBohrEq9 {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - α) : ∃! r₀ ∈ Ioo (0 : ℝ) 1, refinedBohrEq9 α c r₀ = 0 := by
  have h0 : refinedBohrEq9 α c 0 < 0 := by
    rw [show refinedBohrEq9 α c 0 = -distLowerBound α by
      rw [refinedBohrEq9_def, refinedBohrR_def, distLowerBound_def]; simp; ring]
    linarith [distLowerBound_pos hα0]
  have h1 : Tendsto (fun r : ℝ ↦ r - c - 2 * (1 - α) * (r + r ^ 2 / 2 - 1 + Real.log 2) - 1)
      (𝓝[<] 1) (𝓝 (1 - c - 2 * (1 - α) * (1 + 1 ^ 2 / 2 - 1 + Real.log 2) - 1)) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ r - c - 2 * (1 - α) *
      (r + r ^ 2 / 2 - 1 + Real.log 2) - 1).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine existsUnique_root_Ioo_of_continuousOn_strictMono
    (continuousOn_refinedBohrEq9 (by linarith)) (strictMonoOn_refinedBohrEq9 hα0 hα1 hc1) h0
    (tendsto_atTop_mono' (𝓝[<] 1) ?_
      (h1.add_atTop (tendsto_neg_log_one_sub_atTop.const_mul_atTop
        (show 0 < 2 * (1 - α) by linarith))))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hR : -c ≤ refinedBohrR c r := by
    rw [refinedBohrR_def, le_div_iff₀ (by nlinarith [hr.1, hr.2])]
    nlinarith [hr.2, mul_nonneg hc0 (sub_pos.mpr hr.2).le]
  rw [refinedBohrEq9_def, log_two_sub_two_mul hr.2]; linarith

/-- **Theorem 2.25 (`th-2.25`, `e-2.26`, repaired with $H_9$ from L1042)**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, $c = |a_2| + |b_2|$, and
$0 \le r \le r_\alpha$,
$r + R(r) + \sum_{n=3}^\infty (|a_n|+|b_n|) r^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_25 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : refinedBohrEq9 α
      (‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖) r₀ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r + refinedBohrR (‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖) r +
      ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 3)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 3)‖) * r ^ (n + 3) ≤ boundaryDist h g := by
  set c : ℝ := ‖Complex.taylorCoeffAtZero h 2‖ + ‖Complex.taylorCoeffAtZero g 2‖
  have hc1 : c ≤ 1 - α := by
    have h2 := hf.norm_taylorCoeff_add_le (n := 2) le_rfl; norm_num at h2; linarith
  have hr1 : r < 1 := hrr₀.trans_lt hr₀.2
  have hdom := (hasSum_pow_div_add_three (by rwa [abs_of_nonneg hr0])).mul_left (2 * (1 - α))
  have hle : ∀ n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 3)‖ +
      ‖Complex.taylorCoeffAtZero g (n + 3)‖) * r ^ (n + 3) ≤
      2 * (1 - α) * (r ^ (n + 3) / (n + 3 : ℝ)) := fun n ↦ by
    have hc3 := hf.norm_taylorCoeff_add_le (n := n + 3) (by omega); push_cast at hc3
    exact (mul_le_mul_of_nonneg_right hc3 (pow_nonneg hr0 _)).trans_eq (by ring)
  have hsum := ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hdom.summable).tsum_le_tsum
    hle hdom.summable).trans_eq hdom.tsum_eq
  have hH9 := (le_zero_iff_le_of_strictMonoOn_root
    (strictMonoOn_refinedBohrEq9 hf.alpha_nonneg hf.alpha_lt_one hc1)
    hr₀ hroot ⟨hr0, hr1⟩).mpr hrr₀
  linarith [refinedBohrEq9_add_distLowerBound α c hr1, hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.25**: for `extremalAnalytic α` (where $|a_2| + |b_2| = 1 - \alpha$),
equality holds at $r_0$ and `(2.26)` strictly fails for every $r \in (r_0, 1)$. -/
theorem theorem_2_25_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : refinedBohrEq9 α (1 - α) r₀ = 0) :
    (r₀ + refinedBohrR (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) r₀ +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) * r₀ ^ (n + 3) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1, boundaryDist (extremalAnalytic α) 0 <
      r + refinedBohrR (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) r +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) * r ^ (n + 3) := by
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      r + refinedBohrR (‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖) r +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) * r ^ (n + 3) =
        refinedBohrEq9 α (1 - α) r + distLowerBound α := fun r hr ↦ by
    have hdom := (hasSum_pow_div_add_three (by rw [abs_of_nonneg hr.1]; exact hr.2)).mul_left
      (2 * (1 - α))
    have hsum : ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 3)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 3)‖) * r ^ (n + 3) =
        2 * (1 - α) * (-(r + r ^ 2 / 2 + Real.log (1 - r))) := by
      refine (tsum_congr fun n ↦ ?_).trans hdom.tsum_eq
      rw [coeff_add_extremal hα1 (by omega)]; push_cast; ring
    have hc2 : ‖Complex.taylorCoeffAtZero (extremalAnalytic α) 2‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖ = 1 - α := by
      rw [coeff_add_extremal hα1 le_rfl]; norm_num
    rw [hc2, hsum, refinedBohrEq9_add_distLowerBound α (1 - α) hr.2]
  rw [boundaryDist_extremalAnalytic hα0 hα1]
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn
    (strictMonoOn_refinedBohrEq9 hα0 hα1 le_rfl) hr₀ hroot hr.1 hr.2]

/-- Printed left-hand side of equation `(2.27)` in the statement of Theorem 2.25 (L733). -/
noncomputable def refinedBohrEq9Printed (α c r : ℝ) : ℝ :=
  r - (1 - c ^ 2) * r / (1 - c * r) -
    2 * (1 - α) * (r + r ^ 2 / 2 - 1 + Real.log (2 - 2 * r))
/-- Definitional expansion of `refinedBohrEq9Printed`. -/
theorem refinedBohrEq9Printed_def (α c r : ℝ) :
    refinedBohrEq9Printed α c r = r - (1 - c ^ 2) * r / (1 - c * r) -
      2 * (1 - α) * (r + r ^ 2 / 2 - 1 + Real.log (2 - 2 * r)) := by rfl

/-- **Errata counterexample for printed `(2.27)`**: for $\alpha = 0$ and $f_0 \in
\mathcal{P}_{\mathcal{H}}^0(0)$ ($|a_2| + |b_2| = 1$), `refinedBohrEq9Printed 0 1 r > 0` for every
$r \in (0, 1)$, so `(2.27)` has no root in $(0, 1)$. -/
theorem theorem_2_25_printed_no_root :
    IsInClassPH0 0 (extremalAnalytic 0) 0 ∧
    ‖Complex.taylorCoeffAtZero (extremalAnalytic 0) 2‖ +
      ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) 2‖ = 1 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, 0 < refinedBohrEq9Printed 0 1 r := by
  refine ⟨isInClassPH0_extremalAnalytic le_rfl zero_lt_one,
    by rw [coeff_add_extremal zero_lt_one le_rfl]; norm_num, fun r hr ↦ ?_⟩
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have htail := neg_add_sq_div_two_add_log_nonneg ⟨hr.1.le, hr.2⟩
  have heq : refinedBohrEq9Printed 0 1 r =
      2 * (1 - Real.log 2) + r + 2 * (-(r + r ^ 2 / 2 + Real.log (1 - r))) := by
    rw [refinedBohrEq9Printed_def, log_two_sub_two_mul hr.2]; ring
  linarith [hr.1]

end Theorem2_25

/-! ### Cited Analytic Bohr Theorems (`him-thm-1.5` & `him-thm-4.1`) -/

section CitedAnalyticBohr

private lemma isDiskSchur_of_isBoundedByOneOnDisc {f : ℂ → ℂ}
    (hf : Complex.IsBoundedByOneOnDisc f) : Complex.IsDiskSchur f :=
  Complex.isDiskSchur_iff.mpr ⟨hf.differentiableOn, fun _ hz ↦ hf.norm_le_one hz⟩

private lemma isBoundedByOneOnDisc_of_isDiskSchur {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) : Complex.IsBoundedByOneOnDisc f :=
  ⟨hf.differentiableOn, fun _ hz ↦ mem_closedBall_zero_iff.mpr (hf.norm_le_one hz)⟩

private lemma taylorCoeffAtZero_eq_taylorCoeffZero (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffAtZero f k = Complex.taylorCoeffZero f k := by
  rw [Complex.taylorCoeffAtZero_def, Complex.taylorCoeffZero_def, div_eq_inv_mul]

private lemma tsum_tail_norm_le {f : ℂ → ℂ} (hf : Complex.IsBoundedByOneOnDisc f)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * r ^ (n + N) ≤
      (1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r) := by
  have hdom : HasSum (fun n : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * r ^ N) * r ^ n)
      ((1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * r ^ (n + N) ≤
      ((1 - ‖f 0‖ ^ 2) * r ^ N) * r ^ n := fun n ↦ by
    rw [pow_add, mul_comm (r ^ n) (r ^ N), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hf.norm_taylorCoeffAtZero_le (by omega)) (pow_nonneg hr0 N)) (pow_nonneg hr0 n)
  exact (((summable_nat_add_iff N).mpr (Complex.summable_norm_taylorCoeffAtZero_mul_pow
    hf.differentiableOn (by rwa [abs_of_nonneg hr0]))).tsum_le_tsum hle hdom.summable).trans_eq
    hdom.tsum_eq

private lemma exists_bohrExtremal_neg_of_tendsto_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (htend : Tendsto G (𝓝[<] 1) (𝓝 L)) :
    ∃ a ∈ Ioo (0 : ℝ) 1, 0 < G a ∧ Complex.IsBoundedByOneOnDisc (Complex.bohrExtremal a) ∧
      ‖-(r : ℂ)‖ = r ∧ ‖Complex.bohrExtremal a (-(r : ℂ))‖ = (a + r) / (1 + a * r) ∧
      ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (n + N)‖ *
        ‖-(r : ℂ)‖ ^ (n + N) = (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
  obtain ⟨a, ha_pos, ha_Ioo⟩ :=
    ((htend.eventually (Ioi_mem_nhds hL)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hnr : ‖-(r : ℂ)‖ = r := by rw [norm_neg, Complex.norm_of_nonneg hr0.le]
  refine ⟨a, ha_Ioo, ha_pos, (Complex.isUnitDiscSelfMap_bohrExtremal
    (by rw [abs_of_nonneg ha_Ioo.1.le]; exact ha_Ioo.2)).isBoundedByOneOnDisc, hnr, ?_, ?_⟩
  · rw [Complex.bohrExtremal_apply,
      show (a : ℂ) - -(r : ℂ) = ((a + r : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (a : ℂ) * -(r : ℂ) = ((1 + a * r : ℝ) : ℂ) by push_cast; ring,
      norm_div, Complex.norm_of_nonneg (by linarith [ha_Ioo.1]),
      Complex.norm_of_nonneg (by nlinarith [ha_Ioo.1])]
  · rw [hnr]
    have hdom : HasSum (fun n : ℕ ↦ ((1 - a ^ 2) * a ^ (N - 1) * r ^ N) * (a * r) ^ n)
        ((1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one (mul_nonneg ha_Ioo.1.le hr0.le)
        (by nlinarith [ha_Ioo.1, ha_Ioo.2])).mul_left _
    refine (tsum_congr fun n ↦ ?_).trans hdom.tsum_eq
    rw [show n + N = (n + (N - 1)) + 1 by omega,
      Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha_Ioo.1.le, ha_Ioo.2⟩ (n + (N - 1)),
      show n + (N - 1) + 1 = N + n by omega, pow_add, pow_add, mul_pow]; ring

private lemma strictMonoOn_bohrRogosinski_poly {c : ℝ} (hc : 0 < c) (N : ℕ) :
    StrictMonoOn (fun r : ℝ ↦ c * (1 + r) * r ^ N - (1 - r) ^ 2) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 := mul_le_mul (show c * (1 + r₁) ≤ c * (1 + r₂) by nlinarith)
    (pow_le_pow_left₀ hr₁.1 hlt.le N) (pow_nonneg hr₁.1 N) (by nlinarith [hr₂.1])
  linarith [show (1 - r₂) ^ 2 < (1 - r₁) ^ 2 by nlinarith [hr₁.2, hr₂.2]]

private lemma existsUnique_root_bohrRogosinski_poly {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    ∃! R ∈ Ioo (0 : ℝ) 1, c * (1 + R) * R ^ N - (1 - R) ^ 2 = 0 := by
  let ψ : ℝ → ℝ := fun r ↦ c * (1 + r) * r ^ N - (1 - r) ^ 2
  have h0 : ψ 0 = -1 := by simp [ψ, zero_pow (by omega : N ≠ 0)]
  have h1 : ψ 1 = 2 * c := by simp [ψ]; ring
  obtain ⟨R, hRIcc, hR0⟩ := intermediate_value_Icc zero_le_one
    (by fun_prop : Continuous ψ).continuousOn
    (show (0 : ℝ) ∈ Icc (ψ 0) (ψ 1) by rw [h0, h1]; constructor <;> linarith)
  have hR_pos : 0 < R := lt_of_le_of_ne hRIcc.1 fun h ↦ by rw [← h, h0] at hR0; norm_num at hR0
  have hR_lt : R < 1 := lt_of_le_of_ne hRIcc.2 fun h ↦ by rw [h, h1] at hR0; linarith
  refine ⟨R, ⟨⟨hR_pos, hR_lt⟩, hR0⟩, fun r ⟨hr, hr0⟩ ↦ ?_⟩
  rcases lt_trichotomy r R with hlt | rfl | hgt
  · exact absurd (strictMonoOn_bohrRogosinski_poly hc N ⟨hr.1.le, hr.2⟩ ⟨hR_pos.le, hR_lt⟩ hlt)
      (by simp [ψ, hr0, hR0])
  · rfl
  · exact absurd (strictMonoOn_bohrRogosinski_poly hc N ⟨hR_pos.le, hR_lt⟩ ⟨hr.1.le, hr.2⟩ hgt)
      (by simp [ψ, hr0, hR0])

/-- Existence and uniqueness of $R_N \in (0, 1)$ solving $2(1 + R)R^N - (1 - R)^2 = 0$
(`him-thm-1.5`). -/
theorem existsUnique_root_bohrRogosinski_one {N : ℕ} (hN : 1 ≤ N) :
    ∃! R ∈ Ioo (0 : ℝ) 1, 2 * (1 + R) * R ^ N - (1 - R) ^ 2 = 0 :=
  existsUnique_root_bohrRogosinski_poly two_pos hN

/-- **Cited Theorem 1.5, Part 1 (`him-thm-1.5`, `him-e-1.6`)**: for `f` analytic and bounded by
`1` on $\mathbb{D}$ and $N \ge 1$, $|f(z)| + \sum_{n=N}^\infty |a_n| |z|^n \le 1$ for
$|z| \le R_N$. -/
theorem cited_bohr_rogosinski_one {f : ℂ → ℂ} (hf : Complex.IsBoundedByOneOnDisc f)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    (hroot : 2 * (1 + R) * R ^ N - (1 - R) ^ 2 = 0) {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * ‖z‖ ^ (n + N) ≤ 1 := by
  set r : ℝ := ‖z‖; set a : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z; have hr1 : r < 1 := hzR.trans_lt hR.2
  have ha0 : 0 ≤ a := norm_nonneg (f 0); have ha1 : a ≤ 1 := hf.norm_apply_zero_le_one
  have h1 : ‖f z‖ ≤ (r + a) / (1 + a * r) := by
    simpa [r, a, mul_comm] using hf.norm_apply_le (mem_ball_zero_iff.mpr hr1)
  have hψ := (le_zero_iff_le_of_strictMonoOn_root (strictMonoOn_bohrRogosinski_poly two_pos N)
    hR hroot ⟨hr0, hr1⟩).mpr hzR
  have har : a * r ≤ r := by nlinarith
  have hprod : (1 + a) * (1 + a * r) * r ^ N ≤ (1 - r) ^ 2 :=
    (mul_le_mul_of_nonneg_right (show (1 + a) * (1 + a * r) ≤ 2 * (1 + r) by nlinarith)
      (pow_nonneg hr0 N)).trans (by linarith)
  have hden1 : 0 < 1 + a * r := by positivity
  have hden2 : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : 1 - ((r + a) / (1 + a * r) + (1 - a ^ 2) * r ^ N / (1 - r)) =
      (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) / ((1 + a * r) * (1 - r)) := by
    field_simp [hden1.ne', hden2.ne']; ring
  have hnn : 0 ≤ (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) /
      ((1 + a * r) * (1 - r)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hprod)) (mul_pos hden1 hden2).le
  linarith [tsum_tail_norm_le hf hN hr0 hr1]

/-- **Sharpness of Cited Theorem 1.5, Part 1**: for every $r \in (R_N, 1)$, some bounded analytic
function (`Complex.bohrExtremal a` as $a \to 1^-$) violates `(1.6)` at $|z| = r$. -/
theorem cited_bohr_rogosinski_one_sharp {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    (hroot : 2 * (1 + R) * R ^ N - (1 - R) ^ 2 = 0) {r : ℝ} (hr : r ∈ Ioo R 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsBoundedByOneOnDisc f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * ‖z‖ ^ (n + N) := by
  have hr0 : 0 < r := hR.1.trans hr.1
  have hψ := pos_of_gt_root_of_strictMonoOn (strictMonoOn_bohrRogosinski_poly two_pos N)
    hR hroot hr.1 hr.2
  have hlim_pos : 0 < 2 * r ^ N / (1 - r) - (1 - r) / (1 + r) := by
    rw [show 2 * r ^ N / (1 - r) - (1 - r) / (1 + r) =
      (2 * (1 + r) * r ^ N - (1 - r) ^ 2) / ((1 - r) * (1 + r)) by
        field_simp [(sub_pos.mpr hr.2).ne', (by linarith : 1 + r ≠ 0)]]
    exact div_pos hψ (mul_pos (sub_pos.mpr hr.2) (by linarith))
  have htend : Tendsto (fun a : ℝ ↦ (1 + a) * a ^ (N - 1) * r ^ N / (1 - a * r) -
      (1 - r) / (1 + a * r)) (𝓝[<] 1) (𝓝 (2 * r ^ N / (1 - r) - (1 - r) / (1 + r))) := by
    have hcont : ContinuousAt
        (fun a : ℝ ↦ (1 + a) * a ^ (N - 1) * r ^ N / (1 - a * r) - (1 - r) / (1 + a * r)) 1 :=
      ((((continuousAt_const.add continuousAt_id).mul (continuousAt_id.pow (N - 1))).mul
        continuousAt_const).div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [hr.2])).sub
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (by linarith))
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  obtain ⟨a, ha_Ioo, ha_pos, hbd, hnr, hfn, hts⟩ :=
    exists_bohrExtremal_neg_of_tendsto_pos hN hr0 hr.2 hlim_pos htend
  refine ⟨Complex.bohrExtremal a, -(r : ℂ), hbd, hnr, ?_⟩
  rw [hfn, hts]
  have h1ar : 0 < 1 - a * r := by nlinarith [ha_Ioo.1, ha_Ioo.2, hr.2]
  have h1par : 0 < 1 + a * r := by nlinarith [ha_Ioo.1, hr0]
  have hdiff : (a + r) / (1 + a * r) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
      (1 - a) * ((1 + a) * a ^ (N - 1) * r ^ N / (1 - a * r) - (1 - r) / (1 + a * r)) := by
    field_simp [h1ar.ne', h1par.ne']; ring
  linarith [mul_pos (sub_pos.mpr ha_Ioo.2) ha_pos]

/-- Existence and uniqueness of $R'_N \in (0, 1)$ solving $(1 + R)R^N - (1 - R)^2 = 0$
(`him-thm-1.5`). -/
theorem existsUnique_root_bohrRogosinski_two {N : ℕ} (hN : 1 ≤ N) :
    ∃! R ∈ Ioo (0 : ℝ) 1, (1 + R) * R ^ N - (1 - R) ^ 2 = 0 := by
  simpa only [one_mul] using existsUnique_root_bohrRogosinski_poly one_pos hN

/-- **Cited Theorem 1.5, Part 2 (`him-thm-1.5`, `him-e-1.7`, stray `+|b_n|` typo removed)**: for
`f` analytic and bounded by `1` on $\mathbb{D}$ and $N \ge 1$,
$|f(z)|^2 + \sum_{n=N}^\infty |a_n| |z|^n \le 1$ for $|z| \le R'_N$. -/
theorem cited_bohr_rogosinski_two {f : ℂ → ℂ} (hf : Complex.IsBoundedByOneOnDisc f)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    (hroot : (1 + R) * R ^ N - (1 - R) ^ 2 = 0) {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * ‖z‖ ^ (n + N) ≤ 1 := by
  set r : ℝ := ‖z‖; set a : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z; have hr1 : r < 1 := hzR.trans_lt hR.2
  have ha0 : 0 ≤ a := norm_nonneg (f 0); have ha1 : a ≤ 1 := hf.norm_apply_zero_le_one
  have h1 : ‖f z‖ ^ 2 ≤ ((r + a) / (1 + a * r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [r, a, mul_comm] using hf.norm_apply_le (mem_ball_zero_iff.mpr hr1)) 2
  have hφ : (1 + r) * r ^ N - (1 - r) ^ 2 ≤ 0 := by
    have h := (le_zero_iff_le_of_strictMonoOn_root (strictMonoOn_bohrRogosinski_poly one_pos N)
      hR (by simpa only [one_mul] using hroot) ⟨hr0, hr1⟩).mpr hzR
    linarith
  have hden1 : 0 < 1 + a * r := by positivity
  have hden2 : 0 < 1 - r := sub_pos.mpr hr1
  have hden3 : 0 < 1 + r := by linarith
  have hfrac1 : (1 - r) / (1 + r) ≤ (1 - r ^ 2) / (1 + a * r) ^ 2 := by
    rw [div_le_div_iff₀ hden3 (sq_pos_of_pos hden1)]
    have hsq : (1 + a * r) ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hr0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hden2.le]
  have hfrac2 : r ^ N / (1 - r) ≤ (1 - r) / (1 + r) := by rw [div_le_div_iff₀ hden2 hden3]; linarith
  have hdiff : 1 - (((r + a) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * r ^ N / (1 - r)) =
      (1 - a ^ 2) * ((1 - r ^ 2) / (1 + a * r) ^ 2 - r ^ N / (1 - r)) := by
    field_simp [hden1.ne', hden2.ne']; ring
  have hnn : 0 ≤ (1 - a ^ 2) * ((1 - r ^ 2) / (1 + a * r) ^ 2 - r ^ N / (1 - r)) :=
    mul_nonneg (by nlinarith) (by linarith)
  linarith [tsum_tail_norm_le hf hN hr0 hr1]

/-- **Sharpness of Cited Theorem 1.5, Part 2**: for every $r \in (R'_N, 1)$, some bounded analytic
function (`Complex.bohrExtremal a` as $a \to 1^-$) violates `(1.7)` at $|z| = r$. -/
theorem cited_bohr_rogosinski_two_sharp {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1)
    (hroot : (1 + R) * R ^ N - (1 - R) ^ 2 = 0) {r : ℝ} (hr : r ∈ Ioo R 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsBoundedByOneOnDisc f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + N)‖ * ‖z‖ ^ (n + N) := by
  have hr0 : 0 < r := hR.1.trans hr.1
  have hφ : 0 < (1 + r) * r ^ N - (1 - r) ^ 2 := by
    have h := pos_of_gt_root_of_strictMonoOn (strictMonoOn_bohrRogosinski_poly one_pos N)
      hR (by simpa only [one_mul] using hroot) hr.1 hr.2
    linarith
  have hlim_pos : 0 < r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r) ^ 2 := by
    rw [show r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r) ^ 2 =
      ((1 + r) * r ^ N - (1 - r) ^ 2) / ((1 - r) * (1 + r)) by
        field_simp [(sub_pos.mpr hr.2).ne', (by linarith : 1 + r ≠ 0)]; ring]
    exact div_pos hφ (mul_pos (sub_pos.mpr hr.2) (by linarith))
  have htend : Tendsto (fun a : ℝ ↦ a ^ (N - 1) * r ^ N / (1 - a * r) -
      (1 - r ^ 2) / (1 + a * r) ^ 2) (𝓝[<] 1)
      (𝓝 (r ^ N / (1 - r) - (1 - r ^ 2) / (1 + r) ^ 2)) := by
    have hcont : ContinuousAt
        (fun a : ℝ ↦ a ^ (N - 1) * r ^ N / (1 - a * r) - (1 - r ^ 2) / (1 + a * r) ^ 2) 1 :=
      (((continuousAt_id.pow (N - 1)).mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [hr.2])).sub
        (continuousAt_const.div
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
          (by positivity))
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  obtain ⟨a, ha_Ioo, ha_pos, hbd, hnr, hfn, hts⟩ :=
    exists_bohrExtremal_neg_of_tendsto_pos hN hr0 hr.2 hlim_pos htend
  refine ⟨Complex.bohrExtremal a, -(r : ℂ), hbd, hnr, ?_⟩
  rw [hfn, hts]
  have h1ar : 0 < 1 - a * r := by nlinarith [ha_Ioo.1, ha_Ioo.2, hr.2]
  have h1par : 0 < 1 + a * r := by nlinarith [ha_Ioo.1, hr0]
  have hdiff : ((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
      (1 - a ^ 2) * (a ^ (N - 1) * r ^ N / (1 - a * r) - (1 - r ^ 2) / (1 + a * r) ^ 2) := by
    field_simp [h1ar.ne', h1par.ne']; ring
  linarith [mul_pos (show 0 < 1 - a ^ 2 by nlinarith [ha_Ioo.1, ha_Ioo.2]) ha_pos]

private lemma diskMoebiusAdd_quad_sum_pos {a r : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (Complex.diskMoebiusAdd a) (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)) := by
  have hr0 : 0 < r := hr.1
  have hs : Summable fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero (Complex.diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
    simpa only [taylorCoeffAtZero_eq_taylorCoeffZero] using
      (Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
        ).summable_norm_taylorCoeffZero_add_sq_mul_pow ⟨hr0.le, hr.2⟩ 1
  have h0 : 0 < ‖Complex.taylorCoeffAtZero (Complex.diskMoebiusAdd a) 1‖ ^ 2 * r ^ 2 := by
    rw [taylorCoeffAtZero_eq_taylorCoeffZero,
      Complex.norm_taylorCoeffZero_diskMoebiusAdd_succ ⟨by linarith [ha.1], ha.2⟩ le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have h1a : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    positivity
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _))

/-- **Cited Theorem 4.1, Part 1 (`him-thm-4.1`, Ponnusamy–Vijayakumar–Wirths)**: for `f` analytic
and bounded by `1` on $\mathbb{D}$ and $0 \le r \le 1 / (2 + |a_0|)$,
$\sum_{n=0}^\infty |a_n| r^n + \left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right)
\sum_{n=1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem cited_refined_bohr_one {f : ℂ → ℂ} (hf : Complex.IsBoundedByOneOnDisc f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (2 + ‖Complex.taylorCoeffAtZero f 0‖)) :
    (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r ^ n) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := by simpa [a] using hf.norm_apply_zero_le_one
  have hr1 : r < 1 := hr.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hsplit : ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r ^ n =
      a + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r ^ (n + 1) := by
    rw [(Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
      (by rwa [abs_of_nonneg hr0])).tsum_eq_zero_add]; simp [a]
  have htail := (isDiskSchur_of_isBoundedByOneOnDisc hf).refined_bohr_tail_one_le ⟨hr0, hr1⟩
  simp_rw [← taylorCoeffAtZero_eq_taylorCoeffZero] at htail
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h2ar : (2 + a) * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + a by linarith)
    rwa [mul_one_div_cancel (by linarith)] at h
  have hdiff : 1 - (a + (1 - a ^ 2) * r / (1 - r)) =
      (1 - a) * (1 - (2 + a) * r) / (1 - r) := by field_simp [h1r.ne']; ring
  have hnn : 0 ≤ (1 - a) * (1 - (2 + a) * r) / (1 - r) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h2ar)) h1r.le
  rw [hsplit]; linarith

/-- **Sharpness of Cited Theorem 4.1, Part 1**: for every $a \in [0, 1)$, `Complex.diskMoebiusAdd a`
attains equality at $r = 1 / (2 + a)$, exceeds $1$ on $(1 / (2 + a), 1)$, and exceeds $1$ at
$r = 1 / (2 + a)$ for every $C > 1 / (1 + a)$. -/
theorem cited_refined_bohr_one_sharp {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    let f := Complex.diskMoebiusAdd a
    let r₀ : ℝ := 1 / (2 + a)
    Complex.IsBoundedByOneOnDisc f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      ((∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r₀ ^ n) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r₀ / (1 - r₀)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1))) = 1) ∧
      (∀ r ∈ Ioo r₀ 1, 1 < (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r ^ n) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))) ∧
      (∀ C : ℝ, 1 / (1 + a) < C → 1 < (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r₀ ^ n) +
        (C + r₀ / (1 - r₀)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1)))) := by
  intro f r₀
  have hbd := isBoundedByOneOnDisc_of_isDiskSchur
    (Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩)
  have ha0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    rw [taylorCoeffAtZero_eq_taylorCoeffZero, Complex.taylorCoeffZero_diskMoebiusAdd_zero,
      Complex.norm_of_nonneg ha.1]
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r ^ n) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
        1 + (1 - a) * ((2 + a) * r - 1) / (1 - r) := fun r hr ↦ by
    have hsplit : ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r ^ n =
        a + ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r ^ (n + 1) := by
      rw [(Complex.summable_norm_taylorCoeffAtZero_mul_pow hbd.differentiableOn
        (by rw [abs_of_nonneg hr.1]; exact hr.2)).tsum_eq_zero_add, pow_zero, mul_one, ha0]
    have htail := Complex.refined_bohr_tail_one_diskMoebiusAdd_eq ha hr
    simp_rw [← taylorCoeffAtZero_eq_taylorCoeffZero] at htail
    rw [hsplit, add_assoc, htail, ha0]; field_simp [(sub_pos.mpr hr.2).ne']; ring
  have hr₀_pos : 0 < r₀ := div_pos one_pos (by linarith [ha.1])
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; rw [div_lt_one (by linarith [ha.1])]; linarith [ha.1]
  have hr₀_cancel : (2 + a) * r₀ - 1 = 0 := by
    dsimp [r₀]; rw [mul_one_div_cancel (by linarith [ha.1]), sub_self]
  have heq : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ * r₀ ^ n) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r₀ / (1 - r₀)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1))) = 1 := by
    rw [heval r₀ ⟨hr₀_pos.le, hr₀_lt⟩, hr₀_cancel, mul_zero, zero_div, add_zero]
  refine ⟨hbd, ha0, heq, fun r hr ↦ ?_, fun C hC ↦ ?_⟩
  · rw [heval r ⟨(hr₀_pos.trans hr.1).le, hr.2⟩]
    have hnum : 0 < (2 + a) * r - 1 := by
      have h := mul_lt_mul_of_pos_left hr.1 (show 0 < 2 + a by linarith [ha.1]); linarith
    linarith [div_pos (mul_pos (sub_pos.mpr ha.2) hnum) (sub_pos.mpr hr.2)]
  · have hq := diskMoebiusAdd_quad_sum_pos ha ⟨hr₀_pos, hr₀_lt⟩
    rw [ha0] at heq
    linarith [mul_lt_mul_of_pos_right
      (show 1 / (1 + a) + r₀ / (1 - r₀) < C + r₀ / (1 - r₀) by linarith) hq]

/-- **Cited Theorem 4.1, Part 2 (`him-thm-4.1`, Ponnusamy–Vijayakumar–Wirths)**: for `f` analytic
and bounded by `1` on $\mathbb{D}$ and $0 \le r \le 1 / 2$,
$|a_0|^2 + \sum_{n=1}^\infty |a_n| r^n + \left(\frac{1}{1+|a_0|} + \frac{r}{1-r}\right)
\sum_{n=1}^\infty |a_n|^2 r^{2n} \le 1$. -/
theorem cited_refined_bohr_two {f : ℂ → ℂ} (hf : Complex.IsBoundedByOneOnDisc f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := by simpa [a] using hf.norm_apply_zero_le_one
  have hr1 : r < 1 := by linarith
  have htail := (isDiskSchur_of_isBoundedByOneOnDisc hf).refined_bohr_tail_one_le ⟨hr0, hr1⟩
  simp_rw [← taylorCoeffAtZero_eq_taylorCoeffZero] at htail
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : 1 - (a ^ 2 + (1 - a ^ 2) * r / (1 - r)) =
      (1 - a ^ 2) * (1 - 2 * r) / (1 - r) := by field_simp [h1r.ne']; ring
  have hnn : 0 ≤ (1 - a ^ 2) * (1 - 2 * r) / (1 - r) :=
    div_nonneg (mul_nonneg (by nlinarith) (by linarith)) h1r.le
  linarith

/-- **Sharpness of Cited Theorem 4.1, Part 2**: for every $a \in [0, 1)$, `Complex.diskMoebiusAdd a`
attains equality at $r = 1 / 2$, exceeds $1$ on $(1 / 2, 1)$, and exceeds $1$ at $r = 1 / 2$ for
every $C > 1 / (1 + a)$. -/
theorem cited_refined_bohr_two_sharp {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    let f := Complex.diskMoebiusAdd a
    let r₀ : ℝ := 1 / 2
    Complex.IsBoundedByOneOnDisc f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      (‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r₀ ^ (n + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r₀ / (1 - r₀)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1))) = 1) ∧
      (∀ r ∈ Ioo r₀ 1, 1 < ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r ^ (n + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))) ∧
      (∀ C : ℝ, 1 / (1 + a) < C → 1 < ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r₀ ^ (n + 1)) +
        (C + r₀ / (1 - r₀)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1)))) := by
  intro f r₀
  have hbd := isBoundedByOneOnDisc_of_isDiskSchur
    (Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩)
  have ha0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    rw [taylorCoeffAtZero_eq_taylorCoeffZero, Complex.taylorCoeffZero_diskMoebiusAdd_zero,
      Complex.norm_of_nonneg ha.1]
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r ^ (n + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
        1 + (1 - a ^ 2) * (2 * r - 1) / (1 - r) := fun r hr ↦ by
    have htail := Complex.refined_bohr_tail_one_diskMoebiusAdd_eq ha hr
    simp_rw [← taylorCoeffAtZero_eq_taylorCoeffZero] at htail
    rw [add_assoc, htail, ha0]; field_simp [(sub_pos.mpr hr.2).ne']; ring
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := by dsimp [r₀]; constructor <;> norm_num
  have heq : ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * r₀ ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r₀ / (1 - r₀)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * r₀ ^ (2 * (n + 1))) = 1 := by
    rw [heval r₀ ⟨hr₀_mem.1.le, hr₀_mem.2⟩]; dsimp [r₀]; norm_num
  refine ⟨hbd, ha0, heq, fun r hr ↦ ?_, fun C hC ↦ ?_⟩
  · rw [heval r ⟨(hr₀_mem.1.trans hr.1).le, hr.2⟩]
    linarith [div_pos (mul_pos (show 0 < 1 - a ^ 2 by nlinarith [ha.1, ha.2])
      (show 0 < 2 * r - 1 by dsimp [r₀] at hr; linarith [hr.1])) (sub_pos.mpr hr.2)]
  · have hq := diskMoebiusAdd_quad_sum_pos ha hr₀_mem
    rw [ha0] at heq ⊢
    linarith [mul_lt_mul_of_pos_right
      (show 1 / (1 + a) + r₀ / (1 - r₀) < C + r₀ / (1 - r₀) by linarith) hq]

end CitedAnalyticBohr

end Papers.arxiv_2012_06829
