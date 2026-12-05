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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bohr–Rogosinski Radii for $\mathcal{P}_{\mathcal{H}}^0(\alpha)$

This module formalizes Section 2 (Theorems 2.1, 2.4, 2.7, and 2.28) of Ahamed–Allu–Halder on
sharp Bohr–Rogosinski inequalities for the close-to-convex harmonic mapping class
$\mathcal{P}_{\mathcal{H}}^0(\alpha)$ ($0 \le \alpha < 1$), together with formal counterexamples
and repaired sharp formulations for the two statement discrepancies in Theorems 2.4 and 2.28.

## Main declarations

* **Theorem 2.1 (`th-2.1`)**: `bohrRogosinskiEq1`, `existsUnique_root_bohrRogosinskiEq1`,
  `theorem_2_1`, `theorem_2_1_sharp`.
* **Theorem 2.4 (`th-2.4`, repaired & errata)**: `bohrRogosinskiEq2`,
  `existsUnique_root_bohrRogosinskiEq2`, `theorem_2_4`, `theorem_2_4_sharp`,
  `bohrRogosinskiEq2Printed`, `existsUnique_root_bohrRogosinskiEq2Printed`,
  `theorem_2_4_printed_root_lt`.
* **Theorem 2.7 (`th-2.7`)**: `bohrRogosinskiEq3`, `existsUnique_root_bohrRogosinskiEq3`,
  `theorem_2_7`, `theorem_2_7_sharp`.
* **Theorem 2.28 (`th-2.28`, errata & repaired)**: `bohrRogosinskiEq4Printed`,
  `existsUnique_root_bohrRogosinskiEq4Printed`, `theorem_2_28_printed_false`,
  `bohrRogosinskiEq4`, `existsUnique_root_bohrRogosinskiEq4`, `theorem_2_28`, `theorem_2_28_real`,
  `theorem_2_28_sharp`.

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`, Section 2 & Section 6).

* `th-2.1` (`e-2.2`, `e-2.3`, `H_1`), `th-2.4` (`e-2.5`, `e-2.6`, `H_2`),
  `th-2.7` (`e-2.8`, `e-2.9`, `H_3`), `th-2.28` (`e-2.29`, `e-2.30`, `e-6.16`).

## Formalization Notes

1. **Theorem 2.4 (`e-2.6`)**: Printed Eq. `(2.6)` starts the finite sum at $n = 2$, omitting the
   $n = 1$ term $r$ present in $H_2(r)$ and Table 2. Its root is strictly smaller than the sharp
   root `r₀` (`theorem_2_4_printed_root_lt`) and is not best possible.
2. **Theorem 2.28 (`e-2.29`, `e-2.30`)**: Eq. `(6.16)` replaced $|h(r)|^p$ by $r^p$, making
   Eq. `(2.29)` fail strictly for $f_\alpha$ at the printed root (`theorem_2_28_printed_false`).
   Replacing $r^p$ by $(r - 2(1 - \alpha)(r + \ln(1 - r)))^p$ (`bohrRogosinskiEq4`) restores a
   valid and sharp theorem (`theorem_2_28`, `theorem_2_28_real`, `theorem_2_28_sharp`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2012_06829

/-! ### Shared Logarithmic Tail, Growth-Profile, and Root-Existence Helpers -/

section Helpers

private noncomputable def taylorTail (N : ℕ) (r : ℝ) : ℝ :=
  -(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))

private noncomputable def growthUpper (α r : ℝ) : ℝ :=
  r - 2 * (1 - α) * (r + Real.log (1 - r))

private lemma log_two_sub_two_mul {r : ℝ} (hr : r < 1) :
    Real.log (2 - 2 * r) = Real.log 2 + Real.log (1 - r) := by
  rw [show (2 : ℝ) - 2 * r = 2 * (1 - r) by ring,
    Real.log_mul two_ne_zero (sub_pos.mpr hr).ne']

private lemma sum_Ico_one_two (r : ℝ) :
    ∑ k ∈ Finset.Ico (1 : ℕ) 2, r ^ k / (k : ℝ) = r := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Ico_succ_top (le_refl 1)]; simp

private lemma sum_Ico_one_eq_add_Ico_two (r : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ) = r + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ) := by
  rw [← Finset.sum_Ico_consecutive (f := fun k : ℕ ↦ r ^ k / (k : ℝ)) (by omega : 1 ≤ 2) hN,
    sum_Ico_one_two]

private lemma taylorTail_two (r : ℝ) : taylorTail 2 r = -(r + Real.log (1 - r)) := by
  rw [taylorTail, sum_Ico_one_two]; ring

private lemma taylorTail_zero (N : ℕ) : taylorTail N 0 = 0 := by
  rw [taylorTail, sub_zero, Real.log_one, zero_add, neg_eq_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
  simp [zero_pow hk0]

private lemma taylorTail_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ taylorTail N r := by
  rw [taylorTail, ← (hasSum_pow_div_add_N (r := r) (by rwa [abs_of_nonneg hr0]) hN).tsum_eq]
  exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hr0 _) (by positivity)

private lemma taylorTail_strictMonoOn {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (taylorTail N) (Ico 0 1) := by
  rintro r₁ ⟨hr₁0, hr₁1⟩ r₂ ⟨hr₂0, hr₂1⟩ hlt
  have hs₁ := hasSum_pow_div_add_N (r := r₁) (by rwa [abs_of_nonneg hr₁0]) hN
  have hs₂ := hasSum_pow_div_add_N (r := r₂) (by rwa [abs_of_nonneg hr₂0]) hN
  rw [taylorTail, taylorTail, ← hs₁.tsum_eq, ← hs₂.tsum_eq]
  refine hs₁.summable.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hs₂.summable
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁0 hlt.le _) (by positivity)
  · exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hr₁0 (by omega)) (by positivity)

private lemma taylorTail_tendsto_atTop (N : ℕ) :
    Tendsto (taylorTail N) (𝓝[<] 1) atTop := by
  have hlow : Tendsto (fun r : ℝ ↦ -Real.log (1 - r) - ((Finset.Ico 1 N).card : ℝ))
      (𝓝[<] 1) atTop := by
    simpa [sub_eq_add_neg] using tendsto_neg_log_one_sub_atTop.atTop_add
      (tendsto_const_nhds (x := -((Finset.Ico 1 N).card : ℝ)))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hsum_le : ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ) ≤ ((Finset.Ico 1 N).card : ℝ) := by
    calc ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ)
        ≤ ∑ _k ∈ Finset.Ico 1 N, (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          exact (div_le_one (by linarith)).mpr ((pow_le_one₀ hr.1.le hr.2.le).trans hk1)
      _ = ((Finset.Ico 1 N).card : ℝ) := by simp
  rw [taylorTail]; linarith

private lemma taylorTail_continuousOn (N : ℕ) :
    ContinuousOn (taylorTail N) (Ico 0 1) := by
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).log fun _ hr ↦ (sub_pos.mpr hr.2).ne'
  have hpoly : Continuous fun r : ℝ ↦ ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ) := by fun_prop
  exact (hlog.add hpoly.continuousOn).neg

private lemma growthUpper_zero (α : ℝ) : growthUpper α 0 = 0 := by simp [growthUpper]

private lemma growthUpper_nonneg {α r : ℝ} (hα1 : α < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ growthUpper α r := by
  have ht := taylorTail_nonneg hr0 hr1 (N := 2) (by omega)
  rw [taylorTail_two] at ht; rw [growthUpper]; nlinarith

private lemma growthUpper_strictMonoOn {α : ℝ} (hα1 : α < 1) :
    StrictMonoOn (growthUpper α) (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  have ht := taylorTail_strictMonoOn (N := 2) (by omega) hr₁ hr₂ hlt
  rw [taylorTail_two, taylorTail_two] at ht; rw [growthUpper, growthUpper]; nlinarith

private lemma growthUpper_gt_self {α r : ℝ} (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    r < growthUpper α r := by
  have ht := taylorTail_strictMonoOn (N := 2) (by omega) ⟨le_rfl, zero_lt_one⟩ ⟨hr0.le, hr1⟩ hr0
  rw [taylorTail_zero, taylorTail_two] at ht; rw [growthUpper]; nlinarith

private lemma growthUpper_continuousOn (α : ℝ) :
    ContinuousOn (growthUpper α) (Ico 0 1) :=
  continuousOn_id.sub <| continuousOn_const.mul <| continuousOn_id.add
    ((continuousOn_const.sub continuousOn_id).log fun _ hr ↦ (sub_pos.mpr hr.2).ne')

private lemma growthUpper_tendsto_atTop {α : ℝ} (hα1 : α < 1) :
    Tendsto (growthUpper α) (𝓝[<] 1) atTop := by
  have htail := (taylorTail_tendsto_atTop 2).const_mul_atTop (by linarith : 0 < 2 * (1 - α))
  refine tendsto_atTop_mono' _ ?_ htail
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [taylorTail_two, growthUpper]; linarith [hr.1]

private lemma existsUnique_root_of_eq_sub_dist {α : ℝ} (hα0 : 0 ≤ α) {H f : ℝ → ℝ}
    (heq : ∀ r ∈ Ico (0 : ℝ) 1, H r = f r - distLowerBound α)
    (hcont : ContinuousOn f (Ico 0 1)) (hmono : StrictMonoOn f (Ico 0 1))
    (h0 : f 0 = 0) (htop : Tendsto f (𝓝[<] 1) atTop) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, H r₀ = 0 := by
  have hH_mono : StrictMonoOn H (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [heq r₁ hr₁, heq r₂ hr₂]; linarith [hmono hr₁ hr₂ hlt]
  refine existsUnique_root_Ioo_of_continuousOn_strictMono
    ((hcont.sub continuousOn_const).congr fun r hr ↦ heq r hr) hH_mono ?_ ?_
  · rw [heq 0 ⟨le_rfl, zero_lt_one⟩, h0, zero_sub]; linarith [distLowerBound_pos hα0]
  · refine tendsto_atTop_mono' _ ?_
      (htop.atTop_add (tendsto_const_nhds (x := -distLowerBound α)))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [heq r ⟨hr.1.le, hr.2⟩]; linarith

private lemma tsum_coeff_bound_le {α : ℝ} (c : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hc0 : ∀ n, 0 ≤ c n) (hcle : ∀ n, c n ≤ 2 * (1 - α) / ((n + N : ℕ) : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, c n * r ^ (n + N) ≤ 2 * (1 - α) * taylorTail N r := by
  have hs_dom : HasSum
      (fun n : ℕ ↦ 2 * (1 - α) * (r ^ (n + N) / ((n + N : ℕ) : ℝ)))
      (2 * (1 - α) * taylorTail N r) :=
    ((hasSum_pow_div_add_N (r := r) (by rwa [abs_of_nonneg hr0])
      (by omega : 1 ≤ N)).mul_left (2 * (1 - α))).congr_fun fun n ↦ by push_cast; rfl
  have hterm : ∀ n : ℕ, c n * r ^ (n + N) ≤
      2 * (1 - α) * (r ^ (n + N) / ((n + N : ℕ) : ℝ)) := fun n ↦
    (mul_le_mul_of_nonneg_right (hcle n) (pow_nonneg hr0 _)).trans_eq (by ring)
  have hs_lhs : Summable fun n : ℕ ↦ c n * r ^ (n + N) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 n) (pow_nonneg hr0 _)) hterm hs_dom.summable
  exact (hs_lhs.tsum_le_tsum hterm hs_dom.summable).trans_eq hs_dom.tsum_eq

private lemma tsum_add_coeffs_le {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + N)‖ +
        ‖Complex.taylorCoeffAtZero g (n + N)‖) * ‖z‖ ^ (n + N) ≤
      2 * (1 - α) * taylorTail N ‖z‖ :=
  tsum_coeff_bound_le _ hN (fun _ ↦ by positivity)
    (fun n ↦ hf.norm_taylorCoeff_add_le (n := n + N) (by omega))
    (norm_nonneg z) (mem_ball_zero_iff.mp hz)

private lemma tsum_h_coeffs_le {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + N)‖ * ‖z‖ ^ (n + N) ≤
      2 * (1 - α) * taylorTail N ‖z‖ :=
  tsum_coeff_bound_le _ hN (fun _ ↦ norm_nonneg _)
    (fun n ↦ hf.norm_taylorCoeff_h_le (n := n + N) (by omega))
    (norm_nonneg z) (mem_ball_zero_iff.mp hz)

private lemma tsum_h_coeffs_extremalAnalytic {α r : ℝ} (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ * r ^ (n + N) =
      2 * (1 - α) * taylorTail N r := by
  rw [taylorTail]
  refine (((hasSum_pow_div_add_N (r := r) (by rwa [abs_of_nonneg hr0])
    (by omega : 1 ≤ N)).mul_left (2 * (1 - α))).congr_fun fun n ↦ ?_).tsum_eq
  rw [norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 (n := n + N) (by omega)]
  push_cast; ring

private lemma tsum_add_coeffs_extremalAnalytic {α r : ℝ} (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * r ^ (n + N) =
      2 * (1 - α) * taylorTail N r := by
  have hzero : ∀ n : ℕ, Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N) = 0 := fun n ↦ by
    change Complex.taylorCoeffAtZero (fun _ : ℂ ↦ (0 : ℂ)) (n + N) = 0
    simp [Complex.taylorCoeffAtZero_const]
  simp_rw [hzero, norm_zero, add_zero]
  exact tsum_h_coeffs_extremalAnalytic hα1 hr0 hr1 hN

end Helpers

/-! ### Theorem 2.1: First Bohr–Rogosinski Radius -/

section Theorem2_1

/-- Root function $H_1(r)$ for Theorem 2.1 (Eq. `(2.3)`):
$r - 1 - 2(1 - \alpha)\bigl(r - 1 + \ln(2(1 - r)^2) + \sum_{k=1}^{N-1} r^k / k\bigr)$. -/
noncomputable def bohrRogosinskiEq1 (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) *
    (r - 1 + Real.log (2 * (1 - r) ^ 2) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))

/-- Definitional expansion of `bohrRogosinskiEq1`. -/
theorem bohrRogosinskiEq1_def (α : ℝ) (N : ℕ) (r : ℝ) :
    bohrRogosinskiEq1 α N r =
      r - 1 - 2 * (1 - α) *
        (r - 1 + Real.log (2 * (1 - r) ^ 2) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ)) := by rfl

private lemma bohrRogosinskiEq1_eq {α r : ℝ} (hr1 : r < 1) (N : ℕ) :
    bohrRogosinskiEq1 α N r =
      growthUpper α r + 2 * (1 - α) * taylorTail N r - distLowerBound α := by
  have hlog : Real.log (2 * (1 - r) ^ 2) = Real.log 2 + 2 * Real.log (1 - r) := by
    rw [Real.log_mul two_ne_zero (pow_ne_zero 2 (sub_pos.mpr hr1).ne'), Real.log_pow]
    push_cast; ring
  rw [bohrRogosinskiEq1_def, hlog, growthUpper, taylorTail, distLowerBound_def]; ring

private lemma bohrRogosinskiEq1_strictMonoOn {α : ℝ} (hα1 : α < 1) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (bohrRogosinskiEq1 α N) (Ico 0 1) := fun _ hr₁ _ hr₂ hlt ↦ by
  rw [bohrRogosinskiEq1_eq hr₁.2, bohrRogosinskiEq1_eq hr₂.2]
  have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
  have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
  nlinarith

/-- Unique root $r_N(\alpha) \in (0, 1)$ of Eq. `(2.3)` for `0 ≤ α < 1` and `2 ≤ N`. -/
theorem existsUnique_root_bohrRogosinskiEq1 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq1 α N r₀ = 0 := by
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ growthUpper α r + 2 * (1 - α) * taylorTail N r)
    (fun r hr ↦ bohrRogosinskiEq1_eq hr.2 N)
    ((growthUpper_continuousOn α).add (continuousOn_const.mul (taylorTail_continuousOn N)))
    (fun _ hr₁ _ hr₂ hlt ↦ by
      have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
      have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
      nlinarith)
    (by simp [growthUpper_zero, taylorTail_zero]) ?_
  refine tendsto_atTop_mono' _ ?_ (growthUpper_tendsto_atTop hα1)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have ht := taylorTail_nonneg hr.1.le hr.2 (N := N) (by omega); nlinarith

/-- **Theorem 2.1 (Eq. `(2.2)`)**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, $N \ge 2$, and $z \in \mathbb{D}$
with $|z| \le r_N(\alpha)$,
$|f(z)| + \sum_{n=N}^\infty (|a_n| + |b_n|)|z|^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_1 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq1 α N r₀ = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r₀) :
    ‖harmonicMap h g z‖ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + N)‖ +
        ‖Complex.taylorCoeffAtZero g (n + N)‖) * ‖z‖ ^ (n + N) ≤ boundaryDist h g := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hH_le : bohrRogosinskiEq1 α N ‖z‖ ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root (bohrRogosinskiEq1_strictMonoOn hf.alpha_lt_one hN)
      hr₀ hroot ⟨norm_nonneg z, hz1⟩).mpr hzr
  have h1 : ‖harmonicMap h g z‖ ≤ growthUpper α ‖z‖ := hf.norm_harmonicMap_le hz
  rw [bohrRogosinskiEq1_eq hz1] at hH_le
  linarith [tsum_add_coeffs_le hf hN hz, hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.1**: equality holds in Eq. `(2.2)` for $f_\alpha$ at $z = r_N(\alpha)$,
and the inequality fails strictly for $f_\alpha$ at every $r \in (r_N(\alpha), 1)$. -/
theorem theorem_2_1_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq1 α N r₀ = 0) :
    (‖harmonicMap (extremalAnalytic α) 0 (r₀ : ℂ)‖ +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r₀ : ℂ)‖ ^ (n + N) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1, boundaryDist (extremalAnalytic α) 0 <
      ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r : ℂ)‖ ^ (n + N) := by
  have heval : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ +
          ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r : ℂ)‖ ^ (n + N) =
        bohrRogosinskiEq1 α N r + boundaryDist (extremalAnalytic α) 0 := fun r hr0 hr1 ↦ by
    rw [harmonicMap_zero_right, Complex.norm_of_nonneg hr0,
      norm_extremalAnalytic_ofReal hα1 hr0 hr1, tsum_add_coeffs_extremalAnalytic hα1 hr0 hr1 hN,
      boundaryDist_extremalAnalytic hα0 hα1, bohrRogosinskiEq1_eq hr1, growthUpper]; ring
  refine ⟨by rw [heval r₀ hr₀.1.le hr₀.2, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r (hr₀.1.trans hr.1).le hr.2]
  linarith [pos_of_gt_root_of_strictMonoOn
    (bohrRogosinskiEq1_strictMonoOn hα1 hN) hr₀ hroot hr.1 hr.2]

end Theorem2_1

/-! ### Theorem 2.4: Squared Modulus Bohr–Rogosinski Radius and Printed Errata -/

section Theorem2_4

/-- Repaired root function $H_2(r)$ for Theorem 2.4 (proof line 821, matching Table 2):
$(r - 2(1 - \alpha)(r + \ln(1 - r)))^2 - 2(1 - \alpha)(\ln(2 - 2r) - 1 + \sum_{k=1}^{N-1} r^k / k)
- 1$. -/
noncomputable def bohrRogosinskiEq2 (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ 2 -
    2 * (1 - α) * (Real.log (2 - 2 * r) - 1 + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ)) - 1

/-- Definitional expansion of `bohrRogosinskiEq2`. -/
theorem bohrRogosinskiEq2_def (α : ℝ) (N : ℕ) (r : ℝ) :
    bohrRogosinskiEq2 α N r =
      (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ 2 -
        2 * (1 - α) * (Real.log (2 - 2 * r) - 1 + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ)) -
        1 := by rfl

private lemma bohrRogosinskiEq2_eq {α r : ℝ} (hr1 : r < 1) (N : ℕ) :
    bohrRogosinskiEq2 α N r =
      growthUpper α r ^ 2 + 2 * (1 - α) * taylorTail N r - distLowerBound α := by
  rw [bohrRogosinskiEq2_def, log_two_sub_two_mul hr1, growthUpper, taylorTail, distLowerBound_def]
  ring

private lemma bohrRogosinskiEq2_strictMonoOn {α : ℝ} (hα1 : α < 1) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (bohrRogosinskiEq2 α N) (Ico 0 1) := fun _ hr₁ _ hr₂ hlt ↦ by
  rw [bohrRogosinskiEq2_eq hr₁.2, bohrRogosinskiEq2_eq hr₂.2]
  have hnn := growthUpper_nonneg hα1 hr₁.1 hr₁.2
  have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
  have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
  nlinarith

/-- Unique root $r_N(\alpha) \in (0, 1)$ of the repaired Theorem 2.4 equation $H_2(r) = 0$
for `0 ≤ α < 1` and `2 ≤ N`. -/
theorem existsUnique_root_bohrRogosinskiEq2 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq2 α N r₀ = 0 := by
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ growthUpper α r ^ 2 + 2 * (1 - α) * taylorTail N r)
    (fun r hr ↦ bohrRogosinskiEq2_eq hr.2 N)
    (((growthUpper_continuousOn α).pow 2).add (continuousOn_const.mul (taylorTail_continuousOn N)))
    (fun _ hr₁ _ hr₂ hlt ↦ by
      have hnn := growthUpper_nonneg hα1 hr₁.1 hr₁.2
      have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
      have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
      nlinarith)
    (by simp [growthUpper_zero, taylorTail_zero]) ?_
  refine tendsto_atTop_mono' _ ?_
    ((taylorTail_tendsto_atTop N).const_mul_atTop (by linarith : 0 < 2 * (1 - α)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
  nlinarith [sq_nonneg (growthUpper α r)]

/-- **Theorem 2.4 (repaired Eq. `(2.5)`)**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, $N \ge 2$, and $z \in \mathbb{D}$
with $|z| \le r_N(\alpha)$ (the unique root of `bohrRogosinskiEq2 α N`),
$|f(z)|^2 + \sum_{n=N}^\infty |a_n| |z|^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_4 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq2 α N r₀ = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r₀) :
    ‖harmonicMap h g z‖ ^ 2 +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + N)‖ * ‖z‖ ^ (n + N) ≤
      boundaryDist h g := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hH_le : bohrRogosinskiEq2 α N ‖z‖ ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root (bohrRogosinskiEq2_strictMonoOn hf.alpha_lt_one hN)
      hr₀ hroot ⟨norm_nonneg z, hz1⟩).mpr hzr
  have h1 : ‖harmonicMap h g z‖ ^ 2 ≤ growthUpper α ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_harmonicMap_le hz) 2
  have h2 := tsum_h_coeffs_le hf hN hz
  have h3 := hf.distLowerBound_le_boundaryDist
  rw [bohrRogosinskiEq2_eq hz1] at hH_le; linarith

/-- **Sharpness of repaired Theorem 2.4**: equality holds in Eq. `(2.5)` for $f_\alpha$ at
$z = r_N(\alpha)$, and the inequality fails strictly for $f_\alpha$ at every
$r \in (r_N(\alpha), 1)$. -/
theorem theorem_2_4_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq2 α N r₀ = 0) :
    (‖harmonicMap (extremalAnalytic α) 0 (r₀ : ℂ)‖ ^ 2 +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
          ‖(r₀ : ℂ)‖ ^ (n + N) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1,
      boundaryDist (extremalAnalytic α) 0 <
        ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r : ℂ)‖ ^ (n + N) := by
  have heval : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r : ℂ)‖ ^ (n + N) =
        bohrRogosinskiEq2 α N r + boundaryDist (extremalAnalytic α) 0 := fun r hr0 hr1 ↦ by
    rw [harmonicMap_zero_right, Complex.norm_of_nonneg hr0,
      norm_extremalAnalytic_ofReal hα1 hr0 hr1, tsum_h_coeffs_extremalAnalytic hα1 hr0 hr1 hN,
      boundaryDist_extremalAnalytic hα0 hα1, bohrRogosinskiEq2_eq hr1, growthUpper]; ring
  refine ⟨by rw [heval r₀ hr₀.1.le hr₀.2, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r (hr₀.1.trans hr.1).le hr.2]
  linarith [pos_of_gt_root_of_strictMonoOn
    (bohrRogosinskiEq2_strictMonoOn hα1 hN) hr₀ hroot hr.1 hr.2]

/-- Printed root function from Eq. `(2.6)` of Theorem 2.4, where the finite sum starts at $k = 2$
instead of $k = 1$, omitting the linear term $r$. -/
noncomputable def bohrRogosinskiEq2Printed (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ 2 -
    2 * (1 - α) * (Real.log (2 - 2 * r) - 1 + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ)) - 1

/-- Definitional expansion of `bohrRogosinskiEq2Printed`. -/
theorem bohrRogosinskiEq2Printed_def (α : ℝ) (N : ℕ) (r : ℝ) :
    bohrRogosinskiEq2Printed α N r =
      (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ 2 -
        2 * (1 - α) * (Real.log (2 - 2 * r) - 1 + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ)) -
        1 := by rfl

private lemma bohrRogosinskiEq2Printed_eq (α : ℝ) {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    bohrRogosinskiEq2Printed α N r = bohrRogosinskiEq2 α N r + 2 * (1 - α) * r := by
  rw [bohrRogosinskiEq2Printed_def, bohrRogosinskiEq2_def, sum_Ico_one_eq_add_Ico_two r hN]; ring

/-- Unique root $r_{\mathrm{printed}} \in (0, 1)$ of the printed Eq. `(2.6)` for `0 ≤ α < 1` and
`2 ≤ N`. -/
theorem existsUnique_root_bohrRogosinskiEq2Printed {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq2Printed α N r₀ = 0 := by
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ growthUpper α r ^ 2 + 2 * (1 - α) * taylorTail N r + 2 * (1 - α) * r)
    (fun r hr ↦ by rw [bohrRogosinskiEq2Printed_eq α hN, bohrRogosinskiEq2_eq hr.2]; ring)
    ((((growthUpper_continuousOn α).pow 2).add
      (continuousOn_const.mul (taylorTail_continuousOn N))).add
      (continuousOn_const.mul continuousOn_id))
    (fun _ hr₁ _ hr₂ hlt ↦ by
      have hnn := growthUpper_nonneg hα1 hr₁.1 hr₁.2
      have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
      have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
      nlinarith)
    (by simp [growthUpper_zero, taylorTail_zero]) ?_
  refine tendsto_atTop_mono' _ ?_
    ((taylorTail_tendsto_atTop N).const_mul_atTop (by linarith : 0 < 2 * (1 - α)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  nlinarith [sq_nonneg (growthUpper α r), hr.1]

/-- **Errata #1 for Theorem 2.4 (`e-2.6`)**: for every `0 ≤ α < 1` and `2 ≤ N`, the printed root
`r_printed` of Eq. `(2.6)` is strictly smaller than the true sharp root `r₀` of
`bohrRogosinskiEq2 α N`; inequality `(2.5)` is strict at `r_printed` even for the extremal map
$f_\alpha$, and holds for all $f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ up to the strictly
larger radius `r₀`, so `r_printed` is not best possible. -/
theorem theorem_2_4_printed_root_lt {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) {r_printed r₀ : ℝ}
    (hrp : r_printed ∈ Ioo (0 : ℝ) 1) (hroot_p : bohrRogosinskiEq2Printed α N r_printed = 0)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrRogosinskiEq2 α N r₀ = 0) :
    r_printed < r₀ ∧
      (‖harmonicMap (extremalAnalytic α) 0 (r_printed : ℂ)‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r_printed : ℂ)‖ ^ (n + N) <
        boundaryDist (extremalAnalytic α) 0) ∧
      ∀ (h g : ℂ → ℂ), IsInClassPH0 α h g → ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ r₀ →
        ‖harmonicMap h g z‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + N)‖ * ‖z‖ ^ (n + N) ≤
            boundaryDist h g := by
  have hneg : bohrRogosinskiEq2 α N r_printed < 0 := by
    have hrel := bohrRogosinskiEq2Printed_eq α hN r_printed; nlinarith [hrp.1]
  have hlt : r_printed < r₀ := by
    by_contra hge; push Not at hge
    have hle := (bohrRogosinskiEq2_strictMonoOn hα1 hN).monotoneOn
      ⟨hr₀.1.le, hr₀.2⟩ ⟨hrp.1.le, hrp.2⟩ hge
    linarith
  have hstrict :
      ‖harmonicMap (extremalAnalytic α) 0 (r_printed : ℂ)‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r_printed : ℂ)‖ ^ (n + N) <
        boundaryDist (extremalAnalytic α) 0 := by
    rw [harmonicMap_zero_right, Complex.norm_of_nonneg hrp.1.le,
      norm_extremalAnalytic_ofReal hα1 hrp.1.le hrp.2,
      tsum_h_coeffs_extremalAnalytic hα1 hrp.1.le hrp.2 hN,
      boundaryDist_extremalAnalytic hα0 hα1]
    rw [bohrRogosinskiEq2_eq hrp.2, growthUpper] at hneg; linarith
  exact ⟨hlt, hstrict, fun h g hf z hz hzr ↦ theorem_2_4 hf hN hr₀ hroot hz hzr⟩

end Theorem2_4

/-! ### Theorem 2.7: Power-Argument Bohr–Rogosinski Radius -/

section Theorem2_7

/-- Root function $H_3(r)$ for Theorem 2.7 (Eq. `(2.9)`):
$r^m - 1 - 2(1 - \alpha)\bigl(r^m - 1 + \ln((1 - r^m)(2 - 2r)) +
\sum_{k=1}^{N-1} r^k / k\bigr)$. -/
noncomputable def bohrRogosinskiEq3 (α : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  r ^ m - 1 - 2 * (1 - α) *
    (r ^ m - 1 + Real.log ((1 - r ^ m) * (2 - 2 * r)) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))

/-- Definitional expansion of `bohrRogosinskiEq3`. -/
theorem bohrRogosinskiEq3_def (α : ℝ) (m N : ℕ) (r : ℝ) :
    bohrRogosinskiEq3 α m N r =
      r ^ m - 1 - 2 * (1 - α) *
        (r ^ m - 1 + Real.log ((1 - r ^ m) * (2 - 2 * r)) +
          ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ)) := by rfl

private lemma bohrRogosinskiEq3_eq {α r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    bohrRogosinskiEq3 α m N r =
      growthUpper α (r ^ m) + 2 * (1 - α) * taylorTail N r - distLowerBound α := by
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hlog : Real.log ((1 - r ^ m) * (2 - 2 * r)) =
      Real.log (1 - r ^ m) + Real.log 2 + Real.log (1 - r) := by
    rw [Real.log_mul (sub_pos.mpr hrm1).ne' (by linarith), log_two_sub_two_mul hr1]; ring
  rw [bohrRogosinskiEq3_def, hlog, growthUpper, taylorTail, distLowerBound_def]; ring

private lemma bohrRogosinskiEq3_strictMonoOn {α : ℝ} (hα1 : α < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    StrictMonoOn (bohrRogosinskiEq3 α m N) (Ico 0 1) := fun _ hr₁ _ hr₂ hlt ↦ by
  rw [bohrRogosinskiEq3_eq hr₁.1 hr₁.2 hm, bohrRogosinskiEq3_eq hr₂.1 hr₂.2 hm]
  have h1 := growthUpper_strictMonoOn hα1
    ⟨pow_nonneg hr₁.1 m, pow_lt_one₀ hr₁.1 hr₁.2 (by omega)⟩
    ⟨pow_nonneg hr₂.1 m, pow_lt_one₀ hr₂.1 hr₂.2 (by omega)⟩
    (pow_lt_pow_left₀ hlt hr₁.1 (by omega))
  have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
  nlinarith

/-- Unique root $r_{m,N}(\alpha) \in (0, 1)$ of Eq. `(2.9)` for `0 ≤ α < 1`, `1 ≤ m`, and
`2 ≤ N`. -/
theorem existsUnique_root_bohrRogosinskiEq3 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq3 α m N r₀ = 0 := by
  have hmaps : MapsTo (fun r : ℝ ↦ r ^ m) (Ico 0 1) (Ico 0 1) := fun r hr ↦
    ⟨pow_nonneg hr.1 m, pow_lt_one₀ hr.1 hr.2 (by omega)⟩
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ growthUpper α (r ^ m) + 2 * (1 - α) * taylorTail N r)
    (fun r hr ↦ bohrRogosinskiEq3_eq hr.1 hr.2 hm N)
    (((growthUpper_continuousOn α).comp (continuousOn_id.pow m) hmaps).add
      (continuousOn_const.mul (taylorTail_continuousOn N)))
    (fun _ hr₁ _ hr₂ hlt ↦ by
      have h1 := growthUpper_strictMonoOn hα1 (hmaps hr₁) (hmaps hr₂)
        (pow_lt_pow_left₀ hlt hr₁.1 (by omega))
      have h2 := taylorTail_strictMonoOn (N := N) (by omega) hr₁ hr₂ hlt
      nlinarith)
    (by simp [zero_pow (by omega : m ≠ 0), growthUpper_zero, taylorTail_zero]) ?_
  refine tendsto_atTop_mono' _ ?_
    ((taylorTail_tendsto_atTop N).const_mul_atTop (by linarith : 0 < 2 * (1 - α)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  linarith [growthUpper_nonneg hα1 (pow_nonneg hr.1.le m) (pow_lt_one₀ hr.1.le hr.2 (by omega))]

/-- **Theorem 2.7 (Eq. `(2.8)`)**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, $m \ge 1$, $N \ge 2$, and
$z \in \mathbb{D}$ with $|z| \le r_{m,N}(\alpha)$,
$|f(z^m)| + \sum_{n=N}^\infty |a_n| |z|^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_7 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq3 α m N r₀ = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r₀) :
    ‖harmonicMap h g (z ^ m)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + N)‖ * ‖z‖ ^ (n + N) ≤
      boundaryDist h g := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzm : z ^ m ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  have hH_le : bohrRogosinskiEq3 α m N ‖z‖ ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root (bohrRogosinskiEq3_strictMonoOn hf.alpha_lt_one hm hN)
      hr₀ hroot ⟨norm_nonneg z, hz1⟩).mpr hzr
  have h1 : ‖harmonicMap h g (z ^ m)‖ ≤ growthUpper α (‖z‖ ^ m) := by
    simpa [growthUpper, norm_pow] using hf.norm_harmonicMap_le hzm
  have h2 := tsum_h_coeffs_le hf hN hz
  have h3 := hf.distLowerBound_le_boundaryDist
  rw [bohrRogosinskiEq3_eq (norm_nonneg z) hz1 hm] at hH_le; linarith

/-- **Sharpness of Theorem 2.7**: equality holds in Eq. `(2.8)` for $f_\alpha$ at
$z = r_{m,N}(\alpha)$, and the inequality fails strictly for $f_\alpha$ at every
$r \in (r_{m,N}(\alpha), 1)$. -/
theorem theorem_2_7_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : bohrRogosinskiEq3 α m N r₀ = 0) :
    (‖harmonicMap (extremalAnalytic α) 0 ((r₀ : ℂ) ^ m)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
          ‖(r₀ : ℂ)‖ ^ (n + N) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1,
      boundaryDist (extremalAnalytic α) 0 <
        ‖harmonicMap (extremalAnalytic α) 0 ((r : ℂ) ^ m)‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r : ℂ)‖ ^ (n + N) := by
  have heval : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖harmonicMap (extremalAnalytic α) 0 ((r : ℂ) ^ m)‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ *
            ‖(r : ℂ)‖ ^ (n + N) =
        bohrRogosinskiEq3 α m N r + boundaryDist (extremalAnalytic α) 0 := fun r hr0 hr1 ↦ by
    rw [harmonicMap_zero_right, Complex.norm_of_nonneg hr0,
      show ((r : ℂ) ^ m) = ((r ^ m : ℝ) : ℂ) by push_cast; rfl,
      norm_extremalAnalytic_ofReal hα1 (pow_nonneg hr0 m) (pow_lt_one₀ hr0 hr1 (by omega)),
      tsum_h_coeffs_extremalAnalytic hα1 hr0 hr1 hN,
      boundaryDist_extremalAnalytic hα0 hα1, bohrRogosinskiEq3_eq hr0 hr1 hm, growthUpper]; ring
  refine ⟨by rw [heval r₀ hr₀.1.le hr₀.2, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r (hr₀.1.trans hr.1).le hr.2]
  linarith [pos_of_gt_root_of_strictMonoOn
    (bohrRogosinskiEq3_strictMonoOn hα1 hm hN) hr₀ hroot hr.1 hr.2]

end Theorem2_7

/-! ### Theorem 2.28: Power-Modulus Bohr–Rogosinski Radius and Printed Errata -/

section Theorem2_28

/-- Printed root function from Eq. `(2.30)` of Theorem 2.28:
$r^p + r - 1 - 2(1 - \alpha)(r - 1 + \ln(2 - 2r))$. -/
noncomputable def bohrRogosinskiEq4Printed (α p r : ℝ) : ℝ :=
  r ^ p + r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r))

/-- Definitional expansion of `bohrRogosinskiEq4Printed`. -/
theorem bohrRogosinskiEq4Printed_def (α p r : ℝ) :
    bohrRogosinskiEq4Printed α p r =
      r ^ p + r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) := by rfl

private lemma bohrRogosinskiEq4Printed_eq {α p r : ℝ} (hr1 : r < 1) :
    bohrRogosinskiEq4Printed α p r = r ^ p + growthUpper α r - distLowerBound α := by
  rw [bohrRogosinskiEq4Printed_def, log_two_sub_two_mul hr1, growthUpper, distLowerBound_def]; ring

/-- Unique root $r_p^{\mathrm{printed}}(\alpha) \in (0, 1)$ of the printed Eq. `(2.30)` for
`0 ≤ α < 1` and `0 < p`. -/
theorem existsUnique_root_bohrRogosinskiEq4Printed {α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp : 0 < p) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq4Printed α p r₀ = 0 := by
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ r ^ p + growthUpper α r) (fun r hr ↦ bohrRogosinskiEq4Printed_eq hr.2)
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le).add (growthUpper_continuousOn α))
    (fun _ hr₁ _ hr₂ hlt ↦
      add_lt_add (Real.rpow_lt_rpow hr₁.1 hlt hp) (growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt))
    (by simp [Real.zero_rpow hp.ne', growthUpper_zero]) ?_
  refine tendsto_atTop_mono' _ ?_ (growthUpper_tendsto_atTop hα1)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  linarith [Real.rpow_nonneg hr.1.le p]

/-- **Errata #2 for Theorem 2.28 (`e-2.29`, `e-2.30`)**: for every `0 ≤ α < 1`, `0 < p`, and
root `r₀ ∈ (0, 1)` of the printed equation `bohrRogosinskiEq4Printed α p r₀ = 0`, the printed
inequality `(2.29)` fails strictly for the extremal function $f_\alpha$ at $r = r_0$, because
$r_0 < |f_\alpha(r_0)| = r_0 - 2(1 - \alpha)(r_0 + \ln(1 - r_0))$. -/
theorem theorem_2_28_printed_false {α p r₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hp : 0 < p)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrRogosinskiEq4Printed α p r₀ = 0) :
    boundaryDist (extremalAnalytic α) 0 <
      r₀ + ‖extremalAnalytic α (r₀ : ℂ)‖ ^ p +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₀ ^ (n + 2) := by
  rw [norm_extremalAnalytic_ofReal hα1 hr₀.1.le hr₀.2,
    tsum_add_coeffs_extremalAnalytic hα1 hr₀.1.le hr₀.2 (N := 2) (by omega),
    taylorTail_two, boundaryDist_extremalAnalytic hα0 hα1]
  have hrpow := Real.rpow_lt_rpow hr₀.1.le (growthUpper_gt_self hα1 hr₀.1 hr₀.2) hp
  rw [bohrRogosinskiEq4Printed_eq hr₀.2] at hroot
  rw [growthUpper] at hroot hrpow; linarith

/-- Repaired root function for Theorem 2.28, replacing the erroneous $r^p$ in Eq. `(2.30)` by the
sharp growth upper bound $(r - 2(1 - \alpha)(r + \ln(1 - r)))^p$:
$(r - 2(1 - \alpha)(r + \ln(1 - r)))^p + r - 1 - 2(1 - \alpha)(r - 1 + \ln(2 - 2r))$. -/
noncomputable def bohrRogosinskiEq4 (α p r : ℝ) : ℝ :=
  (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ p + r - 1 -
    2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r))

/-- Definitional expansion of `bohrRogosinskiEq4`. -/
theorem bohrRogosinskiEq4_def (α p r : ℝ) :
    bohrRogosinskiEq4 α p r =
      (r - 2 * (1 - α) * (r + Real.log (1 - r))) ^ p + r - 1 -
        2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) := by rfl

private lemma bohrRogosinskiEq4_eq {α p r : ℝ} (hr1 : r < 1) :
    bohrRogosinskiEq4 α p r = growthUpper α r ^ p + growthUpper α r - distLowerBound α := by
  rw [bohrRogosinskiEq4_def, log_two_sub_two_mul hr1, growthUpper, distLowerBound_def]; ring

private lemma bohrRogosinskiEq4_strictMonoOn {α p : ℝ} (hα1 : α < 1) (hp : 0 < p) :
    StrictMonoOn (bohrRogosinskiEq4 α p) (Ico 0 1) := fun _ hr₁ _ hr₂ hlt ↦ by
  rw [bohrRogosinskiEq4_eq hr₁.2, bohrRogosinskiEq4_eq hr₂.2]
  have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
  linarith [Real.rpow_lt_rpow (growthUpper_nonneg hα1 hr₁.1 hr₁.2) h1 hp]

/-- Unique root $r_p(\alpha) \in (0, 1)$ of the repaired Theorem 2.28 equation
`bohrRogosinskiEq4 α p r = 0` for `0 ≤ α < 1` and `0 < p`. -/
theorem existsUnique_root_bohrRogosinskiEq4 {α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp : 0 < p) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrRogosinskiEq4 α p r₀ = 0 := by
  refine existsUnique_root_of_eq_sub_dist hα0
    (f := fun r ↦ growthUpper α r ^ p + growthUpper α r) (fun r hr ↦ bohrRogosinskiEq4_eq hr.2)
    (((growthUpper_continuousOn α).rpow_const fun _ _ ↦ Or.inr hp.le).add
      (growthUpper_continuousOn α))
    (fun _ hr₁ _ hr₂ hlt ↦ by
      have h1 := growthUpper_strictMonoOn hα1 hr₁ hr₂ hlt
      exact add_lt_add (Real.rpow_lt_rpow (growthUpper_nonneg hα1 hr₁.1 hr₁.2) h1 hp) h1)
    (by simp [growthUpper_zero, Real.zero_rpow hp.ne']) ?_
  refine tendsto_atTop_mono' _ ?_ (growthUpper_tendsto_atTop hα1)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  linarith [Real.rpow_nonneg (growthUpper_nonneg hα1 hr.1.le hr.2) p]

/-- **Repaired Theorem 2.28 (general complex argument)**: for
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, $p > 0$, and $z \in \mathbb{D}$
with $|z| \le r_p(\alpha)$ (the unique root of `bohrRogosinskiEq4 α p`),
$|z| + |h(z)|^p + \sum_{n=2}^\infty (|a_n| + |b_n|)|z|^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_28 {α p : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g) (hp : 0 < p)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrRogosinskiEq4 α p r₀ = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ r₀) :
    ‖z‖ + ‖h z‖ ^ p +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) * ‖z‖ ^ (n + 2) ≤
      boundaryDist h g := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hH_le : bohrRogosinskiEq4 α p ‖z‖ ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root (bohrRogosinskiEq4_strictMonoOn hf.alpha_lt_one hp)
      hr₀ hroot ⟨norm_nonneg z, hz1⟩).mpr hzr
  have h1 : ‖h z‖ ^ p ≤ growthUpper α ‖z‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg (h z)) (hf.norm_h_le hz) hp.le
  have h2 := tsum_add_coeffs_le hf (N := 2) (by omega) hz
  rw [taylorTail_two] at h2
  have h3 := hf.distLowerBound_le_boundaryDist
  rw [bohrRogosinskiEq4_eq hz1] at hH_le
  have hgu : ‖z‖ + 2 * (1 - α) * (-(‖z‖ + Real.log (1 - ‖z‖))) = growthUpper α ‖z‖ := by
    rw [growthUpper]; ring
  linarith

/-- **Repaired Theorem 2.28 (real radius $r \in [0, r_p(\alpha)]$, matching Eq. `(2.29)`)**:
$r + |h(r)|^p + \sum_{n=2}^\infty (|a_n| + |b_n|) r^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_28_real {α p : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g) (hp : 0 < p)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrRogosinskiEq4 α p r₀ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ r₀) :
    r + ‖h (r : ℂ)‖ ^ p +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) ≤
      boundaryDist h g := by
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr.trans_lt hr₀.2
  have hmain := theorem_2_28 hf hp hr₀ hroot hz (by rwa [Complex.norm_of_nonneg hr0])
  rwa [Complex.norm_of_nonneg hr0] at hmain

/-- **Sharpness of repaired Theorem 2.28**: equality holds for $f_\alpha$ at $r = r_p(\alpha)$,
and the inequality fails strictly for $f_\alpha$ at every $r \in (r_p(\alpha), 1)$. -/
theorem theorem_2_28_sharp {α p r₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hp : 0 < p)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrRogosinskiEq4 α p r₀ = 0) :
    (r₀ + ‖extremalAnalytic α (r₀ : ℂ)‖ ^ p +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₀ ^ (n + 2) =
      boundaryDist (extremalAnalytic α) 0) ∧
    ∀ r ∈ Ioo r₀ 1,
      boundaryDist (extremalAnalytic α) 0 <
        r + ‖extremalAnalytic α (r : ℂ)‖ ^ p +
          ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) := by
  have heval : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r + ‖extremalAnalytic α (r : ℂ)‖ ^ p +
          ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) =
        bohrRogosinskiEq4 α p r + boundaryDist (extremalAnalytic α) 0 := fun r hr0 hr1 ↦ by
    rw [norm_extremalAnalytic_ofReal hα1 hr0 hr1,
      tsum_add_coeffs_extremalAnalytic hα1 hr0 hr1 (N := 2) (by omega),
      taylorTail_two, boundaryDist_extremalAnalytic hα0 hα1, bohrRogosinskiEq4_eq hr1, growthUpper]
    ring
  refine ⟨by rw [heval r₀ hr₀.1.le hr₀.2, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r (hr₀.1.trans hr.1).le hr.2]
  linarith [pos_of_gt_root_of_strictMonoOn
    (bohrRogosinskiEq4_strictMonoOn hα1 hp) hr₀ hroot hr.1 hr.2]

end Theorem2_28

end Papers.arxiv_2012_06829
