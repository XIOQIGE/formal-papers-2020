module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07837.DistanceAndArea

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shared Thresholds, Radial Profiles, and Root-Existence Infrastructure

This module collects the shared analytic infrastructure used across Theorems 2.1, 2.4, 2.7,
3.4, 3.7, 4.1, and
4.5 of Ahamed–Allu–Halder (`arXiv:2012.07837v1`).

## Main declarations

* `Papers.arxiv_2012_07837.criticalMUpper`: threshold $\frac{1}{2(2\ln 2 - 1)}$.
* `Papers.arxiv_2012_07837.criticalMUnivalent`: univalence threshold $\frac{1}{2\ln 2}$.
* `Papers.arxiv_2012_07837.radialUpperFn`,
  `Papers.arxiv_2012_07837.norm_extremalFunction_ofReal`: majorant profile
  $A_M(r) = r + 2M(r + (1-r)\ln(1-r))$ and upper-bound sharpness on `extremalFunction M`.
* `Papers.arxiv_2012_07837.tailLogSumFn`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.tail_coeff_sum_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.tail_coeff_sum_le_of_mem_ball`,
  `Papers.arxiv_2012_07837.tsum_tail_extremalFunction`: tail profile $T_N(r)$, tail majorant
  bounds, and exact evaluation on `extremalFunction M`.
* `Papers.arxiv_2012_07837.exists_unique_root_Ioo`,
  `Papers.arxiv_2012_07837.sInf_root_eq_unique`: general IVT root existence, uniqueness, and
  `sInf` characterization on `(0, 1)`.

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
* Remark after , item (i) (lines 343–351, threshold $\frac{1}{2(2\ln 2 - 1)}$)
  and Ghosh–Vasudevarao univalence threshold $\frac{1}{2\ln 2}$: `criticalMUpper`,
  `criticalMUnivalent`, `criticalMUnivalent_lt_criticalMUpper`,
  `one_add_two_mul_one_sub_two_log_two_pos`, `one_add_two_mul_one_sub_two_log_two_le_zero`.
* Lemma 1.5 and  (lines 320–327, upper radial profile and
  upper-bound sharpness): `radialUpperFn`, `strictMonoOn_radialUpperFn`,
  `norm_extremalFunction_ofReal`.
*  (lines 564–566, tail majorant): `tailLogSumFn`, `hasSum_tailLogSumFn`,
  `IsInHarmonicClassP0.tail_coeff_sum_le`, `IsInHarmonicClassP0.tail_coeff_sum_le_of_mem_ball`,
  `tsum_tail_extremalFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

/-- The critical upper bound $M_{\mathrm{crit}} = \frac{1}{2(2\ln 2 - 1)}$ ensuring that
$1 + 2M(1 - 2\ln 2) > 0$. -/
noncomputable def criticalMUpper : ℝ :=
  1 / (2 * (2 * Real.log 2 - 1))

lemma criticalMUpper_def : criticalMUpper = 1 / (2 * (2 * Real.log 2 - 1)) := rfl

/-- The Ghosh–Vasudevarao univalence threshold $M_{\mathrm{univ}} = \frac{1}{2 \ln 2}$ up to
which every $f \in \mathcal{P}_{\mathcal{H}}^0(M)$ is univalent on $\mathbb{D}$ and
`extremalFunction M` attains $d(0, \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$. -/
noncomputable def criticalMUnivalent : ℝ :=
  1 / (2 * Real.log 2)

lemma criticalMUnivalent_def : criticalMUnivalent = 1 / (2 * Real.log 2) := rfl

private lemma two_mul_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  linarith [Real.log_two_gt_d9]

/-- Positivity of the critical threshold `criticalMUpper = 1 / (2 * (2 * Real.log 2 - 1))`. -/
lemma criticalMUpper_pos : 0 < criticalMUpper :=
  div_pos one_pos (mul_pos two_pos two_mul_log_two_sub_one_pos)

private lemma criticalMUnivalent_pos : 0 < criticalMUnivalent :=
  div_pos one_pos (mul_pos two_pos (Real.log_pos one_lt_two))

/-- Strict inequality `criticalMUnivalent < criticalMUpper` between the univalence threshold and
the boundary-distance positivity threshold. -/
lemma criticalMUnivalent_lt_criticalMUpper : criticalMUnivalent < criticalMUpper := by
  dsimp [criticalMUnivalent, criticalMUpper]
  rw [one_div, one_div]
  exact inv_strictAnti₀ (mul_pos two_pos two_mul_log_two_sub_one_pos)
    (by linarith [Real.log_two_lt_d9])

/-- Below `criticalMUpper`, the expression `1 + 2 * M * (1 - 2 * Real.log 2)` is strictly
positive. -/
lemma one_add_two_mul_one_sub_two_log_two_pos {M : ℝ} (hM_lt : M < criticalMUpper) :
    0 < 1 + 2 * M * (1 - 2 * Real.log 2) := by
  have h1 : M * (2 * (2 * Real.log 2 - 1)) < 1 :=
    (lt_div_iff₀ (mul_pos two_pos two_mul_log_two_sub_one_pos)).mp hM_lt
  linarith

/-- For `criticalMUpper ≤ M`, the expression `1 + 2 * M * (1 - 2 * Real.log 2)` is
nonpositive. -/
lemma one_add_two_mul_one_sub_two_log_two_le_zero {M : ℝ} (hM_ge : criticalMUpper ≤ M) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ 0 := by
  have h1 : 1 ≤ M * (2 * (2 * Real.log 2 - 1)) :=
    (div_le_iff₀ (mul_pos two_pos two_mul_log_two_sub_one_pos)).mp hM_ge
  linarith

/-- Majorant radial profile $A_M(r) = r + 2 M (r + (1 - r)\ln(1 - r))$ for $r \in [0, 1)$. -/
noncomputable def radialUpperFn (M r : ℝ) : ℝ :=
  r + 2 * M * (r + (1 - r) * Real.log (1 - r))

lemma radialUpperFn_def (M r : ℝ) :
    radialUpperFn M r = r + 2 * M * (r + (1 - r) * Real.log (1 - r)) := rfl

/-- The radial majorant profile `radialUpperFn M` vanishes at `r = 0`. -/
lemma radialUpperFn_zero (M : ℝ) : radialUpperFn M 0 = 0 := by
  simp [radialUpperFn]

/-- Nonnegativity of `radialUpperFn M r` for `0 < M` and `0 ≤ r < 1`. -/
lemma radialUpperFn_nonneg {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ radialUpperFn M r := by
  have hsum : HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r + (1 - r) * Real.log (1 - r)) :=
    hasSum_pow_div_nat_mul_log (by rw [abs_of_nonneg hr0]; exact hr1)
  have hnn : 0 ≤ r + (1 - r) * Real.log (1 - r) :=
    hsum.nonneg fun n ↦ div_nonneg (pow_nonneg hr0 _) (by positivity)
  dsimp [radialUpperFn]
  nlinarith

/-- Derivative formula for `t ↦ t + (1 - t) * Real.log (1 - t)` at any `r < 1`. -/
lemma hasDerivAt_one_sub_mul_log {r : ℝ} (hr1 : r < 1) :
    HasDerivAt (fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t)) (-Real.log (1 - r)) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - r)⁻¹) r := by
    simpa [Function.comp_def, mul_neg, mul_one] using (Real.hasDerivAt_log h1r.ne').comp r hd1
  have hmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - r) + (1 - r) * (-(1 - r)⁻¹)) r := hd1.mul hdlog
  have hmul' : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (-Real.log (1 - r) - 1) r :=
    hmul.congr_deriv (by rw [mul_neg, mul_inv_cancel₀ h1r.ne']; ring)
  exact ((hasDerivAt_id r).add hmul').congr_deriv (by ring)

private lemma hasDerivAt_radialUpperFn (M : ℝ) {r : ℝ} (hr1 : r < 1) :
    HasDerivAt (radialUpperFn M) (1 - 2 * M * Real.log (1 - r)) r := by
  have hd := (hasDerivAt_id r).add ((hasDerivAt_one_sub_mul_log hr1).const_mul (2 * M))
  exact hd.congr_deriv (by ring)

/-- Continuity of the radial majorant profile `radialUpperFn M` on `[0, 1)`. -/
lemma continuousOn_radialUpperFn (M : ℝ) : ContinuousOn (radialUpperFn M) (Ico 0 1) :=
  fun _ hr ↦ (hasDerivAt_radialUpperFn M hr.2).continuousAt.continuousWithinAt

/-- Strict monotonicity of `radialUpperFn M` on `[0, 1)` for `0 < M`. -/
lemma strictMonoOn_radialUpperFn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (radialUpperFn M) (Ico 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1) (continuousOn_radialUpperFn M)
    (fun _ hr ↦ (hasDerivAt_radialUpperFn M (interior_subset hr).2).hasDerivWithinAt)
    fun r hr ↦ ?_
  have hr_mem : r ∈ Ioo 0 1 := by simpa [interior_Ico] using hr
  have hlog : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith [hr_mem.2])
    (by linarith [hr_mem.1])
  nlinarith [hM, hlog]

/-- Left-hand limit `r + (1 - r) * Real.log (1 - r) → 1` as `r → 1⁻`. -/
lemma tendsto_one_sub_mul_log_one :
    Tendsto (fun r : ℝ ↦ r + (1 - r) * Real.log (1 - r)) (𝓝[<] 1) (𝓝 1) := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp), eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr⟩
  have hmul : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto Real.continuous_mul_log 0).mono_left nhdsWithin_le_nhds |>.trans_eq
      (by simp)
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousWithinAt.tendsto
  simpa using hid.add (hmul.comp hsub)

/-- Left-hand limit `radialUpperFn M r → 1 + 2 * M` as `r → 1⁻`. -/
lemma tendsto_radialUpperFn_one (M : ℝ) :
    Tendsto (radialUpperFn M) (𝓝[<] 1) (𝓝 (1 + 2 * M)) := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousWithinAt.tendsto
  change Tendsto (fun r : ℝ ↦ r + 2 * M * (r + (1 - r) * Real.log (1 - r))) (𝓝[<] 1)
    (𝓝 (1 + 2 * M))
  simpa using hid.add (tendsto_const_nhds.mul tendsto_one_sub_mul_log_one)

/-- Tail profile $T_N(r) = r + (1 - r)\ln(1 - r) - \sum_{n=2}^{N-1} \frac{r^n}{n(n-1)}$ on $[0, 1)$.
-/
noncomputable def tailLogSumFn (N : ℕ) (r : ℝ) : ℝ :=
  r + (1 - r) * Real.log (1 - r) -
    ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1))

lemma tailLogSumFn_def (N : ℕ) (r : ℝ) :
    tailLogSumFn N r =
      r + (1 - r) * Real.log (1 - r) -
        ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := rfl

/-- At `N = 2`, the tail profile `tailLogSumFn 2 r` equals `r + (1 - r) * Real.log (1 - r)`. -/
lemma tailLogSumFn_two (r : ℝ) : tailLogSumFn 2 r = r + (1 - r) * Real.log (1 - r) := by
  simp [tailLogSumFn]

/-- The tail profile `tailLogSumFn N` vanishes at `r = 0`. -/
lemma tailLogSumFn_zero (N : ℕ) : tailLogSumFn N 0 = 0 := by
  simp only [tailLogSumFn, sub_zero, Real.log_one, mul_zero, add_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
  rw [zero_pow hn0, zero_div]

/-- Exact tail series representation for `tailLogSumFn N r` when `2 ≤ N` and `|r| < 1`. -/
lemma hasSum_tailLogSumFn {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ r ^ (k + N) / (((k + N : ℕ) : ℝ) * (((k + N : ℕ) : ℝ) - 1)))
      (tailLogSumFn N r) := by
  have hsum := hasSum_pow_div_nat_mul_log hr
  have hshift : HasSum (fun k : ℕ ↦
      r ^ (k + (N - 2) + 2) / (((k + (N - 2) + 2 : ℕ) : ℝ) * ((k + (N - 2) + 1 : ℕ) : ℝ)))
      ((r + (1 - r) * Real.log (1 - r)) - ∑ i ∈ Finset.range (N - 2),
        r ^ (i + 2) / (((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ))) :=
    (hasSum_nat_add_iff' (N - 2)).mpr hsum
  have hfin : ∑ i ∈ Finset.range (N - 2),
      r ^ (i + 2) / (((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Ico 2 N, r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine Finset.sum_bij (fun i _ ↦ i + 2) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 2, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; omega),
        by have := Finset.mem_Ico.mp hn; omega⟩)
      fun i _ ↦ ?_
    · rw [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · push_cast; ring
  rw [hfin] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hk1 : k + (N - 2) + 2 = k + N := by omega
  have hk2 : ((k + (N - 2) + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) - 1 := by
    have : k + (N - 2) + 1 + 1 = k + N := by omega
    have hcast : ((k + (N - 2) + 1 : ℕ) : ℝ) + 1 = ((k + N : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [hk1, hk2]

/-- Nonnegativity of `tailLogSumFn N r` for `2 ≤ N` and `0 ≤ r < 1`. -/
lemma tailLogSumFn_nonneg {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ tailLogSumFn N r := by
  have hsum := hasSum_tailLogSumFn hN (by rw [abs_of_nonneg hr0]; exact hr1)
  refine hsum.nonneg fun k ↦ div_nonneg (pow_nonneg hr0 _) ?_
  have hk1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
  nlinarith [Nat.cast_nonneg (α := ℝ) (k + N)]

/-- Monotonicity of `tailLogSumFn N` on `[0, 1)` for `2 ≤ N`. -/
lemma tailLogSumFn_monoOn {N : ℕ} (hN : 2 ≤ N) :
    MonotoneOn (tailLogSumFn N) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have h1 := hasSum_tailLogSumFn hN (by rw [abs_of_nonneg hr₁.1]; exact hr₁.2)
  have h2 := hasSum_tailLogSumFn hN (by rw [abs_of_nonneg hr₂.1]; exact hr₂.2)
  refine h1.tsum_eq.symm.trans_le (le_trans (h1.summable.tsum_le_tsum (fun k ↦ ?_) h2.summable)
    h2.tsum_eq.le)
  have hk_den : 0 ≤ ((k + N : ℕ) : ℝ) * (((k + N : ℕ) : ℝ) - 1) := by
    have hk1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    nlinarith [Nat.cast_nonneg (α := ℝ) (k + N)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hle _) hk_den

/-- Continuity of `tailLogSumFn N` on `[0, 1)`. -/
lemma continuousOn_tailLogSumFn (N : ℕ) : ContinuousOn (tailLogSumFn N) (Ico 0 1) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r + (1 - r) * Real.log (1 - r)) (Ico 0 1) := fun _ hr ↦
    (hasDerivAt_one_sub_mul_log hr.2).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun r : ℝ ↦ ∑ n ∈ Finset.Ico 2 N,
      r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) (Ico 0 1) := by
    fun_prop
  exact h1.sub h2

/-- Left-hand limit of `tailLogSumFn N` at `1` from below, equal to
`1 - ∑ n ∈ Finset.Ico 2 N, 1 / (n * (n - 1))`. -/
lemma tendsto_tailLogSumFn_one (N : ℕ) :
    Tendsto (tailLogSumFn N) (𝓝[<] 1)
      (𝓝 (1 - ∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have hfin : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.Ico 2 N,
      r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.Ico 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1)))) := by
    have hc : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.Ico 2 N,
        r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  exact tendsto_one_sub_mul_log_one.sub hfin

/-- Strict positivity of `1 - ∑ n ∈ Finset.Ico 2 N, 1 / (n * (n - 1))` for `2 ≤ N`. -/
lemma tendsto_tailLogSumFn_one_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < 1 - ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have htel : ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 - 1 / ((N - 1 : ℕ) : ℝ) := by
    have hpf : ∀ n ∈ Finset.Ico 2 N,
        (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hne1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hne2 : (n : ℝ) ≠ 0 := by positivity
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      field_simp [hne1, hne2]
      ring
    rw [Finset.sum_congr rfl hpf]
    clear hpf
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      have hk1 : k + 1 - 1 = k := by omega
      have hsub : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hk1]
      ring
  rw [htel]
  have hpos : (0 : ℝ) < 1 / ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    positivity
  linarith

/-- General IVT + strict-monotonicity existence and uniqueness helper on `[0, 1)`. -/
lemma exists_unique_root_Ioo {F : ℝ → ℝ} (hcont : ContinuousOn F (Ico 0 1))
    (hstrict : StrictMonoOn F (Ico 0 1)) (hF0 : F 0 < 0)
    (hpos : ∃ r₁ ∈ Ioo 0 1, 0 < F r₁) :
    ∃! r ∈ Ioo 0 1, F r = 0 := by
  obtain ⟨r₁, hr₁, hFr₁⟩ := hpos
  have hsub : Icc 0 r₁ ⊆ Ico 0 1 := Icc_subset_Ico_right hr₁.2
  have hivt : (0 : ℝ) ∈ Icc (F 0) (F r₁) := ⟨hF0.le, hFr₁.le⟩
  obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc hr₁.1.le (hcont.mono hsub) hivt
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by
    rw [← h] at hFr; linarith
  have hr_lt : r < 1 := hr_mem.2.trans_lt hr₁.2
  refine ⟨r, ⟨⟨hr_pos, hr_lt⟩, hFr⟩, fun r' ⟨hr'_mem, hFr'⟩ ↦ ?_⟩
  exact hstrict.injOn ⟨hr'_mem.1.le, hr'_mem.2⟩ ⟨hr_pos.le, hr_lt⟩ (hFr'.trans hFr.symm)

/-- Existence and uniqueness of a root in `(0, 1)` for a continuous, strictly increasing function
on `[0, 1)` with `F 0 < 0` and strictly positive left-hand limit at `1`. -/
lemma exists_unique_root_Ioo_of_tendsto_pos {F : ℝ → ℝ} (hcont : ContinuousOn F (Ico 0 1))
    (hstrict : StrictMonoOn F (Ico 0 1)) (hF0 : F 0 < 0)
    {L : ℝ} (hL : 0 < L) (htend : Tendsto F (𝓝[<] 1) (𝓝 L)) :
    ∃! r ∈ Ioo 0 1, F r = 0 := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < F r := htend.eventually (lt_mem_nhds hL)
  obtain ⟨r₁, hr₁⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact exists_unique_root_Ioo hcont hstrict hF0 ⟨r₁, hr₁.2, hr₁.1⟩

/-- Existence and uniqueness of a root in `(0, 1)` for a continuous, strictly increasing function
on `[0, 1)` with `F 0 < 0` that tends to `+∞` as `r → 1⁻`. -/
lemma exists_unique_root_Ioo_of_tendsto_atTop {F : ℝ → ℝ} (hcont : ContinuousOn F (Ico 0 1))
    (hstrict : StrictMonoOn F (Ico 0 1)) (hF0 : F 0 < 0)
    (htend : Tendsto F (𝓝[<] 1) atTop) :
    ∃! r ∈ Ioo 0 1, F r = 0 := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < F r := htend.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨r₁, hr₁⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact exists_unique_root_Ioo hcont hstrict hF0 ⟨r₁, hr₁.2, hr₁.1⟩

/-- Characterization of `sInf {r ∈ Ioo 0 1 | F r = 0}` as the unique root in `(0, 1)` when `F` has
a unique root on `(0, 1)`. -/
lemma sInf_root_eq_unique {F : ℝ → ℝ} (huniq : ∃! r ∈ Ioo (0 : ℝ) 1, F r = 0) :
    let r₀ := sInf {r ∈ Ioo (0 : ℝ) 1 | F r = 0}
    r₀ ∈ Ioo (0 : ℝ) 1 ∧ F r₀ = 0 ∧ ∀ r ∈ Ioo (0 : ℝ) 1, F r = 0 → r = r₀ := by
  obtain ⟨r₀, ⟨hr₀_mem, hFr₀⟩, hr₀_uniq⟩ := huniq
  have hset : {r ∈ Ioo (0 : ℝ) 1 | F r = 0} = {r₀} := by
    ext r; constructor
    · rintro ⟨hr_mem, hFr⟩; exact hr₀_uniq r ⟨hr_mem, hFr⟩
    · rintro rfl; exact ⟨hr₀_mem, hFr₀⟩
  simp only [hset, csInf_singleton]
  exact ⟨hr₀_mem, hFr₀, fun r hr hFr ↦ hr₀_uniq r ⟨hr, hFr⟩⟩

/-- If `F` is strictly increasing on `[0, 1)` and vanishes at `rstar ∈ (0, 1)`, then `F r ≤ 0`
for all `r ∈ [0, rstar]`. -/
lemma le_root_implies_nonpos {F : ℝ → ℝ} (hstrict : StrictMonoOn F (Ico 0 1))
    {rstar r : ℝ} (hrstar : rstar ∈ Ioo (0 : ℝ) 1) (hFrstar : F rstar = 0)
    (hr0 : 0 ≤ r) (hr : r ≤ rstar) : F r ≤ 0 := by
  rw [← hFrstar]
  exact hstrict.monotoneOn ⟨hr0, hr.trans_lt hrstar.2⟩ ⟨hrstar.1.le, hrstar.2⟩ hr

/-- Tail coefficient sum bound for any `f ∈ P_H^0(M)` (`2 ≤ N`, `|z| = r < 1`). -/
lemma IsInHarmonicClassP0.tail_coeff_sum_le {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f)
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * r ^ (k + N)) ≤
      2 * M * tailLogSumFn N r := by
  have hsum_rhs := (hasSum_tailLogSumFn hN (by rw [abs_of_nonneg hr0]; exact hr1)).mul_left
    (2 * M)
  have hs_all := summable_norm_analyticCoeff_add_norm_coanalyticCoeff_mul_pow f
    (by rw [abs_of_nonneg hr0]; exact hr1)
  have hs_lhs : Summable fun k : ℕ ↦
      (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * r ^ (k + N) :=
    (summable_nat_add_iff N).mpr hs_all
  rw [← hsum_rhs.tsum_eq]
  refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) hsum_rhs.summable
  have hle := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := k + N) (by omega)
  calc
    (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * r ^ (k + N)
      ≤ (2 * M / (((k + N : ℕ) : ℝ) * (((k + N : ℕ) : ℝ) - 1))) * r ^ (k + N) :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 _)
    _ = 2 * M * (r ^ (k + N) / (((k + N : ℕ) : ℝ) * (((k + N : ℕ) : ℝ) - 1))) := by ring

/-- Pointwise tail coefficient sum bound for `f ∈ P_H^0(M)` at `z ∈ Metric.ball (0 : ℂ) 1`
(`2 ≤ N`). -/
lemma IsInHarmonicClassP0.tail_coeff_sum_le_of_mem_ball {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∑' k : ℕ, (‖analyticCoeff f (k + N)‖ + ‖coanalyticCoeff f (k + N)‖) * ‖z‖ ^ (k + N)) ≤
      2 * M * tailLogSumFn N ‖z‖ :=
  hf.tail_coeff_sum_le hN (norm_nonneg z) (mem_ball_zero_iff.mp hz)

/-- Sharpness of the upper growth bound along the positive real radius: for `0 < M` and
`0 ≤ r < 1`, `‖extremalFunction M (r : ℂ)‖ = radialUpperFn M r`. -/
lemma norm_extremalFunction_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖extremalFunction M (r : ℂ)‖ = radialUpperFn M r := by
  rw [extremalFunction_of_ne_one M (fun heq ↦ by
    have : r = 1 := Complex.ofReal_injective heq
    linarith)]
  have hsub : (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_log (by linarith)]
  have hreal : (r : ℂ) + 2 * (M : ℂ) * ((r : ℂ) + ((1 - r : ℝ) : ℂ) *
      ((Real.log (1 - r) : ℝ) : ℂ)) = ((radialUpperFn M r : ℝ) : ℂ) := by
    dsimp [radialUpperFn]; push_cast; ring
  rw [hreal, Complex.norm_of_nonneg (radialUpperFn_nonneg hM hr0 hr1)]

/-- Exact evaluation of the Maclaurin tail sum on `extremalFunction M` (`0 < M`, `2 ≤ N`,
`0 ≤ r < 1`). -/
lemma tsum_tail_extremalFunction {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖analyticCoeff (extremalFunction M) (k + N)‖ +
      ‖coanalyticCoeff (extremalFunction M) (k + N)‖) * r ^ (k + N)) =
      2 * M * tailLogSumFn N r := by
  have hsum_rhs := (hasSum_tailLogSumFn hN (by rw [abs_of_nonneg hr0]; exact hr1)).mul_left
    (2 * M)
  rw [← hsum_rhs.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction hM (by omega)]
  ring

end Papers.arxiv_2012_07837
