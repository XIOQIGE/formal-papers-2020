module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, K. Kalinin, Yu.
   Petrova, N. Rastegaev, S. Tikhomirov, "Optimal polymer slugs injection profiles",
   arXiv:2012.03114, https://arxiv.org/abs/2012.03114, DOI:
   https://doi.org/10.1016/j.cam.2022.115042. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03114.GenKoval

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Source Discrepancies and Sharpness Counterexamples for Generalized Koval Models

Formal verification of two mathematical discrepancies in Sections 2 and 3 of
F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov,
*Optimal polymer slugs injection profiles* (`arXiv:2012.03114`), together with confirmation
that `Papers.arxiv_2012_03114.IsGenKovalPair` resolves both issues.

## Main declarations

* `Papers.arxiv_2012_03114.erratum_conditionD_ratio_lt_one`: for any positive strictly antitone
  mobility $m$ on $[c_{\min}, c_{\max}]$ and $c < c'$, $m(c') / m(c) < 1$ lies outside $[1, M]$.
* `Papers.arxiv_2012_03114.erratum_conditionD_koval_exp_not_convex`: for the Koval velocity law
  $f_K(x) = (0.22\, x^{1/4} + 0.78)^{-4}$ and exponential viscosity
  $\mu(c) = \exp(c \ln 10)$ on $[0, 1]$, $c \mapsto f_K(m(1) / m(c))$ fails to be convex on
  $[0, 1]$ ($c \le c' = 1$).
* `Papers.arxiv_2012_03114.erratum_conditionD_koval_exp_isGenKovalPair`: the same
  Koval–exponential pair $(f_K, m)$ satisfies `IsGenKovalPair 0 1 f_K m` on the intended
  right-hand interval $[c', 1]$.
* `Papers.arxiv_2012_03114.affineInvViscosity`,
  `Papers.arxiv_2012_03114.affineInvViscosity_def`,
  `Papers.arxiv_2012_03114.mobility_affineInvViscosity`,
  `Papers.arxiv_2012_03114.erratum_affine_standing`,
  `Papers.arxiv_2012_03114.erratum_affine_satisfies_ABCD`: concrete counterexample
  $\mu(c) = (2 - c)^{-1}$ ($m(c) = 2 - c$), $f(x) = x^{-1}$ on $[0, 1]$ satisfying `(A)–(C)`
  and both `(D)` and `(D')` with equality, and $f'(1) = -1$.
* `Papers.arxiv_2012_03114.erratum_affine_boundaryVolume_eq_half`: exact switching-time formula,
  admissibility, and constant boundary volume $V = 1 / 2$ for every $n \ge 1$ and every
  partition $p$, yielding $1 / 2 \le V(\mathrm{cfg})$ for all no-breakthrough configurations.
* `Papers.arxiv_2012_03114.erratumAffinePartition`,
  `Papers.arxiv_2012_03114.erratumAffinePartition_def`,
  `Papers.arxiv_2012_03114.erratumAffineConfig`,
  `Papers.arxiv_2012_03114.erratumAffineConfig_def`,
  `Papers.arxiv_2012_03114.partition_erratumAffineConfig`: explicit family of optimal
  $n$-configurations with $c_0 = 1$, $c_1 = 1 / 2$ (for $n \ge 2$), and uniform subdivision of
  $[0, 1 / 2]$.
* `Papers.arxiv_2012_03114.erratum_affine_all_optimal`,
  `Papers.arxiv_2012_03114.erratum_affine_refutes_lm2`,
  `Papers.arxiv_2012_03114.erratum_affine_refutes_lm3`,
  `Papers.arxiv_2012_03114.erratum_affine_refutes_main_theorem`,
  `Papers.arxiv_2012_03114.erratum_affine_not_isGenKovalPair`: optimality of every member of the
  family,
  absence of strict volume gain, non-vanishing mesh ($\delta \ge 1 / 2$), convergence failure to
  the predicted limiting profile at $c = 3 / 4$ ($1 / 3 \ne 9 / 25$), and sharpness of
  `IsGenKovalPair.hstrict`.

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 100–130`):
  - `line 106`, condition `(D)`: `erratum_conditionD_ratio_lt_one`,
    `erratum_conditionD_koval_exp_not_convex`.
  - `lines 102–107`, `(A)–(D)`, and `lines 120–126`, `\label{02-main_theorem}`:
    `erratum_affine_standing`, `erratum_affine_satisfies_ABCD`,
    `erratum_affine_refutes_main_theorem`.
* `06-New-proof.tex`, Section 3 (`lines 81–137, 157–264`):
  - `line 107`, convexity evaluated at $c' = c_{k+1} < \tilde{c} < c_k$:
    `erratum_conditionD_koval_exp_isGenKovalPair`.
  - `lines 107, 134, 158`, `\label{lm2}` and `\label{lm3}`:
    `erratum_affine_boundaryVolume_eq_half`, `erratum_affine_all_optimal`,
    `erratum_affine_refutes_lm2`, `erratum_affine_refutes_lm3`,
    `erratum_affine_not_isGenKovalPair`.

## Formalization Notes

* **Inequality reversal in condition `(D)`** (`02-ProblemStatement.tex`, line 106 vs.
  `06-New-proof.tex`, line 107): condition `(D)` requires convexity of $c \mapsto f(m(c')/m(c))$
  for $c < c'$, which evaluates $f$ at ratios $m(c')/m(c) < 1$ outside $[1, M]$ and fails on the
  Koval model with exponential viscosity $\mu(c) = \exp(c \ln 10)$. The proof in
  `06-New-proof.tex` uses convexity on $[c', c_{\max}]$ ($c \ge c'$), recorded in
  `IsGenKovalPair.hconv_right`.
* **Affine equality case without strictness** (`02-ProblemStatement.tex`, lines 102–107, 120–126;
  `06-New-proof.tex`, lines 107, 134, 158): under weak inequalities in `(C)` and `(D')`, the
  reciprocal-affine viscosity $\mu(c) = (2 - c)^{-1}$ with $f(x) = x^{-1}$ gives constant
  boundary volume $1 / 2$ for every $n$-partition, admitting optimal configurations whose meshes do
  not decay and whose injection profiles fail to converge to $\mathcal{T}^\infty$. Adding the
  strictness requirement `IsGenKovalPair.hstrict` excludes this equality family.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2012_03114

/-! ### 1. Discrepancy 1: inequality reversal in condition `(D)` -/

section ConditionD

/-- Under positive, strictly antitone mobility `m` on `[c_min, c_max]`, any pair `c < c'` yields
a mobility ratio `m c' / m c < 1`, which lies outside the stated domain `[1, m c_min / m c_max]`
of `f` (`02-ProblemStatement.tex`, lines 103, 106). -/
theorem erratum_conditionD_ratio_lt_one {c_min c_max : ℝ} {m : ℝ → ℝ}
    (hm_pos : ∀ x ∈ Set.Icc c_min c_max, 0 < m x)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {c c' : ℝ} (hc : c ∈ Set.Icc c_min c_max) (hc' : c' ∈ Set.Icc c_min c_max)
    (hcc' : c < c') :
    m c' / m c < 1 ∧ m c' / m c ∉ Set.Icc 1 (m c_min / m c_max) := by
  have hlt : m c' / m c < 1 :=
    (div_lt_one (hm_pos c hc)).mpr (hm_anti hc hc' hcc')
  exact ⟨hlt, fun hmem ↦ not_le_of_gt hlt hmem.1⟩

private lemma koval_exp_ratio_eq (c c' : ℝ) :
    let μ : ℝ → ℝ := fun x ↦ Real.exp (x * Real.log 10)
    let m : ℝ → ℝ := mobility 1 μ
    m c' / m c = Real.exp ((c - c') * Real.log 10) := by
  intro μ m
  simp only [m, mobility_def, one_div]
  rw [div_inv_eq_mul, inv_mul_eq_div, ← Real.exp_sub]
  congr 1
  ring

private lemma koval_exp_ratio_rpow (c c' : ℝ) :
    let μ : ℝ → ℝ := fun x ↦ Real.exp (x * Real.log 10)
    let m : ℝ → ℝ := mobility 1 μ
    (m c' / m c) ^ ((1 : ℝ) / 4) = Real.exp ((c - c') * (Real.log 10 / 4)) := by
  intro μ m
  rw [koval_exp_ratio_eq, ← Real.exp_mul]
  congr 1
  ring

/-- Counterexample to condition `(D)` (`02-ProblemStatement.tex`, line 106) on `[0, 1]`: for the
exponential viscosity $\mu(c) = \exp(c \ln 10)$ and the standard Koval velocity law
$f_K(x) = (0.22\,x^{1/4} + 0.78)^{-4}$, the function $c \mapsto f_K(m(1) / m(c))$ is not convex on
`[0, 1]`. -/
theorem erratum_conditionD_koval_exp_not_convex :
    let μ : ℝ → ℝ := fun c ↦ Real.exp (c * Real.log 10)
    let m : ℝ → ℝ := mobility 1 μ
    let f : ℝ → ℝ := fun x ↦ (22 / 100 * x ^ ((1 : ℝ) / 4) + 78 / 100) ^ (-4 : ℝ)
    (∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < μ c) ∧
      StrictMonoOn μ (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 μ (Set.Icc 0 1) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 1) (fun c : ℝ ↦ f (m 1 / m c)) := by
  intro μ m f
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < μ c := fun c _ ↦ Real.exp_pos _
  have hmono : StrictMonoOn μ (Set.Icc 0 1) := fun a _ b _ hab ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hlog10)
  have hcd : ContDiffOn ℝ 1 μ (Set.Icc 0 1) :=
    ((contDiff_id.mul contDiff_const).exp).contDiffOn
  refine ⟨hpos, hmono, hcd, fun hconv ↦ ?_⟩
  let g : ℝ → ℝ := fun c ↦ f (m 1 / m c)
  have hpow10 : ∀ x : ℝ, Real.exp (x * Real.log 10) = (10 : ℝ) ^ x := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), mul_comm]
  have hg1 : g 1 = 1 := by
    have hr1 : m 1 / m 1 = 1 := by
      rw [koval_exp_ratio_eq]; norm_num
    dsimp only [g, f]
    rw [hr1, Real.one_rpow]
    norm_num
  have h10_quarter_lt : (10 : ℝ) ^ ((1 : ℝ) / 4) < 89 / 50 := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_inv_quarter : (50 / 89 : ℝ) < (m 1 / m 0) ^ ((1 : ℝ) / 4) := by
    have heq : (m 1 / m 0) ^ ((1 : ℝ) / 4) = ((10 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [koval_exp_ratio_rpow]
      have harg : (0 - 1 : ℝ) * (Real.log 10 / 4) = (-((1 : ℝ) / 4)) * Real.log 10 := by ring
      rw [harg, hpow10, Real.rpow_neg (by norm_num)]
    rw [heq, show (50 / 89 : ℝ) = (89 / 50 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) h10_quarter_lt
  have hg0 : g 0 < ((4021 / 4450 : ℝ)⁻¹) ^ 4 := by
    have hbase_lt : (4021 / 4450 : ℝ) < 22 / 100 * (m 1 / m 0) ^ ((1 : ℝ) / 4) + 78 / 100 := by
      have hnum : (4021 / 4450 : ℝ) = 22 / 100 * (50 / 89) + 78 / 100 := by norm_num
      linarith
    have hrpow_lt := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 4021 / 4450)
      hbase_lt (by norm_num : (-4 : ℝ) < 0)
    have hrhs_eq : (4021 / 4450 : ℝ) ^ (-4 : ℝ) = ((4021 / 4450 : ℝ)⁻¹) ^ 4 := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
    exact hrpow_lt.trans_eq hrhs_eq
  have h10_eighth_gt : (4 / 3 : ℝ) < (10 : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (0 : ℝ) < 8), ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_inv_eighth : (m 1 / m (1 / 2)) ^ ((1 : ℝ) / 4) < 3 / 4 := by
    have heq : (m 1 / m (1 / 2)) ^ ((1 : ℝ) / 4) = ((10 : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
      rw [koval_exp_ratio_rpow]
      have harg : (1 / 2 - 1 : ℝ) * (Real.log 10 / 4) = (-((1 : ℝ) / 8)) * Real.log 10 := by ring
      rw [harg, hpow10, Real.rpow_neg (by norm_num)]
    rw [heq, show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h10_eighth_gt
  have hg_half : ((189 / 200 : ℝ)⁻¹) ^ 4 < g (1 / 2) := by
    have hbase_pos : 0 < 22 / 100 * (m 1 / m (1 / 2)) ^ ((1 : ℝ) / 4) + 78 / 100 := by
      have hnn : 0 ≤ (m 1 / m (1 / 2)) ^ ((1 : ℝ) / 4) := by
        rw [koval_exp_ratio_rpow]
        positivity
      linarith
    have hbase_lt : 22 / 100 * (m 1 / m (1 / 2)) ^ ((1 : ℝ) / 4) + 78 / 100 < 189 / 200 := by
      have hnum : (189 / 200 : ℝ) = 22 / 100 * (3 / 4) + 78 / 100 := by norm_num
      linarith
    have hrpow_lt := Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt (by norm_num : (-4 : ℝ) < 0)
    have hlhs_eq : (189 / 200 : ℝ) ^ (-4 : ℝ) = ((189 / 200 : ℝ)⁻¹) ^ 4 := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
    exact hlhs_eq.symm.trans_lt hrpow_lt
  have hmid := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_pt : ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) = 1 / 2 := by
    simp [smul_eq_mul]
  rw [hmid_pt] at hmid
  change g (1 / 2) ≤ (1 / 2 : ℝ) • g 0 + (1 / 2 : ℝ) • g 1 at hmid
  simp only [smul_eq_mul] at hmid
  have hnum_gap : ((4021 / 4450 : ℝ)⁻¹) ^ 4 + 1 < 2 * ((189 / 200 : ℝ)⁻¹) ^ 4 := by norm_num
  linarith

/-- Positive counterpart confirming how `IsGenKovalPair` resolves Discrepancy 1: the Koval law
$f_K(x) = (0.22\,x^{1/4} + 0.78)^{-4}$ with exponential viscosity $\mu(c) = \exp(c \ln 10)$ on
`[0, 1]` satisfies `IsGenKovalPair 0 1 f_K m`, including condition `(D')` on `[c', 1]`
(`06-New-proof.tex`, line 107). -/
theorem erratum_conditionD_koval_exp_isGenKovalPair :
    let μ : ℝ → ℝ := fun c ↦ Real.exp (c * Real.log 10)
    let m : ℝ → ℝ := mobility 1 μ
    let f : ℝ → ℝ := fun x ↦ (22 / 100 * x ^ ((1 : ℝ) / 4) + 78 / 100) ^ (-4 : ℝ)
    IsGenKovalPair 0 1 f m := by
  intro μ m f
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hμ_pos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < μ c := fun c _ ↦ Real.exp_pos _
  have hμ_mono : StrictMonoOn μ (Set.Icc 0 1) := fun a _ b _ hab ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hlog10)
  have hμ_cd : ContDiffOn ℝ 1 μ (Set.Icc 0 1) :=
    ((contDiff_id.mul contDiff_const).exp).contDiffOn
  have hm_cd : ContDiffOn ℝ 1 m (Set.Icc 0 1) :=
    mobility_contDiffOn hμ_cd fun c hc ↦ (hμ_pos c hc).ne'
  have hm_pos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < m c := mobility_pos zero_lt_one hμ_pos
  have hm_anti : StrictAntiOn m (Set.Icc 0 1) :=
    mobility_strictAntiOn zero_lt_one hμ_pos hμ_mono
  let M : ℝ := m 0 / m 1
  have hbase_pos : ∀ x ∈ Set.Icc (1 : ℝ) M, 0 < 22 / 100 * x ^ ((1 : ℝ) / 4) + 78 / 100 :=
    fun x hx ↦ by
      have hx_nn : 0 ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith [hx.1]) _
      linarith
  have hf_cd : ContDiffOn ℝ 1 f (Set.Icc 1 M) := by
    have hq : ContDiffOn ℝ 1 (fun x : ℝ ↦ 22 / 100 * x ^ ((1 : ℝ) / 4) + 78 / 100)
        (Set.Icc 1 M) :=
      (contDiffOn_const.mul
        (contDiffOn_id.rpow_const_of_ne fun x hx ↦ (by linarith [hx.1] : x ≠ 0))).add
        contDiffOn_const
    exact hq.rpow_const_of_ne fun x hx ↦ (hbase_pos x hx).ne'
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    rw [Real.one_rpow]
    norm_num
  have hf_pos : ∀ x ∈ Set.Icc 1 M, 0 < f x := fun x hx ↦
    Real.rpow_pos_of_pos (hbase_pos x hx) _
  have hf_anti : StrictAntiOn f (Set.Icc 1 M) := by
    intro x hx y hy hxy
    have hpow : x ^ ((1 : ℝ) / 4) < y ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by linarith [hx.1]) hxy (by norm_num)
    have hbase_lt : 22 / 100 * x ^ ((1 : ℝ) / 4) + 78 / 100 <
        22 / 100 * y ^ ((1 : ℝ) / 4) + 78 / 100 := by linarith
    exact Real.rpow_lt_rpow_of_neg (hbase_pos x hx) hbase_lt (by norm_num)
  have hf_sub_strict : ∀ a ∈ Set.Ioc 1 M, ∀ b ∈ Set.Ioc 1 M,
      a * b ≤ M → f (a * b) < f a * f b := by
    intro a ha b hb _
    have ha_pos : 0 < a := lt_trans zero_lt_one ha.1
    have hb_pos : 0 < b := lt_trans zero_lt_one hb.1
    have hua : 1 < a ^ ((1 : ℝ) / 4) := by
      simpa using Real.rpow_lt_rpow zero_le_one ha.1 (by norm_num : (0 : ℝ) < 1 / 4)
    have hub : 1 < b ^ ((1 : ℝ) / 4) := by
      simpa using Real.rpow_lt_rpow zero_le_one hb.1 (by norm_num : (0 : ℝ) < 1 / 4)
    have hba_pos : 0 < 22 / 100 * a ^ ((1 : ℝ) / 4) + 78 / 100 := by linarith
    have hbb_pos : 0 < 22 / 100 * b ^ ((1 : ℝ) / 4) + 78 / 100 := by linarith
    have hprod_lt : (22 / 100 * a ^ ((1 : ℝ) / 4) + 78 / 100) *
          (22 / 100 * b ^ ((1 : ℝ) / 4) + 78 / 100) <
        22 / 100 * (a * b) ^ ((1 : ℝ) / 4) + 78 / 100 := by
      rw [Real.mul_rpow ha_pos.le hb_pos.le]
      nlinarith [mul_pos (sub_pos.mpr hua) (sub_pos.mpr hub)]
    have hrpow := Real.rpow_lt_rpow_of_neg (mul_pos hba_pos hbb_pos) hprod_lt
      (by norm_num : (-4 : ℝ) < 0)
    rw [Real.mul_rpow hba_pos.le hbb_pos.le] at hrpow
    exact hrpow
  have hf_submul : ∀ a ∈ Set.Icc 1 M, ∀ b ∈ Set.Icc 1 M,
      a * b ≤ M → f (a * b) ≤ f a * f b := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with rfl | ha1
    · simp [hf1]
    · rcases eq_or_lt_of_le hb.1 with rfl | hb1
      · simp [hf1]
      · exact (hf_sub_strict a ⟨ha1, ha.2⟩ b ⟨hb1, hb.2⟩ hab).le
  have hconv_right : ∀ c' ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ (Set.Icc c' 1) (fun c ↦ f (m c' / m c)) := by
    intro c' hc'
    rcases eq_or_lt_of_le hc'.2 with rfl | hc'_lt
    · refine ⟨convex_Icc 1 1, fun x hx y hy a b _ _ hab ↦ ?_⟩
      have hx1 : x = 1 := le_antisymm hx.2 hx.1
      have hy1 : y = 1 := le_antisymm hy.2 hy.1
      subst hx1; subst hy1
      simp only [smul_eq_mul]
      rw [show a * 1 + b * 1 = 1 by linarith, show a * f (m 1 / m 1) + b * f (m 1 / m 1) =
        (a + b) * f (m 1 / m 1) by ring, hab, one_mul]
    · let k : ℝ := Real.log 10 / 4
      have hk_pos : 0 < k := div_pos hlog10 (by norm_num)
      let u : ℝ → ℝ := fun c ↦ 22 / 100 * Real.exp (k * (c - c')) + 78 / 100
      let u' : ℝ → ℝ := fun c ↦ 22 / 100 * k * Real.exp (k * (c - c'))
      let g : ℝ → ℝ := fun c ↦ (u c) ^ (-4 : ℝ)
      let g' : ℝ → ℝ := fun c ↦ -4 * (u c) ^ (-5 : ℝ) * u' c
      let g'' : ℝ → ℝ := fun c ↦
        20 * (u c) ^ (-6 : ℝ) * (u' c) ^ 2 - 4 * (u c) ^ (-5 : ℝ) * (k * u' c)
      have hu_pos : ∀ c : ℝ, 0 < u c := fun c ↦ by
        dsimp only [u]; linarith [Real.exp_pos (k * (c - c'))]
      have hu_deriv : ∀ c : ℝ, HasDerivAt u (u' c) c := fun c ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ k * (t - c')) k c := by
          simpa using ((hasDerivAt_id c).sub_const c').const_mul k
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (k * (t - c')))
            (Real.exp (k * (c - c')) * k) c := hlin.exp
        have hmul := (hexp.const_mul (22 / 100 : ℝ)).add_const (78 / 100 : ℝ)
        convert hmul using 1
        dsimp only [u']; ring
      have hg_deriv : ∀ c : ℝ, HasDerivAt g (g' c) c := fun c ↦ by
        have hrpow := (hu_deriv c).rpow_const (p := (-4 : ℝ)) (Or.inl (hu_pos c).ne')
        rw [show (-4 : ℝ) - 1 = -5 by norm_num] at hrpow
        convert hrpow using 1
        dsimp only [g']; ring
      have hg'_deriv : ∀ c : ℝ, HasDerivAt g' (g'' c) c := fun c ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (u t) ^ (-5 : ℝ))
            (20 * (u c) ^ (-6 : ℝ) * u' c) c := by
          have hrpow := ((hu_deriv c).rpow_const (p := (-5 : ℝ))
            (Or.inl (hu_pos c).ne')).const_mul (-4 : ℝ)
          rw [show (-5 : ℝ) - 1 = -6 by norm_num] at hrpow
          convert hrpow using 1
          ring
        have h2 : HasDerivAt u' (k * u' c) c := by
          have hlin : HasDerivAt (fun t : ℝ ↦ k * (t - c')) k c := by
            simpa using ((hasDerivAt_id c).sub_const c').const_mul k
          have hexp := (hlin.exp).const_mul (22 / 100 * k)
          convert hexp using 1
          dsimp only [u']; ring
        convert h1.mul h2 using 1
        dsimp only [g'']; ring
      have hg_eq : (fun c ↦ f (m c' / m c)) = g := by
        ext c
        dsimp only [f, g, u, k]
        rw [koval_exp_ratio_rpow c c', mul_comm (c - c') (Real.log 10 / 4)]
      rw [hg_eq]
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc c' 1)
        (fun c _ ↦ (hg_deriv c).continuousAt.continuousWithinAt)
        (fun c _ ↦ (hg_deriv c).hasDerivWithinAt)
        (fun c _ ↦ (hg'_deriv c).hasDerivWithinAt)
        fun c hc ↦ ?_
      rw [interior_Icc] at hc
      have huc_pos : 0 < u c := hu_pos c
      have hu5_eq : (u c) ^ (-5 : ℝ) = (u c) ^ (-6 : ℝ) * u c := by
        rw [← Real.rpow_add_one huc_pos.ne']
        norm_num
      have hexp_ge : 1 ≤ Real.exp (k * (c - c')) :=
        Real.one_le_exp (mul_nonneg hk_pos.le (sub_nonneg.mpr hc.1.le))
      have hu'_pos : 0 < u' c := by dsimp only [u']; positivity
      have hfactor_pos : 0 < 4 * (u c) ^ (-6 : ℝ) * k * u' c := by
        have h1 : 0 < (u c) ^ (-6 : ℝ) := Real.rpow_pos_of_pos huc_pos _
        positivity
      have hdiff_pos : 0 < 4 * (22 / 100 * Real.exp (k * (c - c'))) - 78 / 100 := by linarith
      have hg''_eq : g'' c = (4 * (u c) ^ (-6 : ℝ) * k * u' c) *
          (4 * (22 / 100 * Real.exp (k * (c - c'))) - 78 / 100) := by
        dsimp only [g'']
        rw [hu5_eq]
        dsimp only [u, u']
        ring
      rw [hg''_eq]
      exact (mul_pos hfactor_pos hdiff_pos).le
  exact ⟨zero_lt_one, hm_cd, hm_pos, hm_anti, hf_cd, hf1, hf_pos, hf_anti, hf_submul,
    hconv_right, Or.inl hf_sub_strict⟩

end ConditionD

/-! ### 2. Discrepancy 2: affine equality counterexample without strictness -/

section AffineCounterexample

/-- Reciprocal-affine viscosity $\mu(c) = (2 - c)^{-1}$ on $[0, 1]$, giving the affine Darcy
mobility $m(c) = 2 - c$ for permeability $k = 1$. -/
noncomputable def affineInvViscosity (c : ℝ) : ℝ :=
  (2 - c)⁻¹

/-- Definitional unfolding of `affineInvViscosity`. -/
theorem affineInvViscosity_def (c : ℝ) :
    affineInvViscosity c = (2 - c)⁻¹ := rfl

/-- Explicit formula `mobility 1 affineInvViscosity c = 2 - c`. -/
theorem mobility_affineInvViscosity (c : ℝ) :
    mobility 1 affineInvViscosity c = 2 - c := by
  rw [mobility_def, affineInvViscosity_def, one_div, inv_inv]

/-- Standing-assumption verification for `affineInvViscosity` and `m = mobility 1
affineInvViscosity` on `[0, 1]` (`02-ProblemStatement.tex`, line 10). -/
theorem erratum_affine_standing :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    (∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < affineInvViscosity c) ∧
      StrictMonoOn affineInvViscosity (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 affineInvViscosity (Set.Icc 0 1) ∧
      (∀ c : ℝ, m c = 2 - c) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < m c) ∧
      StrictAntiOn m (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 m (Set.Icc 0 1) := by
  intro m
  have hμ_pos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < affineInvViscosity c := fun c hc ↦ by
    rw [affineInvViscosity_def]
    exact inv_pos.mpr (by linarith [hc.2])
  have hμ_mono : StrictMonoOn affineInvViscosity (Set.Icc 0 1) := fun a _ b hb hab ↦ by
    rw [affineInvViscosity_def, affineInvViscosity_def]
    exact inv_strictAnti₀ (by linarith [hb.2]) (by linarith)
  have hμ_cd : ContDiffOn ℝ 1 affineInvViscosity (Set.Icc 0 1) := by
    have heq : affineInvViscosity = fun c : ℝ ↦ (2 - c)⁻¹ := funext affineInvViscosity_def
    rw [heq]
    exact (contDiff_const.sub contDiff_id).contDiffOn.inv fun c hc ↦
      by change 2 - c ≠ 0; linarith [hc.2]
  have hm_eq : ∀ c : ℝ, m c = 2 - c := mobility_affineInvViscosity
  have hm_pos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < m c := fun c hc ↦ by
    rw [hm_eq c]; linarith [hc.2]
  have hm_anti : StrictAntiOn m (Set.Icc 0 1) := fun a _ b _ hab ↦ by
    rw [hm_eq a, hm_eq b]; linarith
  have hm_cd : ContDiffOn ℝ 1 m (Set.Icc 0 1) :=
    mobility_contDiffOn hμ_cd fun c hc ↦ (hμ_pos c hc).ne'
  exact ⟨hμ_pos, hμ_mono, hμ_cd, hm_eq, hm_pos, hm_anti, hm_cd⟩

/-- The pair `(f, m)` with `f x = x⁻¹` and `m c = 2 - c` satisfies all non-strict assumptions
`(A)–(C)` (`02-ProblemStatement.tex`, lines 103–105), both the stated `(D)` (`line 106`) and the
repaired `(D')` (`06-New-proof.tex`, line 107), and has `derivWithin f (Set.Icc 1 2) 1 = -1`. -/
theorem erratum_affine_satisfies_ABCD :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    m 0 / m 1 = 2 ∧
      ContDiffOn ℝ 1 f (Set.Icc 1 2) ∧
      ContDiffOn ℝ 1 m (Set.Icc 0 1) ∧
      f 1 = 1 ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < f x) ∧
      StrictAntiOn f (Set.Icc 1 2) ∧
      (∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ b ∈ Set.Icc (1 : ℝ) 2,
        a * b ≤ 2 → f (a * b) ≤ f a * f b) ∧
      (∀ c' ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc 0 c') (fun c ↦ f (m c' / m c))) ∧
      (∀ c' ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc c' 1) (fun c ↦ f (m c' / m c))) ∧
      derivWithin f (Set.Icc 1 2) 1 = -1 := by
  intro m f
  have hM : m 0 / m 1 = 2 := by
    dsimp only [m]
    rw [mobility_affineInvViscosity, mobility_affineInvViscosity]
    norm_num
  have hf_cd : ContDiffOn ℝ 1 f (Set.Icc 1 2) :=
    (contDiffOn_inv (𝕜 := ℝ) (n := 1)).mono fun x hx ↦ (by linarith [hx.1] : x ≠ 0)
  have hm_cd : ContDiffOn ℝ 1 m (Set.Icc 0 1) := erratum_affine_standing.2.2.2.2.2.2
  have hf1 : f 1 = 1 := by simp [f]
  have hf_pos : ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < f x := fun x hx ↦
    inv_pos.mpr (by linarith [hx.1])
  have hf_anti : StrictAntiOn f (Set.Icc 1 2) := fun x hx y _ hxy ↦
    inv_strictAnti₀ (by linarith [hx.1]) hxy
  have hf_submul : ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ b ∈ Set.Icc (1 : ℝ) 2,
      a * b ≤ 2 → f (a * b) ≤ f a * f b := fun a _ b _ _ ↦ le_of_eq (mul_inv a b)
  have hconv_univ : ∀ c' ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ Set.univ (fun c ↦ f (m c' / m c)) := by
    intro c' _
    have hline : (fun c : ℝ ↦ f (m c' / m c)) = fun c : ℝ ↦ (2 - c) * (2 - c')⁻¹ := by
      ext c
      dsimp only [f, m]
      rw [mobility_affineInvViscosity, mobility_affineInvViscosity, inv_div, div_eq_mul_inv]
    rw [hline]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have heq : (2 - (a * x + b * y)) * (2 - c')⁻¹ =
        a * ((2 - x) * (2 - c')⁻¹) + b * ((2 - y) * (2 - c')⁻¹) := by
      calc (2 - (a * x + b * y)) * (2 - c')⁻¹
          = ((a + b) * 2 - (a * x + b * y)) * (2 - c')⁻¹ := by rw [hab, one_mul]
        _ = a * ((2 - x) * (2 - c')⁻¹) + b * ((2 - y) * (2 - c')⁻¹) := by ring
    exact le_of_eq heq
  have hconv_left : ∀ c' ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ (Set.Icc 0 c') (fun c ↦ f (m c' / m c)) :=
    fun c' hc' ↦ (hconv_univ c' hc').subset (Set.subset_univ _) (convex_Icc 0 c')
  have hconv_right : ∀ c' ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ (Set.Icc c' 1) (fun c ↦ f (m c' / m c)) :=
    fun c' hc' ↦ (hconv_univ c' hc').subset (Set.subset_univ _) (convex_Icc c' 1)
  have hderiv : derivWithin f (Set.Icc 1 2) 1 = -1 := by
    have huniq := uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 ⟨le_rfl, by norm_num⟩
    have hd : HasDerivWithinAt f (-1) (Set.Icc 1 2) 1 := by
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).hasDerivWithinAt
        (s := Set.Icc 1 2)
    exact hd.derivWithin huniq
  exact ⟨hM, hf_cd, hm_cd, hf1, hf_pos, hf_anti, hf_submul, hconv_left, hconv_right, hderiv⟩

private lemma sum_fin_sub_succ {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.castSucc - g i.succ) = g 0 - g (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_castSucc g
  have h2 := Fin.sum_univ_succ g
  linarith

private lemma affine_c_sub_pos {n : ℕ} (p : SlugPartition 0 1 n) (i : Fin (n + 1)) :
    0 < 2 - p.c i := by
  linarith [(p.c_mem_Icc i).2]

private lemma affine_tailProd_eq {n : ℕ} (p : SlugPartition 0 1 n) :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    ∀ (k : ℕ) (hk : k ≤ n),
      genKovalTailProd f m p k = (2 - p.c ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹ ^ 2 := by
  intro m f k hk
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [genKovalTailProd_zero, h0, p.c_zero]
    norm_num
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_lt hk
    let kFin : Fin n := ⟨k, hk⟩
    have hk_cs : kFin.castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
    have hk_sc : kFin.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    have hsucc := genKovalTailProd_succ f m p kFin
    rw [ih hk', ← hk_cs] at hsucc
    rw [← hk_sc, hsucc]
    dsimp only [f, m]
    rw [mobility_affineInvViscosity, mobility_affineInvViscosity, inv_div]
    have hcs_ne : 2 - p.c kFin.castSucc ≠ 0 := (affine_c_sub_pos p kFin.castSucc).ne'
    have hsc_ne : 2 - p.c kFin.succ ≠ 0 := (affine_c_sub_pos p kFin.succ).ne'
    field_simp [hcs_ne, hsc_ne]

/-- For the affine-mobility counterexample, EVERY `n`-partition (`n ≥ 1`) gives admissible
equality switching times and constant boundary volume `1 / 2`, so EVERY no-breakthrough
`n`-configuration has polymer volume at least `1 / 2`. -/
theorem erratum_affine_boundaryVolume_eq_half {n : ℕ} (hn : 1 ≤ n) :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    (∀ p : SlugPartition 0 1 n,
      (∀ j : Fin n,
        1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1) =
          1 / ((2 - p.c j.castSucc) * (2 - p.c j.succ))) ∧
      0 < equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p 1 ∧
      (∀ j : Fin n,
        equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p j.val ≤
          equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1)) ∧
      equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p n ≤ 1 ∧
      boundaryVolume (genKovalFrontVel f m) (genKovalBackVel f m) p = 1 / 2) ∧
    (∀ cfg : SlugConfig 0 1 n,
      NoBreakthrough (genKovalFrontVel f m) (genKovalBackVel f m) cfg →
        (1 : ℝ) / 2 ≤ cfg.polymerVolume) := by
  intro m f
  let vf := genKovalFrontVel f m
  let vb := genKovalBackVel f m
  have hpart : ∀ p : SlugPartition 0 1 n,
      (∀ j : Fin n,
        1 - equalityCumulTime vf vb p (j.val + 1) =
          1 / ((2 - p.c j.castSucc) * (2 - p.c j.succ))) ∧
      0 < equalityCumulTime vf vb p 1 ∧
      (∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1)) ∧
      equalityCumulTime vf vb p n ≤ 1 ∧
      boundaryVolume vf vb p = 1 / 2 := by
    intro p
    have hT : ∀ j : Fin n,
        1 - equalityCumulTime vf vb p (j.val + 1) =
          1 / ((2 - p.c j.castSucc) * (2 - p.c j.succ)) := by
      intro j
      rw [genKoval_equalityCumulTime_succ f m p j, affine_tailProd_eq p j.val j.isLt.le]
      dsimp only [f, m]
      rw [mobility_affineInvViscosity, mobility_affineInvViscosity, inv_div]
      have hcs_eq : p.c ⟨j.val, Nat.lt_succ_of_le j.isLt.le⟩ = p.c j.castSucc := rfl
      have hcs_ne : 2 - p.c j.castSucc ≠ 0 := (affine_c_sub_pos p j.castSucc).ne'
      have hsc_ne : 2 - p.c j.succ ≠ 0 := (affine_c_sub_pos p j.succ).ne'
      rw [hcs_eq]
      field_simp [hcs_ne, hsc_ne]
    have hpos1 : 0 < equalityCumulTime vf vb p 1 := by
      let j0 : Fin n := ⟨0, hn⟩
      have hT0 := hT j0
      have hcs0 : p.c j0.castSucc = 1 := p.c_zero
      have hlt1 : p.c j0.succ < 1 := by
        simpa [hcs0] using p.strictAnti_c j0.castSucc_lt_succ
      have hden_gt : 1 < (2 - p.c j0.castSucc) * (2 - p.c j0.succ) := by
        rw [hcs0]; linarith
      have hdiv_lt : 1 / ((2 - p.c j0.castSucc) * (2 - p.c j0.succ)) < 1 :=
        (div_lt_one (by linarith)).mpr hden_gt
      change 0 < equalityCumulTime vf vb p (j0.val + 1)
      linarith
    have hmono : ∀ j : Fin n,
        equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1) := by
      intro j
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · rw [hj0, equalityCumulTime_zero]
        exact hpos1.le
      · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        let kFin : Fin n := ⟨k, by have := j.isLt; omega⟩
        have hk_succ : kFin.succ = j.castSucc := Fin.ext (by simp [kFin, hk_eq])
        have hTk : 1 - equalityCumulTime vf vb p j.val =
            1 / ((2 - p.c kFin.castSucc) * (2 - p.c kFin.succ)) := by
          simpa [kFin, hk_eq] using hT kFin
        have hTj := hT j
        have h1 : 0 < 2 - p.c kFin.castSucc := affine_c_sub_pos p kFin.castSucc
        have h2 : 0 < 2 - p.c j.castSucc := affine_c_sub_pos p j.castSucc
        have h3 : 0 < 2 - p.c j.succ := affine_c_sub_pos p j.succ
        have hlt : p.c j.succ < p.c kFin.castSucc := by
          refine p.strictAnti_c ?_
          rw [Fin.lt_def]
          simp [kFin, hk_eq]
        have hle1 : 2 - p.c kFin.castSucc ≤ 2 - p.c j.succ := by linarith
        have hprod_le : (2 - p.c kFin.castSucc) * (2 - p.c j.castSucc) ≤
            (2 - p.c j.castSucc) * (2 - p.c j.succ) := by nlinarith
        have hdiv_le : 1 / ((2 - p.c j.castSucc) * (2 - p.c j.succ)) ≤
            1 / ((2 - p.c kFin.castSucc) * (2 - p.c kFin.succ)) := by
          rw [hk_succ]
          exact one_div_le_one_div_of_le (mul_pos h1 h2) hprod_le
        linarith
    have hle_n : equalityCumulTime vf vb p n ≤ 1 := by
      let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hTlast := hT jlast
      have hjval : jlast.val + 1 = n := Nat.sub_add_cancel hn
      rw [hjval] at hTlast
      have hpos_den : 0 < (2 - p.c jlast.castSucc) * (2 - p.c jlast.succ) :=
        mul_pos (affine_c_sub_pos p jlast.castSucc) (affine_c_sub_pos p jlast.succ)
      have hdiv_pos : 0 < 1 / ((2 - p.c jlast.castSucc) * (2 - p.c jlast.succ)) :=
        one_div_pos.mpr hpos_den
      linarith
    have hvol : boundaryVolume vf vb p = 1 / 2 := by
      rw [boundaryVolume_def, add_zero]
      have hterm : ∀ j : Fin n,
          (p.c j.castSucc - p.c j.succ) * equalityCumulTime vf vb p (j.val + 1) =
            (p.c j.castSucc - p.c j.succ) -
              ((2 - p.c j.castSucc)⁻¹ - (2 - p.c j.succ)⁻¹) := fun j ↦ by
        have hTj := hT j
        have heq_T : equalityCumulTime vf vb p (j.val + 1) =
            1 - 1 / ((2 - p.c j.castSucc) * (2 - p.c j.succ)) := by linarith
        rw [heq_T]
        have hcs_ne : 2 - p.c j.castSucc ≠ 0 := (affine_c_sub_pos p j.castSucc).ne'
        have hsc_ne : 2 - p.c j.succ ≠ 0 := (affine_c_sub_pos p j.succ).ne'
        field_simp [hcs_ne, hsc_ne]
        ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
        sum_fin_sub_succ p.c, sum_fin_sub_succ (fun i ↦ (2 - p.c i)⁻¹), p.c_zero, p.c_last]
      norm_num
    exact ⟨hT, hpos1, hmono, hle_n, hvol⟩
  refine ⟨hpart, fun cfg hnb ↦ ?_⟩
  have hvf_pos : ∀ j : Fin n, 0 < vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ) := by
    intro j
    dsimp only [vf, f, m]
    rw [genKovalFrontVel_def, mobility_affineInvViscosity, mobility_affineInvViscosity,
      inv_div, one_div, inv_div]
    exact div_pos (affine_c_sub_pos cfg.partition j.succ)
      (affine_c_sub_pos cfg.partition j.castSucc)
  have hvb_pos : ∀ j : Fin n, 0 < vb (cfg.partition.c j.castSucc) (cfg.partition.c j.succ) := by
    intro j
    dsimp only [vb, f, m]
    rw [genKovalBackVel_def, mobility_affineInvViscosity, mobility_affineInvViscosity, inv_div]
    exact div_pos (affine_c_sub_pos cfg.partition j.castSucc)
      (affine_c_sub_pos cfg.partition j.succ)
  have hle := boundaryVolume_le_polymerVolume cfg hnb hvf_pos hvb_pos
  rw [(hpart cfg.partition).2.2.2.2] at hle
  exact hle

/-- Explicit `n`-slug partition of `[0, 1]` with `c 0 = 1`, `c 1 = 1 / 2` (for `n ≥ 2`), and
uniform subdivision of `[0, 1 / 2]` across indices `1 .. n`. -/
noncomputable def erratumAffinePartition (n : ℕ) (hn : 1 ≤ n) : SlugPartition 0 1 n where
  c i :=
    if n = 1 then
      if i.val = 0 then 1 else 0
    else if i.val = 0 then 1
    else (1 / 2 : ℝ) * (1 - ((i.val - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
  c_zero := by simp
  c_last := by
    rw [Fin.val_last]
    split_ifs with h1 h0
    · omega
    · rfl
    · omega
    · have hn_sub : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hn_sub]
      ring
  strictAnti_c := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    dsimp only
    by_cases h1 : n = 1
    · simp only [h1, ↓reduceIte]
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
        simp only [hi0, hj0, ↓reduceIte]
      · omega
      · norm_num
      · omega
      · have hj_lt := j.isLt; omega
    · simp only [h1, ↓reduceIte]
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
        simp only [hi0, hj0, ↓reduceIte]
      · omega
      · have hdiv_nn : 0 ≤ ((j.val - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hn1_pos.le
        linarith
      · omega
      · have hi_ge : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        have hnum_lt : ((i.val - 1 : ℕ) : ℝ) < ((j.val - 1 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (by omega)
        have hdiv_lt : ((i.val - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) <
            ((j.val - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) :=
          div_lt_div_of_pos_right hnum_lt hn1_pos
        linarith

/-- Definitional unfolding of `(erratumAffinePartition n hn).c`. -/
theorem erratumAffinePartition_def (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (erratumAffinePartition n hn).c i =
      if n = 1 then
        if i.val = 0 then 1 else 0
      else if i.val = 0 then 1
      else (1 / 2 : ℝ) * (1 - ((i.val - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem erratumAffinePartition_c_one {n : ℕ} (hn : 2 ≤ n) :
    (erratumAffinePartition n (Nat.le_of_lt hn)).c ⟨1, Nat.succ_lt_succ (by omega)⟩ =
      1 / 2 := by
  rw [erratumAffinePartition_def]
  have hne1 : n ≠ 1 := by omega
  simp [hne1]

/-- Boundary-equality `n`-configuration associated with `erratumAffinePartition n hn` for
`f x = x⁻¹` and `m = mobility 1 affineInvViscosity`. -/
noncomputable def erratumAffineConfig (n : ℕ) (hn : 1 ≤ n) : SlugConfig 0 1 n :=
  let m : ℝ → ℝ := mobility 1 affineInvViscosity
  let f : ℝ → ℝ := fun x ↦ x⁻¹
  let hadm := (erratum_affine_boundaryVolume_eq_half hn).1 (erratumAffinePartition n hn)
  mkEqualityConfig (genKovalFrontVel f m) (genKovalBackVel f m)
    (erratumAffinePartition n hn) hn hadm.2.1 hadm.2.2.1 hadm.2.2.2.1

/-- Definitional unfolding of `erratumAffineConfig`. -/
theorem erratumAffineConfig_def (n : ℕ) (hn : 1 ≤ n) :
    erratumAffineConfig n hn =
      let m : ℝ → ℝ := mobility 1 affineInvViscosity
      let f : ℝ → ℝ := fun x ↦ x⁻¹
      let hadm := (erratum_affine_boundaryVolume_eq_half hn).1 (erratumAffinePartition n hn)
      mkEqualityConfig (genKovalFrontVel f m) (genKovalBackVel f m)
        (erratumAffinePartition n hn) hn hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 := rfl

@[simp, grind =]
theorem partition_erratumAffineConfig (n : ℕ) (hn : 1 ≤ n) :
    (erratumAffineConfig n hn).partition = erratumAffinePartition n hn := by
  rw [erratumAffineConfig_def]
  exact partition_mkEqualityConfig _ _ _ _ _ _ _

/-- Every `erratumAffineConfig n hn` (`n ≥ 1`) is an optimal `n`-configuration with constant
polymer volume `1 / 2`. -/
theorem erratum_affine_all_optimal :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m)
        (erratumAffineConfig n hn) ∧
      (erratumAffineConfig n hn).polymerVolume = 1 / 2 := by
  intro m f n hn
  have hadm := (erratum_affine_boundaryVolume_eq_half hn).1 (erratumAffinePartition n hn)
  have hvol : (erratumAffineConfig n hn).polymerVolume = 1 / 2 := by
    rw [erratumAffineConfig_def, mkEqualityConfig_polymerVolume]
    exact hadm.2.2.2.2
  refine ⟨⟨?_, ?_⟩, hvol⟩
  · rw [erratumAffineConfig_def]
    refine mkEqualityConfig_noBreakthrough _ _ _ _ _ _ _ fun j ↦ ?_
    dsimp only [f, m]
    rw [genKovalFrontVel_def, mobility_affineInvViscosity, mobility_affineInvViscosity,
      inv_div, one_div, inv_div]
    exact (div_pos (affine_c_sub_pos _ j.succ) (affine_c_sub_pos _ j.castSucc)).ne'
  · intro cfg' hnb'
    rw [hvol]
    exact (erratum_affine_boundaryVolume_eq_half hn).2 cfg' hnb'

/-- Counterexample to the uniform volume-gain step when strictness `hstrict` is omitted: no
`(n + 1)`-configuration satisfying `NoBreakthrough` achieves strictly smaller polymer volume than
`erratumAffineConfig n hn`. -/
theorem erratum_affine_refutes_lm2 :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    ∀ n (hn : 1 ≤ n), ∀ cfg' : SlugConfig 0 1 (n + 1),
      NoBreakthrough (genKovalFrontVel f m) (genKovalBackVel f m) cfg' →
        (erratumAffineConfig n hn).polymerVolume ≤ cfg'.polymerVolume := by
  intro m f n hn cfg' hnb'
  rw [(erratum_affine_all_optimal n hn).2]
  exact (erratum_affine_boundaryVolume_eq_half (Nat.le_trans hn (Nat.le_succ n))).2 cfg' hnb'

/-- Counterexample to partition mesh decay when strictness `hstrict` is omitted: the optimal
family `erratumAffineConfig` has partition mesh bounded below by `1 / 2` for all `n`, so
`partitionMesh` does not tend to `0`. -/
theorem erratum_affine_refutes_lm3 :
    ¬ Tendsto
      (fun n : ℕ ↦ (erratumAffineConfig (n + 1) (Nat.succ_pos n)).partition.partitionMesh)
      atTop (𝓝 0) := by
  intro htend
  have hhalf_le : ∀ n : ℕ,
      (1 / 2 : ℝ) ≤ (erratumAffineConfig (n + 1) (Nat.succ_pos n)).partition.partitionMesh := by
    intro n
    rw [partition_erratumAffineConfig]
    let p := erratumAffinePartition (n + 1) (Nat.succ_pos n)
    let j0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    have hgap := p.sub_le_partitionMesh j0
    have h0 : p.c j0.castSucc = 1 := p.c_zero
    have h1 : p.c j0.succ ≤ 1 / 2 := by
      cases n with
      | zero =>
        have hlast : j0.succ = Fin.last 1 := Fin.ext (by simp [j0])
        rw [hlast, p.c_last]
        norm_num
      | succ k =>
        have hc1 := erratumAffinePartition_c_one (n := k + 2) (by omega)
        have hidx : j0.succ = ⟨1, Nat.succ_lt_succ (by omega)⟩ := Fin.ext (by simp [j0])
        rw [hidx]
        exact hc1.le
    linarith
  have hev := (tendsto_order.mp htend).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  linarith [hN N le_rfl, hhalf_le N]

/-- Counterexample to convergence toward the limiting profile formula when strictness `hstrict` is
omitted: for every `n ≥ 1`, `(erratumAffineConfig (n + 1) _).injectionProfile (3 / 4) = 1 / 3`,
whereas the formula at `β = 2` evaluates to `9 / 25 ≠ 1 / 3`. -/
theorem erratum_affine_refutes_main_theorem :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    (∀ n : ℕ, 1 ≤ n →
      (erratumAffineConfig (n + 1) (Nat.succ_pos n)).injectionProfile (3 / 4) = 1 / 3) ∧
    limitingProfile m 1 2 (3 / 4) = 9 / 25 ∧
    ¬ Tendsto
      (fun n : ℕ ↦ (erratumAffineConfig (n + 1) (Nat.succ_pos n)).injectionProfile (3 / 4))
      atTop (𝓝 (limitingProfile m 1 2 (3 / 4))) := by
  intro m
  have hprof : ∀ n : ℕ, 1 ≤ n →
      (erratumAffineConfig (n + 1) (Nat.succ_pos n)).injectionProfile (3 / 4) = 1 / 3 := by
    intro n hn
    let cfg := erratumAffineConfig (n + 1) (Nat.succ_pos n)
    let j0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    have hc_hi : (3 / 4 : ℝ) < cfg.partition.c j0.castSucc := by
      have h0 : cfg.partition.c j0.castSucc = 1 := cfg.partition.c_zero
      linarith
    have hc_lo : cfg.partition.c j0.succ ≤ (3 / 4 : ℝ) := by
      rw [partition_erratumAffineConfig]
      have hc1 := erratumAffinePartition_c_one (n := n + 1) (by omega)
      have hidx : j0.succ = ⟨1, Nat.succ_lt_succ (by omega)⟩ := Fin.ext (by simp [j0])
      rw [hidx, hc1]
      norm_num
    dsimp only [cfg] at hc_lo hc_hi ⊢
    rw [cfg.injectionProfile_eq_of_mem_Ico hc_lo hc_hi]
    dsimp only [cfg]
    rw [erratumAffineConfig_def, cumulTime_mkEqualityConfig _ _ _ _ _ _ _ (Nat.succ_pos n)]
    have hT := ((erratum_affine_boundaryVolume_eq_half (Nat.succ_pos n)).1
      (erratumAffinePartition (n + 1) (Nat.succ_pos n))).1 j0
    have hcs : (erratumAffinePartition (n + 1) (Nat.succ_pos n)).c j0.castSucc = 1 :=
      (erratumAffinePartition (n + 1) (Nat.succ_pos n)).c_zero
    have hsc : (erratumAffinePartition (n + 1) (Nat.succ_pos n)).c j0.succ = 1 / 2 := by
      have hidx : j0.succ = ⟨1, Nat.succ_lt_succ (by omega)⟩ := Fin.ext (by simp [j0])
      rw [hidx]
      exact erratumAffinePartition_c_one (by omega)
    rw [hcs, hsc] at hT
    change equalityCumulTime _ _ _ (j0.val + 1) = 1 / 3
    linarith
  have hlim_val : limitingProfile m 1 2 (3 / 4) = 9 / 25 := by
    rw [limitingProfile_def]
    dsimp only [m]
    rw [mobility_affineInvViscosity, mobility_affineInvViscosity]
    norm_num
  refine ⟨hprof, hlim_val, fun htend ↦ ?_⟩
  have htend_third : Tendsto
      (fun n : ℕ ↦ (erratumAffineConfig (n + 1) (Nat.succ_pos n)).injectionProfile (3 / 4))
      atTop (𝓝 (1 / 3)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hprof n hn).symm⟩)
  have heq := tendsto_nhds_unique htend htend_third
  rw [hlim_val] at heq
  norm_num at heq

/-- Sharpness of `IsGenKovalPair`: `f x = x⁻¹` and `m c = 2 - c` satisfy every hypothesis of
`IsGenKovalPair` except `hstrict`, hence `¬ IsGenKovalPair 0 1 f m`. -/
theorem erratum_affine_not_isGenKovalPair :
    let m : ℝ → ℝ := mobility 1 affineInvViscosity
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    ¬ IsGenKovalPair 0 1 f m := by
  intro m f hpair
  exact erratum_affine_refutes_lm3
    (genKoval_partitionMesh_tendsto_zero hpair erratumAffineConfig
      fun n hn ↦ (erratum_affine_all_optimal n hn).1)

end AffineCounterexample

end Papers.arxiv_2012_03114
