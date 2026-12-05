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

import PaperLib.Analysis.Calculus.RadialPotential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Mixing-Zone Models: Koval, Todd–Longstaff, Naive Koval, and Nonconvex Counterexample

Formalization of the empirical mixing-zone models (Koval, Todd–Longstaff, and naive Koval),
Claridge's exponent specialization of the limiting injection profile theorem, and the nonconvexity
counterexample for the Todd–Longstaff model from Sections 2–4 of F. Bakharev, A. Enin,
K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov, *Optimal polymer slugs injection profiles*
(`arXiv:2012.03114`).

## Main declarations

* `Papers.arxiv_2012_03114.kovalFn`, `Papers.arxiv_2012_03114.toddLongstaffFn`,
  `Papers.arxiv_2012_03114.naiveKovalFn`: velocity laws
  $f_K(x) = (\alpha x^{1/4} + 1 - \alpha)^{-4}$, $f_{TL}(x) = x^{-\omega}$, and
  $f_{NK}(x) = x^{-1}$, with normalization, positivity, strict monotonicity, $C^1$ regularity,
  derivatives at $1$, and (strict) submultiplicativity / multiplicativity
  (`02-ProblemStatement.tex`, lines 108–116).
* `Papers.arxiv_2012_03114.koval_isGenKovalPair`, `Papers.arxiv_2012_03114.koval_exponent_eq`,
  `Papers.arxiv_2012_03114.koval_claridge_exponent_eq`,
  `Papers.arxiv_2012_03114.koval_exists_isOptimalConfig`,
  `Papers.arxiv_2012_03114.koval_tendsto_limitingProfile`,
  `Papers.arxiv_2012_03114.koval_tendsto_limitingProfile_of_viscosity`: generalized Koval
  instantiation and limiting exponent $\beta = 2\alpha$ (and Claridge's value $\beta = 0.44$ at
  $\alpha = 0.22$).
* `Papers.arxiv_2012_03114.toddLongstaff_convexOn_ratio_of_convexOn_rpow`,
  `Papers.arxiv_2012_03114.toddLongstaff_strictConvexOn_ratio_of_strictConvexOn_rpow`,
  `Papers.arxiv_2012_03114.toddLongstaff_strictConvexOn_rpow_of_viscosity`,
  `Papers.arxiv_2012_03114.toddLongstaff_isGenKovalPair`,
  `Papers.arxiv_2012_03114.toddLongstaff_exponent_eq`,
  `Papers.arxiv_2012_03114.toddLongstaff_exists_isOptimalConfig`,
  `Papers.arxiv_2012_03114.toddLongstaff_tendsto_limitingProfile`,
  `Papers.arxiv_2012_03114.toddLongstaff_tendsto_limitingProfile_of_viscosity`: Todd–Longstaff
  instantiation under strict convexity of $m^\omega$ (equivalently $\mu^{-\omega}$) and limiting
  exponent $\beta = 2\omega$.
* `Papers.arxiv_2012_03114.naiveKoval_isGenKovalPair`,
  `Papers.arxiv_2012_03114.naiveKoval_exponent_eq`,
  `Papers.arxiv_2012_03114.naiveKoval_exists_isOptimalConfig`,
  `Papers.arxiv_2012_03114.naiveKoval_tendsto_limitingProfile`,
  `Papers.arxiv_2012_03114.naiveKoval_tendsto_limitingProfile_of_viscosity`: naive Koval
  ($\omega = 1$) specialization with limiting exponent $\beta = 2$.
* `Papers.arxiv_2012_03114.nonconvexTLViscosity`,
  `Papers.arxiv_2012_03114.nonconvexTL_not_convexOn`,
  `Papers.arxiv_2012_03114.nonconvexTL_one_boundaryVolume`,
  `Papers.arxiv_2012_03114.nonconvexTL_exists_optimal_one`,
  `Papers.arxiv_2012_03114.nonconvexTL_two_boundaryVolume`,
  `Papers.arxiv_2012_03114.nonconvexTL_two_strictly_worse_than_one`,
  `Papers.arxiv_2012_03114.nonconvexTL_not_exists_isOptimalConfig`: explicit counterexample
  $\mu(c) = (1 + c^3)^{3/2}$ at $\omega = 2/3$ where $m^\omega(c) = (1 + c^3)^{-1}$ fails
  convexity, every feasible $2$-configuration has volume strictly above $1/2$, and no optimal
  $2$-configuration exists.
* `Papers.arxiv_2012_03114.koval_toddLongstaff_linearViscosity_witness`: intended-domain
  non-vacuity check instantiating both Koval and Todd–Longstaff models on $\mu(c) = 1 + 9c$ over
  $[0, 1]$ (`05-NumericalSolution.tex`, lines 30, 58).

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 108–129`):
  - `lines 108–116`: `kovalFn`, `toddLongstaffFn`, `naiveKovalFn` and their analytic properties.
  - `lines 120–129`, `\label{02-main_theorem}`: `koval_*`, `toddLongstaff_*`, `naiveKoval_*`
    theorems and Claridge exponent `koval_claridge_exponent_eq`.
* `06-New-proof.tex`, Section 3 (`lines 139–155`):
  - `\label{rm-m-nonconvex}`: `nonconvexTLViscosity`, `nonconvexTL_not_convexOn`,
    `nonconvexTL_one_boundaryVolume`, `nonconvexTL_exists_optimal_one`,
    `nonconvexTL_two_boundaryVolume`, `nonconvexTL_two_strictly_worse_than_one`,
    `nonconvexTL_not_exists_isOptimalConfig`.
* `05-NumericalSolution.tex`, Section 4 (`lines 30, 58`):
  - `koval_toddLongstaff_linearViscosity_witness`.

## Formalization Notes

* In `06-New-proof.tex`, line 144, the remark writes $\tilde{c} \in
  (c_1, c_2)$ despite the decreasing partition convention $c_1 > c_2$ of Section 2 (`line 19`),
  and states informally that any $2$-configuration is less optimal than a $1$-configuration. On
  $[c_{\min}, c_{\max}] = [0, 1]$, we verify both the exact volume $1/2$ of the unique optimal
  $1$-configuration and that every feasible $2$-configuration has polymer volume strictly greater
  than $1/2$ while approaching $1/2$ as $c_1 \to 1^-$, so no optimal $2$-configuration exists.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_03114

/-! ### 1. Model velocity laws: Koval, Todd–Longstaff, and naive Koval -/

section ModelVelocityLaws

private lemma rpow_lt_rpow_of_neg {x y q : ℝ} (hx : 0 < x) (hxy : x < y) (hq : q < 0) :
    y ^ q < x ^ q := by
  have hp : x ^ (-q) < y ^ (-q) := Real.rpow_lt_rpow hx.le hxy (neg_pos.mpr hq)
  rw [show q = -(-q) by ring, Real.rpow_neg hx.le, Real.rpow_neg (hx.trans hxy).le]
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (hx.trans hxy) (-q))
    (Real.rpow_pos_of_pos hx (-q))).mpr hp

private lemma rpow_le_rpow_of_neg {x y q : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hq : q ≤ 0) :
    y ^ q ≤ x ^ q := by
  have hp : x ^ (-q) ≤ y ^ (-q) := Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hq)
  rw [show q = -(-q) by ring, Real.rpow_neg hx.le, Real.rpow_neg (lt_of_lt_of_le hx hxy).le]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hx hxy) (-q))
    (Real.rpow_pos_of_pos hx (-q))).mpr hp

/-- Koval empirical velocity law $f_K(x) = (\alpha x^{1/4} + (1 - \alpha))^{-4}$
(`02-ProblemStatement.tex`, line 111). -/
noncomputable def kovalFn (α x : ℝ) : ℝ :=
  (α * x ^ ((1 : ℝ) / 4) + (1 - α)) ^ (-4 : ℝ)

/-- Definitional unfolding of `kovalFn`. -/
theorem kovalFn_def (α x : ℝ) :
    kovalFn α x = (α * x ^ ((1 : ℝ) / 4) + (1 - α)) ^ (-4 : ℝ) := rfl

@[simp, grind =]
theorem kovalFn_one (α : ℝ) : kovalFn α 1 = 1 := by simp [kovalFn_def]

private lemma kovalBase_ge_one {α x : ℝ} (hα0 : 0 ≤ α) (hx : 1 ≤ x) :
    1 ≤ α * x ^ ((1 : ℝ) / 4) + (1 - α) := by
  nlinarith [Real.one_le_rpow hx (by positivity : (0 : ℝ) ≤ 1 / 4)]

/-- Positivity of `kovalFn α x` for `0 ≤ α ≤ 1` and `1 ≤ x`. -/
theorem kovalFn_pos {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 1 ≤ x) :
    0 < kovalFn α x := by
  rw [kovalFn_def]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · norm_num
  · have hxp : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by positivity)
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    exact Real.rpow_pos_of_pos (by nlinarith) _

/-- Strict antitone monotonicity of `kovalFn α` on `[1, ∞)` for `0 < α ≤ 1`. -/
theorem kovalFn_strictAntiOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictAntiOn (kovalFn α) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hxp : x ^ ((1 : ℝ) / 4) < y ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (le_trans zero_le_one hx) hxy (by positivity)
  have hbase_lt : α * x ^ ((1 : ℝ) / 4) + (1 - α) < α * y ^ ((1 : ℝ) / 4) + (1 - α) := by
    nlinarith
  have hbase_pos : 0 < α * x ^ ((1 : ℝ) / 4) + (1 - α) := by
    have : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx (by positivity)
    nlinarith
  rw [kovalFn_def, kovalFn_def]
  exact rpow_lt_rpow_of_neg hbase_pos hbase_lt (by norm_num)

/-- $C^1$ regularity of `kovalFn α` on `[1, M]` for `0 ≤ α`. -/
theorem kovalFn_contDiffOn {α M : ℝ} (hα0 : 0 ≤ α) :
    ContDiffOn ℝ 1 (kovalFn α) (Set.Icc 1 M) := by
  have hrpow : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) (Set.Icc 1 M) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ (by linarith [hx.1] : x ≠ 0)
  have hbase : ContDiffOn ℝ 1 (fun x : ℝ ↦ α * x ^ ((1 : ℝ) / 4) + (1 - α)) (Set.Icc 1 M) :=
    (contDiffOn_const.mul hrpow).add contDiffOn_const
  exact hbase.rpow_const_of_ne fun x hx ↦
    (lt_of_lt_of_le zero_lt_one (kovalBase_ge_one hα0 hx.1)).ne'

/-- Derivative of `kovalFn α` at `1` within `[1, M]` equals `-α` for `1 < M`. -/
theorem kovalFn_derivWithin_one {α M : ℝ} (hM : 1 < M) :
    derivWithin (kovalFn α) (Set.Icc 1 M) 1 = -α := by
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) ((1 : ℝ) / 4) 1 := by
    have hd := (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero) (p := (1 : ℝ) / 4)
    simpa using hd
  have hd_base : HasDerivAt (fun x : ℝ ↦ α * x ^ ((1 : ℝ) / 4) + (1 - α)) (α / 4) 1 := by
    convert (hd_pow.const_mul α).add (hasDerivAt_const (1 : ℝ) (1 - α)) using 1
    ring
  have hval : α * (1 : ℝ) ^ ((1 : ℝ) / 4) + (1 - α) = 1 := by norm_num
  have hd_outer : HasDerivAt (fun y : ℝ ↦ y ^ (-4 : ℝ)) (-4)
      (α * (1 : ℝ) ^ ((1 : ℝ) / 4) + (1 - α)) := by
    rw [hval]
    have hd := (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero) (p := (-4 : ℝ))
    simpa using hd
  have hd_comp : HasDerivAt (kovalFn α) (-α) 1 := by
    rw [show kovalFn α = (fun y : ℝ ↦ y ^ (-4 : ℝ)) ∘
        (fun x : ℝ ↦ α * x ^ ((1 : ℝ) / 4) + (1 - α)) from rfl]
    convert hd_outer.comp 1 hd_base using 1
    ring
  exact hd_comp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hM 1 ⟨le_rfl, hM.le⟩)

private lemma kovalBase_mul_le {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (α * a ^ ((1 : ℝ) / 4) + (1 - α)) * (α * b ^ ((1 : ℝ) / 4) + (1 - α)) ≤
      α * (a * b) ^ ((1 : ℝ) / 4) + (1 - α) := by
  have hap : 1 ≤ a ^ ((1 : ℝ) / 4) := Real.one_le_rpow ha (by positivity)
  have hbp : 1 ≤ b ^ ((1 : ℝ) / 4) := Real.one_le_rpow hb (by positivity)
  rw [Real.mul_rpow (le_trans zero_le_one ha) (le_trans zero_le_one hb)]
  have hdiff : (α * a ^ ((1 : ℝ) / 4) + (1 - α)) * (α * b ^ ((1 : ℝ) / 4) + (1 - α)) -
      (α * (a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) + (1 - α)) =
      -α * (1 - α) * (a ^ ((1 : ℝ) / 4) - 1) * (b ^ ((1 : ℝ) / 4) - 1) := by ring
  have hprod_nn : 0 ≤ α * (1 - α) * (a ^ ((1 : ℝ) / 4) - 1) * (b ^ ((1 : ℝ) / 4) - 1) := by
    positivity
  linarith

/-- Submultiplicativity of `kovalFn α` for `0 ≤ α ≤ 1` and `1 ≤ a, b`. -/
theorem kovalFn_submul {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    kovalFn α (a * b) ≤ kovalFn α a * kovalFn α b := by
  have hba_pos : 0 < α * a ^ ((1 : ℝ) / 4) + (1 - α) :=
    lt_of_lt_of_le zero_lt_one (kovalBase_ge_one hα0 ha)
  have hbb_pos : 0 < α * b ^ ((1 : ℝ) / 4) + (1 - α) :=
    lt_of_lt_of_le zero_lt_one (kovalBase_ge_one hα0 hb)
  have hle := kovalBase_mul_le hα0 hα1 ha hb
  rw [kovalFn_def, kovalFn_def, kovalFn_def, ← Real.mul_rpow hba_pos.le hbb_pos.le]
  exact rpow_le_rpow_of_neg (mul_pos hba_pos hbb_pos) hle (by norm_num)

/-- Strict submultiplicativity of `kovalFn α` for `0 < α < 1` and `1 < a, b`. -/
theorem kovalFn_strict_submul {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 1 < a) (hb : 1 < b) :
    kovalFn α (a * b) < kovalFn α a * kovalFn α b := by
  have hba_pos : 0 < α * a ^ ((1 : ℝ) / 4) + (1 - α) :=
    lt_of_lt_of_le zero_lt_one (kovalBase_ge_one hα0.le ha.le)
  have hbb_pos : 0 < α * b ^ ((1 : ℝ) / 4) + (1 - α) :=
    lt_of_lt_of_le zero_lt_one (kovalBase_ge_one hα0.le hb.le)
  have hap : 1 < a ^ ((1 : ℝ) / 4) := Real.one_lt_rpow ha (by positivity)
  have hbp : 1 < b ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hb (by positivity)
  have hlt : (α * a ^ ((1 : ℝ) / 4) + (1 - α)) * (α * b ^ ((1 : ℝ) / 4) + (1 - α)) <
      α * (a * b) ^ ((1 : ℝ) / 4) + (1 - α) := by
    rw [Real.mul_rpow (le_trans zero_le_one ha.le) (le_trans zero_le_one hb.le)]
    have hdiff : (α * a ^ ((1 : ℝ) / 4) + (1 - α)) * (α * b ^ ((1 : ℝ) / 4) + (1 - α)) -
        (α * (a ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) + (1 - α)) =
        -α * (1 - α) * (a ^ ((1 : ℝ) / 4) - 1) * (b ^ ((1 : ℝ) / 4) - 1) := by ring
    have hpos : 0 < α * (1 - α) * (a ^ ((1 : ℝ) / 4) - 1) * (b ^ ((1 : ℝ) / 4) - 1) :=
      mul_pos (mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (sub_pos.mpr hap)) (sub_pos.mpr hbp)
    linarith
  rw [kovalFn_def, kovalFn_def, kovalFn_def, ← Real.mul_rpow hba_pos.le hbb_pos.le]
  exact rpow_lt_rpow_of_neg (mul_pos hba_pos hbb_pos) hlt (by norm_num)

/-- Todd–Longstaff empirical velocity law $f_{TL}(x) = x^{-\omega}$
(`02-ProblemStatement.tex`, line 112). -/
noncomputable def toddLongstaffFn (ω x : ℝ) : ℝ :=
  x ^ (-ω)

/-- Definitional unfolding of `toddLongstaffFn`. -/
theorem toddLongstaffFn_def (ω x : ℝ) : toddLongstaffFn ω x = x ^ (-ω) := rfl

@[simp, grind =]
theorem toddLongstaffFn_one (ω : ℝ) : toddLongstaffFn ω 1 = 1 := by simp [toddLongstaffFn_def]

/-- Positivity of `toddLongstaffFn ω x` for `0 < x`. -/
theorem toddLongstaffFn_pos {ω x : ℝ} (hx : 0 < x) : 0 < toddLongstaffFn ω x :=
  Real.rpow_pos_of_pos hx (-ω)

/-- Strict antitone monotonicity of `toddLongstaffFn ω` on `(0, ∞)` for `0 < ω`. -/
theorem toddLongstaffFn_strictAntiOn {ω : ℝ} (hω : 0 < ω) :
    StrictAntiOn (toddLongstaffFn ω) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hω)

/-- $C^1$ regularity of `toddLongstaffFn ω` on `[1, M]`. -/
theorem toddLongstaffFn_contDiffOn (ω M : ℝ) :
    ContDiffOn ℝ 1 (toddLongstaffFn ω) (Set.Icc 1 M) := by
  rw [show toddLongstaffFn ω = fun x : ℝ ↦ x ^ (-ω) from funext (toddLongstaffFn_def ω)]
  exact contDiffOn_id.rpow_const_of_ne fun x hx ↦ (by linarith [hx.1] : x ≠ 0)

/-- Derivative of `toddLongstaffFn ω` at `1` within `[1, M]` equals `-ω` for `1 < M`. -/
theorem toddLongstaffFn_derivWithin_one {ω M : ℝ} (hM : 1 < M) :
    derivWithin (toddLongstaffFn ω) (Set.Icc 1 M) 1 = -ω := by
  rw [show toddLongstaffFn ω = fun x : ℝ ↦ x ^ (-ω) from funext (toddLongstaffFn_def ω)]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ (-ω)) (-ω) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero) (p := -ω)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hM 1 ⟨le_rfl, hM.le⟩)

/-- Exact multiplicativity of `toddLongstaffFn ω` on nonnegative reals. -/
theorem toddLongstaffFn_mul {ω a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    toddLongstaffFn ω (a * b) = toddLongstaffFn ω a * toddLongstaffFn ω b := by
  rw [toddLongstaffFn_def, toddLongstaffFn_def, toddLongstaffFn_def, Real.mul_rpow ha hb]

/-- Naive Koval velocity law $f_{NK}(x) = x^{-1}$, matching the Todd–Longstaff model with
$\omega = 1$ (`02-ProblemStatement.tex`, line 114). -/
noncomputable def naiveKovalFn (x : ℝ) : ℝ := x⁻¹

/-- Definitional unfolding of `naiveKovalFn`. -/
theorem naiveKovalFn_def (x : ℝ) : naiveKovalFn x = x⁻¹ := rfl

/-- Naive Koval agrees identically with Todd–Longstaff at $\omega = 1$. -/
theorem naiveKovalFn_eq_toddLongstaffFn_one (x : ℝ) :
    naiveKovalFn x = toddLongstaffFn 1 x := by
  rw [naiveKovalFn_def, toddLongstaffFn_def, Real.rpow_neg_one]

@[simp, grind =]
theorem naiveKovalFn_one : naiveKovalFn 1 = 1 := by simp [naiveKovalFn_def]

/-- Derivative of `naiveKovalFn` at `1` within `[1, M]` equals `-1` for `1 < M`. -/
theorem naiveKovalFn_derivWithin_one {M : ℝ} (hM : 1 < M) :
    derivWithin naiveKovalFn (Set.Icc 1 M) 1 = -1 := by
  rw [show naiveKovalFn = toddLongstaffFn 1 from funext naiveKovalFn_eq_toddLongstaffFn_one]
  exact toddLongstaffFn_derivWithin_one hM

end ModelVelocityLaws

/-! ### 2. `IsGenKovalPair` instantiations and limiting profile theorems -/

section Instantiations

private lemma mobility_props_of_viscosity {c_min c_max k : ℝ} {μ : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hk : 0 < k)
    (hμcd : ContDiffOn ℝ 1 μ (Set.Icc c_min c_max))
    (hμpos : ∀ c ∈ Set.Icc c_min c_max, 0 < μ c)
    (hμmono : StrictMonoOn μ (Set.Icc c_min c_max)) :
    ContDiffOn ℝ 1 (mobility k μ) (Set.Icc c_min c_max) ∧
      (∀ c ∈ Set.Icc c_min c_max, 0 < mobility k μ c) ∧
      StrictAntiOn (mobility k μ) (Set.Icc c_min c_max) ∧
      1 < μ c_max / μ c_min := by
  have hμ_ne : ∀ c ∈ Set.Icc c_min c_max, μ c ≠ 0 := fun c hc ↦ (hμpos c hc).ne'
  refine ⟨mobility_contDiffOn hμcd hμ_ne, mobility_pos hk hμpos,
    mobility_strictAntiOn hk hμpos hμmono, ?_⟩
  exact (one_lt_div (hμpos c_min ⟨le_rfl, hc_lt.le⟩)).mpr
    (hμmono ⟨le_rfl, hc_lt.le⟩ ⟨hc_lt.le, le_rfl⟩ hc_lt)

/-- Koval model `IsGenKovalPair` instantiation (`02-ProblemStatement.tex`, lines 110–115). -/
theorem koval_isGenKovalPair {c_min c_max α : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hα0 : 0 < α) (hα1 : α < 1)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hconv : ∀ c' ∈ Set.Icc c_min c_max,
      ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ kovalFn α (m c' / m c))) :
    IsGenKovalPair c_min c_max (kovalFn α) m :=
  ⟨hc_lt, hm_cd, hm_pos, hm_anti, kovalFn_contDiffOn hα0.le, kovalFn_one α,
    fun _ hx ↦ kovalFn_pos hα0.le hα1.le hx.1,
    (kovalFn_strictAntiOn hα0 hα1.le).mono fun _ hx ↦ hx.1,
    fun _ ha _ hb _ ↦ kovalFn_submul hα0.le hα1.le ha.1 hb.1,
    hconv, Or.inl fun _ ha _ hb _ ↦ kovalFn_strict_submul hα0 hα1 ha.1 hb.1⟩

/-- Limiting profile exponent $\beta = -2 f_K'(1) = 2\alpha$ for the Koval model. -/
theorem koval_exponent_eq {α M : ℝ} (hM : 1 < M) :
    -2 * derivWithin (kovalFn α) (Set.Icc 1 M) 1 = 2 * α := by rw [kovalFn_derivWithin_one hM]; ring

/-- Claridge's exponent specialization $\beta = 0.44$ at $\alpha = 0.22$ for the Koval model. -/
theorem koval_claridge_exponent_eq {M : ℝ} (hM : 1 < M) :
    -2 * derivWithin (kovalFn ((22 : ℝ) / 100)) (Set.Icc 1 M) 1 = 44 / 100 := by
  rw [koval_exponent_eq hM]; norm_num

/-- Existence of an optimal `n`-configuration for the Koval model (`1 ≤ n`). -/
theorem koval_exists_isOptimalConfig {c_min c_max α : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hα0 : 0 < α) (hα1 : α < 1)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hconv : ∀ c' ∈ Set.Icc c_min c_max,
      ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ kovalFn α (m c' / m c)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ cfg : SlugConfig c_min c_max n,
      IsOptimalConfig (genKovalFrontVel (kovalFn α) m) (genKovalBackVel (kovalFn α) m) cfg :=
  genKoval_exists_isOptimalConfig
    (koval_isGenKovalPair hc_lt hα0 hα1 hm_cd hm_pos hm_anti hconv) hn

/-- Limiting optimal injection profile convergence for the Koval model with exponent $2\alpha$. -/
theorem koval_tendsto_limitingProfile {c_min c_max α : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hα0 : 0 < α) (hα1 : α < 1)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hconv : ∀ c' ∈ Set.Icc c_min c_max,
      ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ kovalFn α (m c' / m c)))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel (kovalFn α) m) (genKovalBackVel (kovalFn α) m)
        (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (limitingProfile m c_max (2 * α) c)) := by
  have hpair := koval_isGenKovalPair hc_lt hα0 hα1 hm_cd hm_pos hm_anti hconv
  simpa [koval_exponent_eq hpair.one_lt_ratio] using
    genKoval_tendsto_limitingProfile hpair cfg hopt hc

/-- Viscosity-form limiting profile convergence for the Koval model with exponent $2\alpha$. -/
theorem koval_tendsto_limitingProfile_of_viscosity {c_min c_max k α : ℝ} {μ : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hk : 0 < k) (hα0 : 0 < α) (hα1 : α < 1)
    (hμcd : ContDiffOn ℝ 1 μ (Set.Icc c_min c_max))
    (hμpos : ∀ c ∈ Set.Icc c_min c_max, 0 < μ c)
    (hμmono : StrictMonoOn μ (Set.Icc c_min c_max))
    (hconv : ∀ c' ∈ Set.Icc c_min c_max,
      ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ kovalFn α (μ c / μ c')))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel (kovalFn α) (mobility k μ))
        (genKovalBackVel (kovalFn α) (mobility k μ)) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (1 - (μ c / μ c_max) ^ (2 * α))) := by
  obtain ⟨hm_cd, hm_pos, hm_anti, hM⟩ :=
    mobility_props_of_viscosity hc_lt hk hμcd hμpos hμmono
  have hconv_m : ∀ c' ∈ Set.Icc c_min c_max,
      ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ kovalFn α (mobility k μ c' / mobility k μ c)) := by
    intro c' hc'
    refine (hconv c' hc').congr fun c hc'' ↦ ?_
    have hc_mem : c ∈ Set.Icc c_min c_max := ⟨hc'.1.trans hc''.1, hc''.2⟩
    have hrat : mobility k μ c' / mobility k μ c = μ c / μ c' := by
      simp only [mobility_def]
      field_simp [hk.ne', (hμpos c' hc').ne', (hμpos c hc_mem).ne']
    rw [hrat]
  have hpair := koval_isGenKovalPair hc_lt hα0 hα1 hm_cd hm_pos hm_anti hconv_m
  simpa [koval_exponent_eq hM] using
    genKoval_tendsto_limitingProfile_of_viscosity hpair cfg hopt hc

private lemma toddLongstaff_ratio_eq_mul {m : ℝ → ℝ} {c' ω z : ℝ}
    (hmc' : 0 < m c') (hmz : 0 < m z) :
    toddLongstaffFn ω (m c' / m z) = m c' ^ (-ω) * (m z ^ ω) := by
  rw [toddLongstaffFn_def, Real.div_rpow hmc'.le hmz.le, Real.rpow_neg hmz.le, div_inv_eq_mul]

/-- Transfer convexity of `c ↦ m c ^ ω` on `s` to convexity of
`c ↦ toddLongstaffFn ω (m c' / m c)` on `s` when `m c' > 0` and `m > 0` on `s`. -/
theorem toddLongstaff_convexOn_ratio_of_convexOn_rpow {s : Set ℝ} {m : ℝ → ℝ}
    {c' ω : ℝ} (hmc' : 0 < m c') (hm_pos : ∀ c ∈ s, 0 < m c)
    (hconv : ConvexOn ℝ s (fun c ↦ m c ^ ω)) :
    ConvexOn ℝ s (fun c ↦ toddLongstaffFn ω (m c' / m c)) := by
  have hpos : 0 < m c' ^ (-ω) := Real.rpow_pos_of_pos hmc' (-ω)
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcx := hconv.2 hx hy ha hb hab
  dsimp only at hcx ⊢
  rw [toddLongstaff_ratio_eq_mul hmc' (hm_pos _ (hconv.1 hx hy ha hb hab)),
    toddLongstaff_ratio_eq_mul hmc' (hm_pos x hx),
    toddLongstaff_ratio_eq_mul hmc' (hm_pos y hy)]
  simp only [smul_eq_mul] at hcx ⊢
  nlinarith

/-- Transfer strict convexity of `c ↦ m c ^ ω` on `s` to strict convexity of
`c ↦ toddLongstaffFn ω (m c' / m c)` on `s` when `m c' > 0` and `m > 0` on `s`. -/
theorem toddLongstaff_strictConvexOn_ratio_of_strictConvexOn_rpow {s : Set ℝ} {m : ℝ → ℝ}
    {c' ω : ℝ} (hmc' : 0 < m c') (hm_pos : ∀ c ∈ s, 0 < m c)
    (hsc : StrictConvexOn ℝ s (fun c ↦ m c ^ ω)) :
    StrictConvexOn ℝ s (fun c ↦ toddLongstaffFn ω (m c' / m c)) := by
  have hpos : 0 < m c' ^ (-ω) := Real.rpow_pos_of_pos hmc' (-ω)
  refine ⟨hsc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcx := hsc.2 hx hy hxy ha hb hab
  dsimp only at hcx ⊢
  rw [toddLongstaff_ratio_eq_mul hmc' (hm_pos _ (hsc.1 hx hy ha.le hb.le hab)),
    toddLongstaff_ratio_eq_mul hmc' (hm_pos x hx),
    toddLongstaff_ratio_eq_mul hmc' (hm_pos y hy)]
  simp only [smul_eq_mul] at hcx ⊢
  nlinarith

private lemma div_rpow_eq_rpow_mul_rpow_neg {k x ω : ℝ} (hk : 0 < k) :
    (k / x) ^ ω = k ^ ω * x ^ (-ω) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hdiv_neg : k / x < 0 := div_neg_of_pos_of_neg hk hx
    rw [Real.rpow_def_of_neg hdiv_neg, Real.rpow_def_of_neg hx,
      Real.rpow_def_of_pos hk, Real.log_div hk.ne' hx.ne,
      show (-ω) * Real.pi = -(ω * Real.pi) by ring, Real.cos_neg]
    have hexp : Real.exp ((Real.log k - Real.log x) * ω) =
        Real.exp (Real.log k * ω) * Real.exp (Real.log x * (-ω)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · by_cases hω : ω = 0
    · simp [hω]
    · simp [Real.zero_rpow hω, Real.zero_rpow (neg_ne_zero.mpr hω)]
  · rw [Real.div_rpow hk.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- Transfer strict convexity of `c ↦ μ c ^ (-ω)` on `s` to strict convexity of
`c ↦ (mobility k μ c) ^ ω` on `s` when `0 < k`. -/
theorem toddLongstaff_strictConvexOn_rpow_of_viscosity {s : Set ℝ} {k ω : ℝ}
    {μ : ℝ → ℝ} (hk : 0 < k)
    (hμ : StrictConvexOn ℝ s (fun c ↦ μ c ^ (-ω))) :
    StrictConvexOn ℝ s (fun c ↦ (mobility k μ c) ^ ω) := by
  have hkpos : 0 < k ^ ω := Real.rpow_pos_of_pos hk ω
  refine ⟨hμ.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcx := hμ.2 hx hy hxy ha hb hab
  simp only [mobility_def, div_rpow_eq_rpow_mul_rpow_neg hk, smul_eq_mul] at hcx ⊢
  nlinarith

/-- Todd–Longstaff model `IsGenKovalPair` instantiation (`02-ProblemStatement.tex`, line 112)
under strict convexity of $c \mapsto m(c)^\omega$. -/
theorem toddLongstaff_isGenKovalPair {c_min c_max ω : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hω : 0 < ω)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ m c ^ ω)) :
    IsGenKovalPair c_min c_max (toddLongstaffFn ω) m := by
  have hsc_sub : ∀ c' ∈ Set.Icc c_min c_max,
      StrictConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ toddLongstaffFn ω (m c' / m c)) :=
    fun c' hc' ↦ toddLongstaff_strictConvexOn_ratio_of_strictConvexOn_rpow (hm_pos c' hc')
      (fun _ hc ↦ hm_pos _ ⟨hc'.1.trans hc.1, hc.2⟩)
      (hm_sc.subset (Set.Icc_subset_Icc_left hc'.1) (convex_Icc c' c_max))
  exact ⟨hc_lt, hm_cd, hm_pos, hm_anti,
    toddLongstaffFn_contDiffOn ω (m c_min / m c_max), toddLongstaffFn_one ω,
    fun _ hx ↦ toddLongstaffFn_pos (lt_of_lt_of_le zero_lt_one hx.1),
    (toddLongstaffFn_strictAntiOn hω).mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1,
    fun _ ha _ hb _ ↦ le_of_eq (toddLongstaffFn_mul (le_trans zero_le_one ha.1)
      (le_trans zero_le_one hb.1)),
    fun c' hc' ↦ (hsc_sub c' hc').convexOn,
    Or.inr fun c' hc' ↦ hsc_sub c' (Ico_subset_Icc_self hc')⟩

/-- Limiting profile exponent $\beta = -2 f_{TL}'(1) = 2\omega$ for the Todd–Longstaff model. -/
theorem toddLongstaff_exponent_eq {ω M : ℝ} (hM : 1 < M) :
    -2 * derivWithin (toddLongstaffFn ω) (Set.Icc 1 M) 1 = 2 * ω := by
  rw [toddLongstaffFn_derivWithin_one hM]; ring

/-- Existence of an optimal `n`-configuration for the Todd–Longstaff model (`1 ≤ n`). -/
theorem toddLongstaff_exists_isOptimalConfig {c_min c_max ω : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hω : 0 < ω)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ m c ^ ω))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ cfg : SlugConfig c_min c_max n,
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ω) m)
        (genKovalBackVel (toddLongstaffFn ω) m) cfg :=
  genKoval_exists_isOptimalConfig
    (toddLongstaff_isGenKovalPair hc_lt hω hm_cd hm_pos hm_anti hm_sc) hn

/-- Limiting optimal injection profile convergence for the Todd–Longstaff model with exponent
$2\omega$. -/
theorem toddLongstaff_tendsto_limitingProfile {c_min c_max ω : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hω : 0 < ω)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ m c ^ ω))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ω) m)
        (genKovalBackVel (toddLongstaffFn ω) m) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (limitingProfile m c_max (2 * ω) c)) := by
  have hpair := toddLongstaff_isGenKovalPair hc_lt hω hm_cd hm_pos hm_anti hm_sc
  simpa [toddLongstaff_exponent_eq hpair.one_lt_ratio] using
    genKoval_tendsto_limitingProfile hpair cfg hopt hc

/-- Viscosity-form limiting profile convergence for the Todd–Longstaff model under strict
convexity of $c \mapsto \mu(c)^{-\omega}$, with exponent $2\omega$. -/
theorem toddLongstaff_tendsto_limitingProfile_of_viscosity {c_min c_max k ω : ℝ} {μ : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hk : 0 < k) (hω : 0 < ω)
    (hμcd : ContDiffOn ℝ 1 μ (Set.Icc c_min c_max))
    (hμpos : ∀ c ∈ Set.Icc c_min c_max, 0 < μ c)
    (hμmono : StrictMonoOn μ (Set.Icc c_min c_max))
    (hμsc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ μ c ^ (-ω)))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ω) (mobility k μ))
        (genKovalBackVel (toddLongstaffFn ω) (mobility k μ)) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (1 - (μ c / μ c_max) ^ (2 * ω))) := by
  obtain ⟨hm_cd, hm_pos, hm_anti, hM⟩ :=
    mobility_props_of_viscosity hc_lt hk hμcd hμpos hμmono
  have hpair := toddLongstaff_isGenKovalPair hc_lt hω hm_cd hm_pos hm_anti
    (toddLongstaff_strictConvexOn_rpow_of_viscosity hk hμsc)
  simpa [toddLongstaff_exponent_eq hM] using
    genKoval_tendsto_limitingProfile_of_viscosity hpair cfg hopt hc

/-- Naive Koval model `IsGenKovalPair` instantiation under strict convexity of `m`. -/
theorem naiveKoval_isGenKovalPair {c_min c_max : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) m) :
    IsGenKovalPair c_min c_max naiveKovalFn m := by
  have heq : naiveKovalFn = toddLongstaffFn 1 := funext naiveKovalFn_eq_toddLongstaffFn_one
  have hm_sc' : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ m c ^ (1 : ℝ)) := by
    simpa [Real.rpow_one] using hm_sc
  rw [heq]
  exact toddLongstaff_isGenKovalPair hc_lt zero_lt_one hm_cd hm_pos hm_anti hm_sc'

/-- Limiting profile exponent $\beta = -2 f_{NK}'(1) = 2$ for the naive Koval model. -/
theorem naiveKoval_exponent_eq {M : ℝ} (hM : 1 < M) :
    -2 * derivWithin naiveKovalFn (Set.Icc 1 M) 1 = 2 := by
  rw [naiveKovalFn_derivWithin_one hM]; norm_num

/-- Existence of an optimal `n`-configuration for the naive Koval model (`1 ≤ n`). -/
theorem naiveKoval_exists_isOptimalConfig {c_min c_max : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) m)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ cfg : SlugConfig c_min c_max n,
      IsOptimalConfig (genKovalFrontVel naiveKovalFn m) (genKovalBackVel naiveKovalFn m) cfg :=
  genKoval_exists_isOptimalConfig
    (naiveKoval_isGenKovalPair hc_lt hm_cd hm_pos hm_anti hm_sc) hn

/-- Limiting optimal injection profile convergence for the naive Koval model with exponent $2$. -/
theorem naiveKoval_tendsto_limitingProfile {c_min c_max : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) m)
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel naiveKovalFn m) (genKovalBackVel naiveKovalFn m)
        (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (limitingProfile m c_max 2 c)) := by
  have hpair := naiveKoval_isGenKovalPair hc_lt hm_cd hm_pos hm_anti hm_sc
  simpa [naiveKoval_exponent_eq hpair.one_lt_ratio] using
    genKoval_tendsto_limitingProfile hpair cfg hopt hc

/-- Viscosity-form limiting profile convergence for the naive Koval model under strict convexity
of $c \mapsto \mu(c)^{-1}$, with exponent $2$. -/
theorem naiveKoval_tendsto_limitingProfile_of_viscosity {c_min c_max k : ℝ} {μ : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hk : 0 < k)
    (hμcd : ContDiffOn ℝ 1 μ (Set.Icc c_min c_max))
    (hμpos : ∀ c ∈ Set.Icc c_min c_max, 0 < μ c)
    (hμmono : StrictMonoOn μ (Set.Icc c_min c_max))
    (hμsc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ (μ c)⁻¹))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel naiveKovalFn (mobility k μ))
        (genKovalBackVel naiveKovalFn (mobility k μ)) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (1 - (μ c / μ c_max) ^ (2 : ℝ))) := by
  have heq : naiveKovalFn = toddLongstaffFn 1 := funext naiveKovalFn_eq_toddLongstaffFn_one
  have hμ_sc' : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ μ c ^ (-1 : ℝ)) := by
    simpa [Real.rpow_neg_one] using hμsc
  have hlim := toddLongstaff_tendsto_limitingProfile_of_viscosity hc_lt hk zero_lt_one hμcd
    hμpos hμmono hμ_sc' (cfg := cfg) (fun n hn ↦ by simpa only [← heq] using hopt n hn) hc
  simpa only [show (2 : ℝ) * 1 = 2 by ring] using hlim

end Instantiations

/-! ### 3. Remark `\label{rm-m-nonconvex}`: nonconvex Todd–Longstaff counterexample -/

section NonconvexCounterexample

/-- Counterexample viscosity $\mu(c) = (1 + c^3)^{3/2}$ giving $m(c)^{2/3} = (1 + c^3)^{-1}$ for
$m = 1 / \mu$. -/
noncomputable def nonconvexTLViscosity (c : ℝ) : ℝ := (1 + c ^ 3) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `nonconvexTLViscosity`. -/
theorem nonconvexTLViscosity_def (c : ℝ) :
    nonconvexTLViscosity c = (1 + c ^ 3) ^ ((3 : ℝ) / 2) := rfl

private lemma one_add_cube_pos {c : ℝ} (hc : 0 ≤ c) : 0 < 1 + c ^ 3 := by
  linarith [pow_nonneg hc 3]

/-- Positivity of `nonconvexTLViscosity` on `[0, 1]`. -/
theorem nonconvexTL_viscosity_pos :
    ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < nonconvexTLViscosity c := fun _ hc ↦
  Real.rpow_pos_of_pos (one_add_cube_pos hc.1) _

/-- Strict monotonicity of `nonconvexTLViscosity` on `[0, 1]`. -/
theorem nonconvexTL_viscosity_strictMonoOn :
    StrictMonoOn nonconvexTLViscosity (Set.Icc (0 : ℝ) 1) := by
  intro x hx y _ hxy
  exact Real.rpow_lt_rpow (one_add_cube_pos hx.1).le
    (by linarith [pow_lt_pow_left₀ hxy hx.1 (by norm_num : 3 ≠ 0)]) (by positivity)

/-- $C^1$ regularity of `nonconvexTLViscosity` on `[0, 1]`. -/
theorem nonconvexTL_viscosity_contDiffOn :
    ContDiffOn ℝ 1 nonconvexTLViscosity (Set.Icc (0 : ℝ) 1) := by
  rw [show nonconvexTLViscosity = fun c : ℝ ↦ (1 + c ^ 3) ^ ((3 : ℝ) / 2) from
    funext nonconvexTLViscosity_def]
  exact (contDiffOn_const.add (contDiffOn_id.pow 3)).rpow_const_of_ne
    fun c hc ↦ (one_add_cube_pos hc.1).ne'

/-- Exact power identity $m(c)^{2/3} = (1 + c^3)^{-1}$ for `m = mobility 1 nonconvexTLViscosity`
on `[0, 1]` (`06-New-proof.tex`, line 144). -/
theorem nonconvexTL_mobility_rpow :
    ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (mobility 1 nonconvexTLViscosity c) ^ ((2 : ℝ) / 3) = (1 + c ^ 3)⁻¹ := by
  intro c hc
  have hpos : 0 < 1 + c ^ 3 := one_add_cube_pos hc.1
  rw [mobility_def, nonconvexTLViscosity_def, one_div,
    Real.inv_rpow (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
  norm_num

/-- Nonconvexity of $c \mapsto m(c)^{2/3} = (1 + c^3)^{-1}$ on `[0, 1]`. -/
theorem nonconvexTL_not_convexOn :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun c ↦ (mobility 1 nonconvexTLViscosity c) ^ ((2 : ℝ) / 3)) := by
  intro hconv
  have hle := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hle
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by norm_num,
    nonconvexTL_mobility_rpow 0 ⟨le_rfl, zero_le_one⟩,
    nonconvexTL_mobility_rpow 1 ⟨zero_le_one, le_rfl⟩,
    nonconvexTL_mobility_rpow (1 / 2) ⟨by norm_num, by norm_num⟩] at hle
  simp only [smul_eq_mul] at hle; norm_num at hle

private lemma nonconvexTL_f_ratio_eq {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    toddLongstaffFn ((2 : ℝ) / 3)
        (mobility 1 nonconvexTLViscosity b / mobility 1 nonconvexTLViscosity a) =
      (1 + b ^ 3) / (1 + a ^ 3) := by
  have hma : 0 < mobility 1 nonconvexTLViscosity a :=
    mobility_pos zero_lt_one nonconvexTL_viscosity_pos a ha
  have hmb : 0 < mobility 1 nonconvexTLViscosity b :=
    mobility_pos zero_lt_one nonconvexTL_viscosity_pos b hb
  rw [toddLongstaffFn_def, Real.div_rpow hmb.le hma.le, Real.rpow_neg hmb.le,
    Real.rpow_neg hma.le, nonconvexTL_mobility_rpow a ha, nonconvexTL_mobility_rpow b hb,
    inv_inv, inv_inv]

private lemma nonconvexTL_vel_pos :
    ∀ p ∈ orderedPairSet 0 1,
      0 < genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
          p.1 p.2 ∧
        0 < genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
          p.1 p.2 := by
  intro p hp
  rw [mem_orderedPairSet_iff] at hp
  have ha : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have hb : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hvb : 0 < genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
      p.1 p.2 := by
    rw [genKovalBackVel_def, nonconvexTL_f_ratio_eq ha hb]
    exact div_pos (one_add_cube_pos hb.1) (one_add_cube_pos ha.1)
  exact ⟨by rw [genKovalFrontVel_def]; exact one_div_pos.mpr hvb, hvb⟩

private lemma nonconvexTL_one_time (p : SlugPartition 0 1 1) :
    equalityCumulTime (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
        (mobility 1 nonconvexTLViscosity))
      (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)) p 1 =
      1 / 2 := by
  have heq := genKoval_equalityCumulTime_succ (toddLongstaffFn ((2 : ℝ) / 3))
    (mobility 1 nonconvexTLViscosity) p 0
  rw [Fin.val_zero, genKovalTailProd_zero, mul_one,
    show p.c (0 : Fin 1).castSucc = 1 from p.c_zero,
    show p.c (0 : Fin 1).succ = 0 from p.c_last,
    nonconvexTL_f_ratio_eq ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩] at heq
  norm_num at heq; linarith

/-- Exact boundary-equality volume `1 / 2` for every `1`-partition of `[0, 1]` in the
nonconvex Todd–Longstaff counterexample. -/
theorem nonconvexTL_one_boundaryVolume (p : SlugPartition 0 1 1) :
    boundaryVolume (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
        (mobility 1 nonconvexTLViscosity))
      (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)) p =
      1 / 2 := by
  rw [boundaryVolume_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add]
  rw [show p.c (0 : Fin 1).castSucc = 1 from p.c_zero,
    show p.c (0 : Fin 1).succ = 0 from p.c_last, nonconvexTL_one_time p]
  norm_num

/-- Explicit existence of an optimal `1`-configuration achieving polymer volume `1 / 2` in the
nonconvex Todd–Longstaff counterexample. -/
theorem nonconvexTL_exists_optimal_one :
    ∃ cfg : SlugConfig 0 1 1,
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
          (mobility 1 nonconvexTLViscosity))
        (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)) cfg ∧
        cfg.polymerVolume = 1 / 2 := by
  let vf := genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
  let vb := genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
  let p := SlugPartition.uniform zero_lt_one 1 le_rfl
  have hT1 : equalityCumulTime vf vb p 1 = 1 / 2 := nonconvexTL_one_time p
  have hpos1 : 0 < equalityCumulTime vf vb p 1 := by linarith
  have hmono : ∀ j : Fin 1,
      equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1) :=
    fun j ↦ by rw [Fin.eq_zero j]; simp [hT1]
  have hle_n : equalityCumulTime vf vb p 1 ≤ 1 := by linarith
  let cfg := mkEqualityConfig vf vb p le_rfl hpos1 hmono hle_n
  have hnb : NoBreakthrough vf vb cfg := mkEqualityConfig_noBreakthrough vf vb p le_rfl hpos1 hmono
    hle_n fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      p.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).1.ne'
  have hvol : cfg.polymerVolume = 1 / 2 := by
    rw [mkEqualityConfig_polymerVolume vf vb p le_rfl hpos1 hmono hle_n,
      nonconvexTL_one_boundaryVolume p]
  refine ⟨cfg, ⟨hnb, fun cfg' hnb' ↦ ?_⟩, hvol⟩
  have hbd := boundaryVolume_le_polymerVolume cfg' hnb'
    (fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      cfg'.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).1)
    (fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      cfg'.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).2)
  rw [nonconvexTL_one_boundaryVolume cfg'.partition] at hbd
  linarith

private lemma nonconvexTL_two_times (p : SlugPartition 0 1 2) :
    let vf := genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
    let vb := genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
    equalityCumulTime vf vb p 1 = (1 - p.c 1 ^ 3) / 2 ∧
      equalityCumulTime vf vb p 2 = (3 - p.c 1 ^ 3) / 4 := by
  intro vf vb
  let f := toddLongstaffFn ((2 : ℝ) / 3)
  let m := mobility 1 nonconvexTLViscosity
  have hc1_mem : p.c 1 ∈ Set.Icc (0 : ℝ) 1 := p.c_mem_Icc 1
  have hfr0 : f (m (p.c 1) / m 1) = (1 + p.c 1 ^ 3) / 2 := by
    rw [show f = toddLongstaffFn ((2 : ℝ) / 3) from rfl,
      show m = mobility 1 nonconvexTLViscosity from rfl,
      nonconvexTL_f_ratio_eq ⟨zero_le_one, le_rfl⟩ hc1_mem]; norm_num
  have hfr1 : f (m 0 / m (p.c 1)) = 1 / (1 + p.c 1 ^ 3) := by
    rw [show f = toddLongstaffFn ((2 : ℝ) / 3) from rfl,
      show m = mobility 1 nonconvexTLViscosity from rfl,
      nonconvexTL_f_ratio_eq hc1_mem ⟨le_rfl, zero_le_one⟩]; norm_num
  have hT1_eq := genKoval_equalityCumulTime_succ f m p 0
  rw [Fin.val_zero, genKovalTailProd_zero, mul_one,
    show p.c (0 : Fin 2).castSucc = 1 from p.c_zero,
    show p.c (0 : Fin 2).succ = p.c 1 from rfl, hfr0] at hT1_eq
  have hT1 : equalityCumulTime vf vb p 1 = (1 - p.c 1 ^ 3) / 2 := by linarith
  have htail1 : genKovalTailProd f m p 1 = ((1 + p.c 1 ^ 3) / 2) ^ 2 := by
    have hs := genKovalTailProd_succ f m p 0
    rwa [Fin.val_zero, genKovalTailProd_zero, one_mul,
      show p.c (0 : Fin 2).castSucc = 1 from p.c_zero,
      show p.c (0 : Fin 2).succ = p.c 1 from rfl, hfr0] at hs
  have hT2_eq := genKoval_equalityCumulTime_succ f m p 1
  rw [Fin.val_one, htail1, show p.c (1 : Fin 2).castSucc = p.c 1 from rfl,
    show p.c (1 : Fin 2).succ = 0 from p.c_last, hfr1] at hT2_eq
  have hpos3 : 0 < 1 + p.c 1 ^ 3 := one_add_cube_pos hc1_mem.1
  have hprod : 1 / (1 + p.c 1 ^ 3) * ((1 + p.c 1 ^ 3) / 2) ^ 2 = (1 + p.c 1 ^ 3) / 4 := by
    field_simp [hpos3.ne']; ring
  rw [hprod] at hT2_eq
  exact ⟨hT1, by linarith⟩

/-- Exact boundary-equality volume formula for every `2`-partition of `[0, 1]` in the nonconvex
Todd–Longstaff counterexample. -/
theorem nonconvexTL_two_boundaryVolume (p : SlugPartition 0 1 2) :
    boundaryVolume (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
        (mobility 1 nonconvexTLViscosity))
      (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)) p =
      1 / 2 + (p.c 1) * (1 - p.c 1) * (1 + p.c 1 - (p.c 1) ^ 2) / 4 := by
  obtain ⟨hT1, hT2⟩ := nonconvexTL_two_times p
  rw [boundaryVolume_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd]
  rw [show p.c (0 : Fin 2).castSucc = 1 from p.c_zero,
    show p.c (0 : Fin 2).succ = p.c 1 from rfl,
    show p.c (1 : Fin 2).castSucc = p.c 1 from rfl,
    show p.c (1 : Fin 2).succ = 0 from p.c_last, hT1, hT2]
  ring

/-- Every feasible `2`-configuration in the nonconvex Todd–Longstaff counterexample has polymer
volume strictly exceeding `1 / 2`. -/
theorem nonconvexTL_two_strictly_worse_than_one (cfg : SlugConfig 0 1 2)
    (hnb : NoBreakthrough (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
        (mobility 1 nonconvexTLViscosity))
      (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)) cfg) :
    (1 : ℝ) / 2 < cfg.polymerVolume := by
  have hbd := boundaryVolume_le_polymerVolume cfg hnb
    (fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      cfg.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).1)
    (fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      cfg.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).2)
  rw [nonconvexTL_two_boundaryVolume cfg.partition] at hbd
  have hc_lo : 0 < cfg.partition.c 1 := by
    have := cfg.partition.strictAnti_c (show (1 : Fin 3) < 2 by decide)
    rwa [show (2 : Fin 3) = Fin.last 2 from rfl, cfg.partition.c_last] at this
  have hc_hi : cfg.partition.c 1 < 1 := by
    have := cfg.partition.strictAnti_c (show (0 : Fin 3) < 1 by decide)
    rwa [cfg.partition.c_zero] at this
  have hpoly : 0 < 1 + cfg.partition.c 1 - (cfg.partition.c 1) ^ 2 := by
    nlinarith [show (cfg.partition.c 1) ^ 2 < cfg.partition.c 1 by nlinarith]
  have hexcess : 0 < cfg.partition.c 1 * (1 - cfg.partition.c 1) *
      (1 + cfg.partition.c 1 - (cfg.partition.c 1) ^ 2) / 4 :=
    div_pos (mul_pos (mul_pos hc_lo (sub_pos.mpr hc_hi)) hpoly) (by norm_num)
  linarith

/-- Nonexistence of an optimal `2`-configuration in the nonconvex Todd–Longstaff counterexample:
feasible `2`-configurations have polymer volume strictly above `1 / 2` while approaching `1 / 2` as
`c 1 → 1⁻`. -/
theorem nonconvexTL_not_exists_isOptimalConfig :
    ¬ ∃ cfg : SlugConfig 0 1 2,
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3))
          (mobility 1 nonconvexTLViscosity))
        (genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3))
          (mobility 1 nonconvexTLViscosity)) cfg := by
  rintro ⟨cfg, hopt⟩
  have hgt := nonconvexTL_two_strictly_worse_than_one cfg hopt.1
  let ε : ℝ := cfg.polymerVolume - 1 / 2
  have hε : 0 < ε := sub_pos.mpr hgt
  let c₁ : ℝ := 1 - min (1 / 2) ε
  have hc1_lo : 0 < c₁ := by dsimp [c₁]; linarith [min_le_left (1 / 2 : ℝ) ε]
  have hc1_hi : c₁ < 1 := by dsimp [c₁]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) hε]
  let p : SlugPartition 0 1 2 :=
    { c := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then c₁ else 0
      c_zero := by simp
      c_last := by simp
      strictAnti_c := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hp1 : p.c 1 = c₁ := by simp [p]
  let vf := genKovalFrontVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
  let vb := genKovalBackVel (toddLongstaffFn ((2 : ℝ) / 3)) (mobility 1 nonconvexTLViscosity)
  obtain ⟨hT1, hT2⟩ := nonconvexTL_two_times p
  rw [hp1] at hT1 hT2
  have hc1_cube_lt : c₁ ^ 3 < 1 := pow_lt_one₀ hc1_lo.le hc1_hi (by norm_num)
  have hc1_cube_pos : 0 < c₁ ^ 3 := pow_pos hc1_lo 3
  have hpos1 : 0 < equalityCumulTime vf vb p 1 := by linarith
  have hmono : ∀ j : Fin 2,
      equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1) := fun j ↦ by
    fin_cases j
    · simp only [zero_add, equalityCumulTime_zero]; rw [hT1]; linarith
    · simp only [Nat.reduceAdd]; rw [hT1, hT2]; linarith
  have hle_n : equalityCumulTime vf vb p 2 ≤ 1 := by linarith
  let cfg' := mkEqualityConfig vf vb p (by norm_num) hpos1 hmono hle_n
  have hnb' : NoBreakthrough vf vb cfg' := mkEqualityConfig_noBreakthrough vf vb p (by norm_num)
    hpos1 hmono hle_n fun j ↦ (nonconvexTL_vel_pos _ (antitonePartitionSet_pair_mem
      p.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).1.ne'
  have hvol' : cfg'.polymerVolume = 1 / 2 + c₁ * (1 - c₁) * (1 + c₁ - c₁ ^ 2) / 4 := by
    rw [mkEqualityConfig_polymerVolume vf vb p (by norm_num) hpos1 hmono hle_n,
      nonconvexTL_two_boundaryVolume p, hp1]
  have h1c : 1 - c₁ ≤ ε := by dsimp [c₁]; linarith [min_le_right (1 / 2 : ℝ) ε]
  have hbound : c₁ * (1 - c₁) * (1 + c₁ - c₁ ^ 2) / 4 < ε := by
    have h0 : 0 < 1 - c₁ := sub_pos.mpr hc1_hi
    have h1 : 0 < 1 + c₁ - c₁ ^ 2 := by nlinarith
    have h2 : 1 + c₁ - c₁ ^ 2 < 2 := by nlinarith
    nlinarith [show c₁ * (1 - c₁) * (1 + c₁ - c₁ ^ 2) < 1 * (1 - c₁) * 2 by nlinarith]
  have hopt_le := hopt.2 cfg' hnb'
  dsimp [ε] at hbound; linarith

end NonconvexCounterexample

/-! ### 4. Intended-domain non-vacuity check -/

section NonVacuity

private lemma concaveOn_rpow_quarter :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ r ^ ((1 : ℝ) / 4)) := by
  have hsc : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ -(r ^ ((1 : ℝ) / 4))) := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
    · exact (continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr)).neg
    · intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hd1 : deriv (fun s : ℝ ↦ -(s ^ ((1 : ℝ) / 4))) =ᶠ[𝓝 r]
          fun s : ℝ ↦ -((1 : ℝ) / 4) * s ^ (-(3 : ℝ) / 4) := by
        filter_upwards [Ioi_mem_nhds hr0] with s hs
        have h := ((hasDerivAt_id s).rpow_const (Or.inl (ne_of_gt hs)) (p := (1 : ℝ) / 4)).neg
        exact h.deriv.trans (by
          rw [id_eq, one_mul, show (1 : ℝ) / 4 - 1 = -(3 : ℝ) / 4 by norm_num]; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ -((1 : ℝ) / 4) * s ^ (-(3 : ℝ) / 4))
          (-((1 : ℝ) / 4) * ((-(3 : ℝ) / 4) * r ^ (-(3 : ℝ) / 4 - 1))) r := by
        simpa using ((hasDerivAt_id r).rpow_const (Or.inl hr0.ne')
          (p := -(3 : ℝ) / 4)).const_mul (-((1 : ℝ) / 4))
      change 0 < deriv (deriv (fun s : ℝ ↦ -(s ^ ((1 : ℝ) / 4)))) r
      rw [hd1.deriv_eq, hd2.deriv]
      nlinarith [Real.rpow_pos_of_pos hr0 (-(3 : ℝ) / 4 - 1)]
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hsc.convexOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hle ⊢; linarith

/-- Intended-domain non-vacuity check: for the linear viscosity $\mu(c) = 1 + 9c$ on $[0, 1]$
(`05-NumericalSolution.tex`, lines 30, 58), both the Koval model ($\alpha \in (0, 1)$) and the
Todd–Longstaff model ($\omega > 0$) satisfy `IsGenKovalPair`. -/
theorem koval_toddLongstaff_linearViscosity_witness {α ω : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) :
    IsGenKovalPair 0 1 (kovalFn α) (mobility 1 (fun c ↦ 1 + 9 * c)) ∧
      IsGenKovalPair 0 1 (toddLongstaffFn ω) (mobility 1 (fun c ↦ 1 + 9 * c)) := by
  let μ : ℝ → ℝ := fun c ↦ 1 + 9 * c
  have hμ_cd : ContDiffOn ℝ 1 μ (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  have hμ_pos : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 < μ c := fun c hc ↦ by dsimp [μ]; linarith [hc.1]
  have hμ_mono : StrictMonoOn μ (Set.Icc (0 : ℝ) 1) := fun x _ y _ hxy ↦ by dsimp [μ]; linarith
  obtain ⟨hm_cd, hm_pos, hm_anti, _⟩ :=
    mobility_props_of_viscosity zero_lt_one zero_lt_one hμ_cd hμ_pos hμ_mono
  refine ⟨koval_isGenKovalPair zero_lt_one hα0 hα1 hm_cd hm_pos hm_anti fun c' hc' ↦ ?_,
    toddLongstaff_isGenKovalPair zero_lt_one hω hm_cd hm_pos hm_anti ?_⟩
  · have hconc_base : ConcaveOn ℝ (Set.Icc c' 1)
        (fun c ↦ α * (μ c / μ c') ^ ((1 : ℝ) / 4) + (1 - α)) := by
      refine ⟨convex_Icc c' 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have haff : μ (a * x + b * y) / μ c' = a * (μ x / μ c') + b * (μ y / μ c') := by
        dsimp [μ]
        rw [show 1 + 9 * (a * x + b * y) = (a + b) + 9 * (a * x + b * y) by rw [hab]]; ring
      have hconc := concaveOn_rpow_quarter.2
        (div_pos (hμ_pos x ⟨hc'.1.trans hx.1, hx.2⟩) (hμ_pos c' hc'))
        (div_pos (hμ_pos y ⟨hc'.1.trans hy.1, hy.2⟩) (hμ_pos c' hc')) ha hb hab
      simp only [smul_eq_mul] at hconc ⊢; rw [← haff] at hconc; nlinarith
    have hconv_neg4 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ r ^ (-4 : ℝ)) := by
      simpa using convexOn_rpow_neg (by norm_num : (0 : ℝ) ≤ 4)
    have hconv_k : ConvexOn ℝ (Set.Icc c' 1) (fun c ↦ kovalFn α (μ c / μ c')) := by
      refine ⟨convex_Icc c' 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hge1 : ∀ z ∈ Set.Icc c' 1, 1 ≤ α * (μ z / μ c') ^ ((1 : ℝ) / 4) + (1 - α) :=
        fun z hz ↦ kovalBase_ge_one hα0.le ((one_le_div (hμ_pos c' hc')).mpr
          (hμ_mono.monotoneOn hc' ⟨hc'.1.trans hz.1, hz.2⟩ hz.1))
      have hcomb_pos : 0 < a • (α * (μ x / μ c') ^ ((1 : ℝ) / 4) + (1 - α)) +
          b • (α * (μ y / μ c') ^ ((1 : ℝ) / 4) + (1 - α)) := by
        simp only [smul_eq_mul]; nlinarith [hge1 x hx, hge1 y hy]
      have hanti := rpow_le_rpow_of_neg hcomb_pos (hconc_base.2 hx hy ha hb hab)
        (by norm_num : (-4 : ℝ) ≤ 0)
      have hconv_eval := hconv_neg4.2 (lt_of_lt_of_le zero_lt_one (hge1 x hx))
        (lt_of_lt_of_le zero_lt_one (hge1 y hy)) ha hb hab
      dsimp only at hconv_eval ⊢; rw [kovalFn_def, kovalFn_def, kovalFn_def]
      exact hanti.trans hconv_eval
    refine hconv_k.congr fun c hc'' ↦ ?_
    have hrat : mobility 1 (fun c ↦ 1 + 9 * c) c' / mobility 1 (fun c ↦ 1 + 9 * c) c =
        μ c / μ c' := by
      simp only [mobility_def]; change (1 / μ c') / (1 / μ c) = μ c / μ c'
      field_simp [(hμ_pos c' hc').ne', (hμ_pos c ⟨hc'.1.trans hc''.1, hc''.2⟩).ne']
    rw [hrat]
  · change StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun c ↦ (mobility 1 μ c) ^ ω)
    refine toddLongstaff_strictConvexOn_rpow_of_viscosity zero_lt_one ?_
    refine ⟨convex_Icc (0 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have haff : μ (a * x + b * y) = a * μ x + b * μ y := by
      dsimp [μ]; rw [show 1 + 9 * (a * x + b * y) = (a + b) + 9 * (a * x + b * y) by rw [hab]]; ring
    have hlt := (strictConvexOn_rpow_neg hω).2 (hμ_pos x hx) (hμ_pos y hy)
      (hμ_mono.injOn.ne hx hy hxy) ha hb hab
    simp only [smul_eq_mul] at hlt ⊢; rwa [← haff] at hlt

end NonVacuity

end Papers.arxiv_2012_03114
