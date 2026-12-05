module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.HalfLineAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive Half-Line Uniqueness via Repaired Picone Identity

Formalization of Section 5 (`(5.15)–(5.21)`) of `arXiv:2012.12452v2` under standard Lean axioms:
the difference ODE `(5.16)`, the Picard/Picone-type identity `(5.17)`, counterexamples and sharp
repairs for the omitted `W₁²` denominator in `(5.18)` and `(5.20)`, the integration-by-parts
vanishing identity `(5.21)`, and uniqueness of positive half-line static solutions `(5.15)`.

## Main declarations
`cubic_monopole_sub_eq`, `IsHalfLineStaticSol.hasDerivAt_diff_div_extC_sq_Ioi`,
`IsHalfLineStaticSol.diff_ode_Ioi`, `picone_identity_5_16`,
`IsHalfLineStaticSol.picone_identity_Ioi`, `picone_quotient_identity_repaired_5_17`,
`literal_5_17_counterexample`, `literal_5_19_counterexample`, `repaired_picone_integral_5_19`,
`diff_energy_integral_eq_zero_5_20`, `IsHalfLineStaticSol.eqOn_of_pos`,
`IsHalfLineStaticSol.eqOn_extW1_of_pos`, `IsHalfLineStaticSol.eqOn_extW1_of_nonneg_ne_zero`,
`IsHalfLineStaticSol.oddExtend_eq_extW1_of_pos`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 5, Eqs. `(5.15)`–`(5.21)`, lines 570–574 and
580–583. Substituting `h = w / W₁` into `W₁² (h')² / C²` in `(5.17)` yields
`(w' W₁ - w W₁')² / (C² W₁²)`; displays `(5.18)` (lines 570–574) and `(5.20)` (lines 580–583) omit
the factor `W₁²` in the denominator (`literal_5_17_counterexample`, `literal_5_19_counterexample`).
The repaired identities (`picone_quotient_identity_repaired_5_17`, `repaired_picone_integral_5_19`)
yield the exact uniqueness theorems.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Private Integral, Asymptotic, and Regularity Helpers -/
section PrivateHelpers

private theorem continuous_extC : Continuous extC := (contDiff_extC (n := 0)).continuous

private theorem hls_c2 {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) : ContDiffOn ℝ 2 W (Ici 0) :=
  (isHalfLineStaticSol_iff.mp hW).1

private theorem hls_zero {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) : W 0 = 0 :=
  (isHalfLineStaticSol_iff.mp hW).2.1

private theorem setIntegral_Ioi_eq_sub_of_continuousOn_Ici {f f' : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' (Ioi 0)) (htend : Tendsto f atTop (𝓝 c)) :
    ∫ x in Ioi (0 : ℝ), f' x = c - f 0 := by
  have hsub : ∀ n : ℕ, ∫ x in (0 : ℝ)..(n : ℝ), f' x = f n - f 0 := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg n)
      (hcont.mono Icc_subset_Ici_self) (fun x hx ↦ hderiv x hx.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mpr
        (hint.mono_set Ioc_subset_Ioi_self))
  have hint_eq : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..(n : ℝ), f' x) =
        ∫ x in Ioi (0 : ℝ), (Iic (n : ℝ)).indicator f' x := fun n ↦ by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have ht_int : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), f' x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), f' x)) := by
    simp_rw [hint_eq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f' x‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Iic) hint.norm (fun n ↦ ?_) ?_
    · filter_upwards with x
      by_cases hx : x ∈ Iic (n : ℝ) <;> simp [hx]
    · filter_upwards with x
      obtain ⟨N, hN⟩ := exists_nat_ge x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hxn : x ∈ Iic (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp [hxn]
  have ht_rhs : Tendsto (fun n : ℕ ↦ f n - f 0) atTop (𝓝 (c - f 0)) :=
    (htend.comp tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  exact tendsto_nhds_unique ht_int (ht_rhs.congr fun n ↦ (hsub n).symm)

private theorem halfLine_pos_linear_lower_bound {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) :
    ∃ c₀ > 0, ∀ x ∈ Icc (0 : ℝ) 1, c₀ * x ≤ W x := by
  have hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW]) fun h ↦ (hpos x h).le
  have hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0 := ⟨1, zero_lt_one, (hpos 1 zero_lt_one).ne'⟩
  have hW1 : ContDiffOn ℝ 1 (derivWithin W (Ici 0)) (Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp (hls_c2 hW)).2.2
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (hW1.continuousOn.mono Icc_subset_Ici_self)
  have hc₀ : 0 < derivWithin W (Ici 0) m := hW.derivWithin_pos hnn hne m hm_mem.1
  refine ⟨derivWithin W (Ici 0) m, hc₀, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [hls_zero hW]
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (derivWithin W (Ici 0)) hx_pos
      ((hls_c2 hW).continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
      fun y hy ↦
        (((hls_c2 hW).contDiffAt (Ici_mem_nhds hy.1)).differentiableAt
          (by decide)).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds (Ici_mem_nhds hy.1)).symm
    have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
    have hge : derivWithin W (Ici 0) m ≤ derivWithin W (Ici 0) ξ := hm_min hξ_mem
    rw [hls_zero hW, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hs
    nlinarith

private theorem wronskian_isBigO_sq_Icc {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂) :
    ∃ M ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      |deriv (fun y ↦ W₁ y - W₂ y) x * W₁ x - (W₁ x - W₂ x) * deriv W₁ x| ≤ M * x ^ 2 := by
  let U₁ := oddExtend W₁
  let U₂ := oddExtend W₂
  have hU₁ : ContDiff ℝ 3 U₁ := hW₁.contDiff_oddExtend_nat 3
  have hU₂ : ContDiff ℝ 3 U₂ := hW₂.contDiff_oddExtend_nat 3
  have hdU₁ : ContDiff ℝ 2 (deriv U₁) := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hU₁).2.2
  have hdU₂ : ContDiff ℝ 2 (deriv U₂) := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hU₂).2.2
  let g : ℝ → ℝ := fun x ↦ deriv U₁ x * U₂ x - deriv U₂ x * U₁ x
  have hg_c2 : ContDiff ℝ 2 g := (hdU₁.mul (hU₂.of_le (by decide))).sub
    (hdU₂.mul (hU₁.of_le (by decide)))
  have hg_d1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg_c2).2.2
  have hg0 : g 0 = 0 := by simp [g, U₁, U₂, hls_zero hW₁, hls_zero hW₂]
  have hgd : ∀ x : ℝ, HasDerivAt g (deriv (deriv U₁) x * U₂ x - deriv (deriv U₂) x * U₁ x) x :=
    fun x ↦ by
      have h1 : HasDerivAt U₁ (deriv U₁ x) x := ((hU₁.differentiable (by decide)) x).hasDerivAt
      have h2 : HasDerivAt U₂ (deriv U₂ x) x := ((hU₂.differentiable (by decide)) x).hasDerivAt
      have h3 : HasDerivAt (deriv U₁) (deriv (deriv U₁) x) x :=
        ((hdU₁.differentiable (by decide)) x).hasDerivAt
      have h4 : HasDerivAt (deriv U₂) (deriv (deriv U₂) x) x :=
        ((hdU₂.differentiable (by decide)) x).hasDerivAt
      exact ((h3.fun_mul h2).fun_sub (h4.fun_mul h1)).congr_deriv (by ring)
  have hdg0 : deriv g 0 = 0 := by
    rw [(hgd 0).deriv]; simp [U₁, U₂, hls_zero hW₁, hls_zero hW₂]
  have hdg_cont : Continuous (deriv (deriv g)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hg_d1).2.2.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdg_cont.continuousOn (s := Icc (0 : ℝ) 1))
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hdg_bd : ∀ x ∈ Icc (0 : ℝ) 1, |deriv g x| ≤ M * x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [hdg0]
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) hx_pos
        hg_d1.continuous.continuousOn
        fun y _ ↦ (hg_d1.differentiable (by decide) y).hasDerivAt
      rw [hdg0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hs
      have hCξ := Real.norm_eq_abs _ ▸ hC ξ ⟨hξ.1.le, hξ.2.le.trans hx.2⟩
      rw [← hs, abs_mul, abs_of_pos hx_pos]
      exact mul_le_mul_of_nonneg_right (hCξ.trans (le_max_left C 0)) hx_pos.le
  have hg_bd : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ M * x ^ 2 := fun x hx ↦ by
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g (deriv g) hx.1
      hg_c2.continuous.continuousOn fun y _ ↦ ((hg_c2.differentiable (by decide) y).hasDerivAt)
    rw [hg0, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hs
    have hdξ := hdg_bd ξ ⟨hξ.1.le, hξ.2.le.trans hx.2.le⟩
    rw [← hs, abs_mul, abs_of_pos hx.1]
    calc |deriv g ξ| * x ≤ (M * ξ) * x := mul_le_mul_of_nonneg_right hdξ hx.1.le
      _ ≤ (M * x) * x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hξ.2.le hM) hx.1.le
      _ = M * x ^ 2 := by ring
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hev1 : U₁ =ᶠ[𝓝 x] W₁ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx.1) fun y hy ↦ oddExtend_of_nonneg W₁ hy.le
  have hev2 : U₂ =ᶠ[𝓝 x] W₂ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx.1) fun y hy ↦ oddExtend_of_nonneg W₂ hy.le
  have hd1 : deriv U₁ x = deriv W₁ x := hev1.deriv_eq
  have hd2 : deriv U₂ x = deriv W₂ x := hev2.deriv_eq
  have hdw : deriv (fun y ↦ W₁ y - W₂ y) x = deriv W₁ x - deriv W₂ x :=
    (((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx.1)).differentiableAt (by decide)).hasDerivAt.sub
      (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx.1)).differentiableAt
        (by decide)).hasDerivAt |>.deriv
  have heq : deriv (fun y ↦ W₁ y - W₂ y) x * W₁ x - (W₁ x - W₂ x) * deriv W₁ x = g x := by
    dsimp [g, U₁, U₂]
    rw [oddExtend_of_nonneg W₁ hx.1.le, oddExtend_of_nonneg W₂ hx.1.le, hd1, hd2, hdw]
    ring
  rw [heq]
  exact hg_bd x hx

end PrivateHelpers

/-! ### 1. Difference Equation `(5.16)` and Picard/Picone Identity `(5.17)` -/
section DifferenceAndPicone

/-- Algebraic cubic factorization `(1 - a²) a - (1 - b²) b = (a - b)(1 - a² - b² - ab)`. -/
theorem cubic_monopole_sub_eq (a b : ℝ) :
    (1 - a ^ 2) * a - (1 - b ^ 2) * b = (a - b) * (1 - a ^ 2 - b ^ 2 - a * b) := by ring

/-- Pointwise derivative `HasDerivAt` form of the difference equation `(5.16)` on `(0, ∞)` for
any two half-line static solutions `W₁, W₂`. -/
theorem IsHalfLineStaticSol.hasDerivAt_diff_div_extC_sq_Ioi {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ W₁ z - W₂ z) y / extC y ^ 2)
      (-((W₁ x - W₂ x) / extC x ^ 2 * (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x))) x := by
  have hev : (fun y ↦ deriv (fun z ↦ W₁ z - W₂ z) y / extC y ^ 2) =ᶠ[𝓝 x]
      fun y ↦ deriv W₁ y / extC y ^ 2 - deriv W₂ y / extC y ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have h1 := (((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hy)).differentiableAt
      (by decide)).hasDerivAt
    have h2 := (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hy)).differentiableAt
      (by decide)).hasDerivAt
    rw [(h1.fun_sub h2).deriv]; ring
  have hd1 := hasDerivAt_deriv_div_extC_sq ((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx))
  have hd2 := hasDerivAt_deriv_div_extC_sq ((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx))
  refine ((hd1.fun_sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  have heq1 : deriv (deriv W₁) x - Real.tanh (x / 2) * deriv W₁ x =
      -(W₁ x * (1 - W₁ x ^ 2)) := by
    linarith [(hW₁.eq_on_Ioi hx).2]
  have heq2 : deriv (deriv W₂) x - Real.tanh (x / 2) * deriv W₂ x =
      -(W₂ x * (1 - W₂ x ^ 2)) := by
    linarith [(hW₂.eq_on_Ioi hx).2]
  rw [heq1, heq2]
  field_simp [(extC_pos x).ne']
  ring

/-- Difference equation `(5.16)` on `(0, ∞)`:
`(w' / C²)′ + w / C² · (1 - W₁² - W₂² - W₁ W₂) = 0` for `w = W₁ - W₂`. -/
theorem IsHalfLineStaticSol.diff_ode_Ioi {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂) {x : ℝ} (hx : 0 < x) :
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    deriv (fun y ↦ deriv w y / extC y ^ 2) x +
      w x / extC x ^ 2 * (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) = 0 := by
  dsimp only
  rw [(hW₁.hasDerivAt_diff_div_extC_sq_Ioi hW₂ hx).deriv]
  ring

/-- Picard/Picone-type identity `(5.17)`: for any `C²` solution `W₁` of `(W₁' / C²)′ +
(1 - W₁²) W₁ / C² = 0` at `x`, any `W₂ : ℝ → ℝ`, and any differentiable function `h` at `x`,
`C(x)² (W₁ W₁' h² / C²)′ + W₁² (h')² + (W₁ W₂ + W₂²) W₁² h² =
([W₁ h]')² - (1 - W₁² - W₂² - W₁ W₂) (W₁ h)²`. -/
theorem picone_identity_5_16 {W₁ W₂ h : ℝ → ℝ} {x : ℝ} (hW₁ : ContDiffAt ℝ 2 W₁ x)
    (hode : deriv (fun y ↦ deriv W₁ y / extC y ^ 2) x + (1 - W₁ x ^ 2) * W₁ x / extC x ^ 2 = 0)
    (hh : DifferentiableAt ℝ h x) :
    extC x ^ 2 * deriv (fun y ↦ W₁ y * deriv W₁ y * h y ^ 2 / extC y ^ 2) x +
        W₁ x ^ 2 * deriv h x ^ 2 + (W₁ x * W₂ x + W₂ x ^ 2) * W₁ x ^ 2 * h x ^ 2 =
      deriv (fun y ↦ W₁ y * h y) x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * (W₁ x * h x) ^ 2 := by
  have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
  have hW1d : HasDerivAt W₁ (deriv W₁ x) x := (hW₁.differentiableAt (by decide)).hasDerivAt
  have hhd : HasDerivAt h (deriv h x) x := hh.hasDerivAt
  have hq : HasDerivAt (fun y ↦ deriv W₁ y / extC y ^ 2)
      (-((1 - W₁ x ^ 2) * W₁ x / extC x ^ 2)) x := by
    have h1 := hasDerivAt_deriv_div_extC_sq hW₁
    refine h1.congr_deriv ?_
    rw [← h1.deriv]
    linarith
  have hWh2 : HasDerivAt (fun y ↦ W₁ y * h y ^ 2)
      (deriv W₁ x * h x ^ 2 + W₁ x * (2 * h x * deriv h x)) x :=
    (hW1d.fun_mul (hhd.fun_pow 2)).congr_deriv (by ring)
  have hprod : HasDerivAt (fun y ↦ W₁ y * deriv W₁ y * h y ^ 2 / extC y ^ 2)
      (-((1 - W₁ x ^ 2) * W₁ x / extC x ^ 2) * (W₁ x * h x ^ 2) +
        (deriv W₁ x / extC x ^ 2) * (deriv W₁ x * h x ^ 2 + W₁ x * (2 * h x * deriv h x))) x :=
    (hq.fun_mul hWh2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  rw [hprod.deriv, (hW1d.fun_mul hhd).deriv]
  field_simp [(extC_pos x).ne', hC0]
  ring

/-- Half-line specialization of the Picard/Picone-type identity `(5.17)` at any `x > 0`. -/
theorem IsHalfLineStaticSol.picone_identity_Ioi {W₁ : ℝ → ℝ} (hW₁ : IsHalfLineStaticSol W₁)
    (W₂ h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (hh : DifferentiableAt ℝ h x) :
    extC x ^ 2 * deriv (fun y ↦ W₁ y * deriv W₁ y * h y ^ 2 / extC y ^ 2) x +
        W₁ x ^ 2 * deriv h x ^ 2 + (W₁ x * W₂ x + W₂ x ^ 2) * W₁ x ^ 2 * h x ^ 2 =
      deriv (fun y ↦ W₁ y * h y) x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * (W₁ x * h x) ^ 2 :=
  picone_identity_5_16 ((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)) (hW₁.eq_on_Ioi hx).1 hh

end DifferenceAndPicone

/-! ### 2. Repaired `(5.18)` and Counterexamples for Literal `(5.18)` and `(5.20)` -/
section Repaired517AndErrata

/-- Repaired pointwise Picone quotient identity `(5.18)` at any `x > 0` where `W₁ x ≠ 0`:
substituting `h = w / W₁` into `(5.17)` yields `(w' W₁ - w W₁')² / (C² W₁²)`, correcting the
missing `W₁²` factor in the denominator of `black-hole-ym.tex` lines 570–574 and 580–583. -/
theorem picone_quotient_identity_repaired_5_17 {W₁ W₂ : ℝ → ℝ} (hW₁ : IsHalfLineStaticSol W₁)
    {x : ℝ} (hx : 0 < x) (hW₁_ne : W₁ x ≠ 0) (hW₂ : DifferentiableAt ℝ W₂ x) :
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2 =
      deriv (fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)) x +
        (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) +
        (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2 := by
  intro w
  have hC0 : extC x ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos x).ne'
  have hW1_c2 : ContDiffAt ℝ 2 W₁ x := (hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)
  have hW1_d : DifferentiableAt ℝ W₁ x := hW1_c2.differentiableAt (by decide)
  have hw_d : DifferentiableAt ℝ w x := hW1_d.sub hW₂
  let h : ℝ → ℝ := fun y ↦ w y / W₁ y
  have hh_d : DifferentiableAt ℝ h x := hw_d.div hW1_d hW₁_ne
  have hid := hW₁.picone_identity_Ioi W₂ h hx hh_d
  have hne_ev : ∀ᶠ y in 𝓝 x, W₁ y ≠ 0 := hW1_d.continuousAt.eventually_ne hW₁_ne
  have hev1 : (fun y ↦ W₁ y * deriv W₁ y * h y ^ 2 / extC y ^ 2) =ᶠ[𝓝 x]
      fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y) :=
    hne_ev.mono fun y hy ↦ by dsimp [h]; field_simp [hy, (extC_pos y).ne']
  have hev2 : (fun y ↦ W₁ y * h y) =ᶠ[𝓝 x] w :=
    hne_ev.mono fun y hy ↦ by dsimp [h]; field_simp [hy]
  have hd_h : deriv h x = (deriv w x * W₁ x - w x * deriv W₁ x) / W₁ x ^ 2 :=
    (hw_d.hasDerivAt.fun_div hW1_d.hasDerivAt hW₁_ne).deriv
  rw [hev1.deriv_eq, hev2.deriv_eq, hd_h] at hid
  dsimp only [h] at hid
  have h1 : (extC x ^ 2 * W₁ x ^ 2) *
      (deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) =
      (extC x ^ 2 * W₁ x ^ 2) *
        (deriv (fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)) x +
          (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) +
          (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2) := by
    field_simp [(extC_pos x).ne', hC0, hW₁_ne] at hid ⊢
    dsimp only [w] at hid ⊢
    linear_combination -hid
  exact mul_left_cancel₀ (mul_ne_zero hC0 (pow_ne_zero 2 hW₁_ne)) h1

/-- Counterexample to literal `(5.18)` (`black-hole-ym.tex`, lines 570–574): taking the
positive half-line static solution `W₁ = extW1` and the smooth profile `W₂(x) = extW1(x)²`
(satisfying `W₂(0) = 0` and `W₂(∞) = 1`), the literal `(5.18)` identity without `W₁²` in the
denominator fails at `x = 1`. -/
theorem literal_5_17_counterexample :
    let W₁ := extW1
    let W₂ : ℝ → ℝ := fun y ↦ extW1 y ^ 2
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    IsHalfLineStaticSol W₁ ∧ (∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x) ∧ Tendsto W₁ atTop (𝓝 1) ∧
      ContDiff ℝ 2 W₂ ∧ W₂ 0 = 0 ∧ Tendsto W₂ atTop (𝓝 1) ∧
      deriv w 1 ^ 2 / extC 1 ^ 2 -
          (1 - W₁ 1 ^ 2 - W₂ 1 ^ 2 - W₁ 1 * W₂ 1) * w 1 ^ 2 / extC 1 ^ 2 ≠
        deriv (fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)) 1 +
          (deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1) ^ 2 / extC 1 ^ 2 +
          (W₁ 1 * W₂ 1 + W₂ 1 ^ 2) * w 1 ^ 2 / extC 1 ^ 2 := by
  intro W₁ W₂ w
  have hW₁_sol : IsHalfLineStaticSol W₁ := isHalfLineStaticSol_extW1
  have hW₁_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x := fun x hx ↦ by
    change 0 < extW1 x; rw [← extW1_zero]; exact strictMono_extW1 hx
  have hW₂_c2 : ContDiff ℝ 2 W₂ := (contDiff_extW1 (n := 2)).pow 2
  refine ⟨hW₁_sol, hW₁_pos, tendsto_extW1_atTop, hW₂_c2, by simp [W₂],
    by simpa [W₂] using tendsto_extW1_atTop.pow 2, ?_⟩
  have hW₁1_pos : 0 < W₁ 1 := hW₁_pos 1 zero_lt_one
  have hW₁1_lt : W₁ 1 < 1 := (abs_lt.mp (abs_extW1_lt_one 1)).2
  have hrep := picone_quotient_identity_repaired_5_17 hW₁_sol zero_lt_one hW₁1_pos.ne'
    (hW₂_c2.differentiable (by decide) 1)
  change _ = _ at hrep
  intro hlit
  have hdiff : (deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1) ^ 2 / (extC 1 ^ 2 * W₁ 1 ^ 2) =
      (deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1) ^ 2 / extC 1 ^ 2 := by
    linarith
  have hd_w : deriv w 1 = deriv W₁ 1 - 2 * W₁ 1 * deriv W₁ 1 := by
    have h1 := hasDerivAt_extW1 1
    have h2 : HasDerivAt W₂ (2 * W₁ 1 * deriv W₁ 1) 1 :=
      (h1.fun_pow 2).congr_deriv (by rw [h1.deriv]; ring)
    exact ((h1.fun_sub h2).congr_deriv (by rw [h1.deriv])).deriv
  have hwr : deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1 = -(W₁ 1 ^ 2 * deriv W₁ 1) := by
    dsimp [w, W₂]; rw [hd_w]; ring
  have hdW1_pos : 0 < deriv W₁ 1 := by
    dsimp [W₁]; rw [deriv_extW1]; have := extC_pos 1; positivity
  have hwr_ne : deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1 ≠ 0 := by
    rw [hwr]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hW₁1_pos.ne') hdW1_pos.ne')
  have hW1_sq_ne : W₁ 1 ^ 2 ≠ 1 := by nlinarith
  have hC1 : extC 1 ^ 2 ≠ 0 := pow_ne_zero 2 (extC_pos 1).ne'
  rw [div_eq_div_iff (mul_ne_zero hC1 (pow_ne_zero 2 hW₁1_pos.ne')) hC1] at hdiff
  have hfac : (deriv w 1 * W₁ 1 - w 1 * deriv W₁ 1) ^ 2 * extC 1 ^ 2 * (1 - W₁ 1 ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · rcases mul_eq_zero.mp h0 with h00 | h01
    · exact hwr_ne (sq_eq_zero_iff.mp h00)
    · exact hC1 h01
  · exact hW1_sq_ne (by linarith)

/-- Counterexample to literal `(5.20)` (`black-hole-ym.tex`, lines 580–583): for `W₁ = extW1`
and `W₂(x) = extW1(x)²`, the literal integral identity without `W₁²` in the Wronskian denominator
fails strictly (`LHS > RHS_literal`). -/
theorem literal_5_19_counterexample :
    let W₁ := extW1
    let W₂ : ℝ → ℝ := fun y ↦ extW1 y ^ 2
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    ∫ x in Ioi (0 : ℝ), (deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) ≠
      ∫ x in Ioi (0 : ℝ),
        ((deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / extC x ^ 2 +
          (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2) := by
  intro W₁ W₂ w
  have hW₁_sol : IsHalfLineStaticSol W₁ := isHalfLineStaticSol_extW1
  have hW₂_c2 : ContDiff ℝ 2 W₂ := (contDiff_extW1 (n := 2)).pow 2
  have hW₁_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x := fun x hx ↦ by
    change 0 < extW1 x; rw [← extW1_zero]; exact strictMono_extW1 hx
  have hdw_eq : ∀ x : ℝ, deriv w x = (1 - 2 * extW1 x) * deriv extW1 x := fun x ↦ by
    have h1 := hasDerivAt_extW1 x
    have h2 : HasDerivAt W₂ (2 * extW1 x * deriv extW1 x) x :=
      (h1.fun_pow 2).congr_deriv (by rw [h1.deriv]; ring)
    exact ((h1.fun_sub h2).congr_deriv (by rw [h1.deriv]; ring)).deriv
  let Φ : ℝ → ℝ := fun y ↦ deriv extW1 y * extW1 y * (1 - extW1 y) ^ 2 / extC y ^ 2
  have hΦ_eq : ∀ y ∈ Ioi (0 : ℝ), deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y) = Φ y := fun y hy ↦ by
    have hne : extW1 y ≠ 0 := (hW₁_pos y hy).ne'
    dsimp [Φ, w, W₁, W₂]; field_simp [(extC_pos y).ne', hne]
  have hΦ_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt Φ (deriv (fun z ↦ deriv W₁ z * w z ^ 2 / (extC z ^ 2 * W₁ z)) y) y :=
    fun y hy ↦ by
      have hc1 : ContDiff ℝ 1 Φ := by
        dsimp [Φ]
        have hd_c : ContDiff ℝ 1 (deriv extW1) :=
          ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (contDiff_extW1 (n := 2))).2.2
        have hw_c : ContDiff ℝ 1 extW1 := contDiff_extW1
        have hC_c : ContDiff ℝ 1 (fun z ↦ extC z ^ 2) := (contDiff_extC (n := 1)).pow 2
        exact ((hd_c.mul hw_c).mul ((contDiff_const.sub hw_c).pow 2)).div hC_c
          fun z ↦ pow_ne_zero 2 (extC_pos z).ne'
      have hev : Φ =ᶠ[𝓝 y] fun z ↦ deriv W₁ z * w z ^ 2 / (extC z ^ 2 * W₁ z) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ (hΦ_eq z hz).symm
      exact ((hc1.differentiable (by decide) y).hasDerivAt).congr_deriv hev.deriv_eq
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]; rw [funext deriv_extW1]
    have hC : Continuous extC := continuous_extC
    have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
    exact (((((continuous_const.mul (hC.pow 2)).inv₀
      (fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (extC_pos z).ne'))).mul hW).mul
      ((continuous_const.sub hW).pow 2))).div (hC.pow 2)
      fun z ↦ pow_ne_zero 2 (extC_pos z).ne'
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    have heq : Φ = fun y ↦ extW1 y * (1 - extW1 y) ^ 2 / (2 * extC y ^ 4) := funext fun y ↦ by
      dsimp [Φ]; rw [deriv_extW1]; field_simp [(extC_pos y).ne']
    rw [heq]
    have hnum : Tendsto (fun y ↦ extW1 y * (1 - extW1 y) ^ 2) atTop (𝓝 (1 * (1 - 1) ^ 2)) :=
      tendsto_extW1_atTop.mul ((tendsto_const_nhds.sub tendsto_extW1_atTop).pow 2)
    have hinv : Tendsto (fun y ↦ (2 * extC y ^ 4)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2)
      have h1 : (extC y ^ 2)⁻¹ ≤ 4 * Real.exp (-|y|) := inv_extC_sq_le_four_mul_exp_neg_abs y
      have hC1 : 1 ≤ extC y ^ 2 := by nlinarith [one_le_extC y]
      have hre : (2 * extC y ^ 4)⁻¹ = (extC y ^ 2)⁻¹ * (2 * extC y ^ 2)⁻¹ := by ring
      rw [hre]
      calc (extC y ^ 2)⁻¹ * (2 * extC y ^ 2)⁻¹
          ≤ (4 * Real.exp (-|y|)) * (2⁻¹) := mul_le_mul h1
              (inv_anti₀ zero_lt_two (by linarith)) (by positivity) (by positivity)
        _ ≤ 2 * Real.exp (-y) := by
            rcases le_total 0 y with hy | hy
            · rw [abs_of_nonneg hy]; ring_nf; rfl
            · have he : Real.exp (-|y|) ≤ Real.exp (-y) :=
                Real.exp_le_exp.mpr (by rw [abs_of_nonpos hy]; linarith)
              linarith
    simpa [div_eq_mul_inv] using hnum.mul hinv
  let lhsF : ℝ → ℝ := fun x ↦ deriv w x ^ 2 / extC x ^ 2 -
    (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2
  let wrRepF : ℝ → ℝ := fun x ↦
    (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2)
  let wrLitF : ℝ → ℝ := fun x ↦ (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / extC x ^ 2
  let remF : ℝ → ℝ := fun x ↦ (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2
  let bdF : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)) x
  have hwr_simp : ∀ x : ℝ, deriv w x * W₁ x - w x * deriv W₁ x =
      -(extW1 x ^ 2 * (2 * extC x ^ 2)⁻¹) := fun x ↦ by
    rw [hdw_eq, deriv_extW1]; dsimp [w, W₁, W₂]; ring
  have hwrRep_eq : ∀ x ∈ Ioi (0 : ℝ), wrRepF x = extW1 x ^ 2 / (4 * extC x ^ 6) := fun x hx ↦ by
    have hne : extW1 x ≠ 0 := (hW₁_pos x hx).ne'
    dsimp [wrRepF]; rw [hwr_simp]; dsimp [W₁]
    field_simp [(extC_pos x).ne', hne]; ring
  have hwrLit_eq : ∀ x : ℝ, wrLitF x = extW1 x ^ 4 / (4 * extC x ^ 6) := fun x ↦ by
    dsimp [wrLitF]; rw [hwr_simp]
    field_simp [(extC_pos x).ne']; ring
  have hint_lhs : IntegrableOn lhsF (Ioi 0) := by
    have hc : Continuous lhsF := by
      have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
      have hdw_c : Continuous (deriv w) := by
        rw [funext hdw_eq, funext deriv_extW1]
        exact (continuous_const.sub (continuous_const.mul hW)).mul
          ((continuous_const.mul (continuous_extC.pow 2)).inv₀
            fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (extC_pos z).ne'))
      have hw_c : Continuous w := hW.sub (hW.pow 2)
      have hC2 : Continuous (fun z ↦ extC z ^ 2) := continuous_extC.pow 2
      have hC2_ne : ∀ z : ℝ, extC z ^ 2 ≠ 0 := fun z ↦ pow_ne_zero 2 (extC_pos z).ne'
      dsimp [lhsF]
      exact ((hdw_c.pow 2).div hC2 hC2_ne).sub
        (((((continuous_const.sub (hW.pow 2)).sub ((hW.pow 2).pow 2)).sub
          (hW.mul (hW.pow 2))).mul (hw_c.pow 2)).div hC2 hC2_ne)
    refine integrable_inv_extC_sq.integrableOn.const_mul 4 |>.mono'
      hc.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    have hpos_x : 0 < extW1 x := hW₁_pos x hx
    have hlt_x : extW1 x < 1 := (abs_lt.mp (abs_extW1_lt_one x)).2
    have habs : |extW1 x| ≤ 1 := (abs_extW1_lt_one x).le
    have hdw_bd : |deriv w x| ≤ 1 := by
      rw [hdw_eq, deriv_extW1, abs_mul]
      have h1 : |1 - 2 * extW1 x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(2 * extC x ^ 2)⁻¹| ≤ 1 / 2 := by
        have hCp := extC_pos x
        rw [abs_of_pos (by positivity)]
        have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
        exact (inv_anti₀ zero_lt_two (by linarith)).trans_eq (by norm_num)
      calc |1 - 2 * extW1 x| * |(2 * extC x ^ 2)⁻¹| ≤ 1 * (1 / 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ ≤ 1 := by norm_num
    have hw_bd : |w x| ≤ 1 := by
      dsimp [w, W₁, W₂]
      rw [abs_le]; constructor <;> nlinarith
    have hpot_bd : |1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x| ≤ 3 := by
      have h1 : |W₁ x| ≤ 1 := habs
      have h2 : |W₂ x| ≤ 1 := by
        dsimp [W₂]; rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
      rw [abs_le]
      have hW1_2 : W₁ x ^ 2 ≤ 1 := by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      have hW2_2 : W₂ x ^ 2 ≤ 1 := by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
      have hprod : |W₁ x * W₂ x| ≤ 1 := by
        rw [abs_mul]
        calc |W₁ x| * |W₂ x| ≤ 1 * |W₂ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ 1 := by linarith
      constructor <;> linarith [(abs_le.mp hprod).1, (abs_le.mp hprod).2,
        sq_nonneg (W₁ x), sq_nonneg (W₂ x)]
    have hw_sq : w x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w x)]
    have hdw_sq : deriv w x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (deriv w x)]
    rw [Real.norm_eq_abs]
    dsimp [lhsF]
    rw [show deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2 =
        (deriv w x ^ 2 - (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2) *
          (extC x ^ 2)⁻¹ by ring, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (extC_pos x)))]
    have hnum : |deriv w x ^ 2 - (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2| ≤ 4 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg (w x))]
      nlinarith [sq_nonneg (w x)]
    nlinarith [inv_pos.mpr (sq_pos_of_pos (extC_pos x))]
  have hint_wrRep : IntegrableOn wrRepF (Ioi 0) := by
    have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
    have hc : ContinuousOn (fun x ↦ extW1 x ^ 2 / (4 * extC x ^ 6)) (Ioi 0) :=
      ((hW.pow 2).div (continuous_const.mul (continuous_extC.pow 6))
        fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 (extC_pos z).ne')).continuousOn
    have hint0 : IntegrableOn (fun x ↦ extW1 x ^ 2 / (4 * extC x ^ 6)) (Ioi 0) := by
      refine integrable_inv_extC_sq.integrableOn.mono'
        (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x _
      have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
      have hC4 : 1 ≤ 4 * extC x ^ 4 := by nlinarith [sq_nonneg (extC x ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show extW1 x ^ 2 / (4 * extC x ^ 6) =
            (extW1 x ^ 2 / (4 * extC x ^ 4)) * (extC x ^ 2)⁻¹ by
          field_simp [(extC_pos x).ne']]
      have hw2 : extW1 x ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp (abs_extW1_lt_one x)).1,
        (abs_lt.mp (abs_extW1_lt_one x)).2]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
        (div_le_one_of_le₀ (hw2.trans hC4) (by positivity))
    exact hint0.congr_fun (fun x hx ↦ (hwrRep_eq x hx).symm) measurableSet_Ioi
  have hint_wrLit : IntegrableOn wrLitF (Ioi 0) := by
    have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
    have hc : Continuous (fun x ↦ extW1 x ^ 4 / (4 * extC x ^ 6)) :=
      (hW.pow 4).div (continuous_const.mul (continuous_extC.pow 6))
        fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 (extC_pos z).ne')
    refine integrable_inv_extC_sq.integrableOn.mono' ?_ ?_
    · rw [show wrLitF = fun x ↦ extW1 x ^ 4 / (4 * extC x ^ 6) from funext hwrLit_eq]
      exact hc.aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x _
      rw [hwrLit_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show extW1 x ^ 4 / (4 * extC x ^ 6) =
            (extW1 x ^ 4 / (4 * extC x ^ 4)) * (extC x ^ 2)⁻¹ by
          field_simp [(extC_pos x).ne']]
      have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
      have hC4 : 1 ≤ 4 * extC x ^ 4 := by nlinarith [sq_nonneg (extC x ^ 2)]
      have hw4 : extW1 x ^ 4 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg (extW1 x)) (abs_extW1_lt_one x).le 4
        rwa [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) _), one_pow] at h
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
        (div_le_one_of_le₀ (hw4.trans hC4) (by positivity))
  have hint_rem : IntegrableOn remF (Ioi 0) := by
    have hc : Continuous remF := by
      have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
      dsimp [remF, w, W₁, W₂]
      exact (((hW.mul (hW.pow 2)).add ((hW.pow 2).pow 2)).mul ((hW.sub (hW.pow 2)).pow 2)).div
        (continuous_extC.pow 2) fun z ↦ pow_ne_zero 2 (extC_pos z).ne'
    refine (integrable_inv_extC_sq.integrableOn.const_mul 2).mono'
      hc.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    have hpos_x : 0 < extW1 x := hW₁_pos x hx
    have hlt_x : extW1 x < 1 := (abs_lt.mp (abs_extW1_lt_one x)).2
    have habs : |extW1 x| ≤ 1 := (abs_extW1_lt_one x).le
    have hw_bd : w x ^ 2 ≤ 1 := by
      dsimp [w, W₁, W₂]
      have : 0 ≤ extW1 x - extW1 x ^ 2 ∧ extW1 x - extW1 x ^ 2 ≤ 1 :=
        ⟨by nlinarith, by nlinarith⟩
      nlinarith
    have hfac : |W₁ x * W₂ x + W₂ x ^ 2| ≤ 2 := by
      dsimp [W₁, W₂]
      have h1 : |extW1 x ^ 3| ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg (extW1 x)) habs 3
        rwa [← abs_pow, one_pow] at h
      have h4 : |extW1 x ^ 4| ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg (extW1 x)) habs 4
        rwa [← abs_pow, one_pow] at h
      refine (abs_add_le _ _).trans (by
        rw [show extW1 x * extW1 x ^ 2 = extW1 x ^ 3 by ring,
          show (extW1 x ^ 2) ^ 2 = extW1 x ^ 4 by ring]; linarith)
    rw [Real.norm_eq_abs]
    dsimp [remF]
    rw [show (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2 =
        ((W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2) * (extC x ^ 2)⁻¹ by ring, abs_mul,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos (extC_pos x))), abs_mul,
      abs_of_nonneg (sq_nonneg (w x))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hfac hw_bd (sq_nonneg _) zero_le_two |>.trans_eq
      (mul_one 2)) (inv_nonneg.mpr (sq_nonneg _))
  have hpt : EqOn bdF (fun x ↦ lhsF x - (wrRepF x + remF x)) (Ioi 0) := fun x hx ↦ by
    have hid := picone_quotient_identity_repaired_5_17 hW₁_sol hx (hW₁_pos x hx).ne'
      (hW₂_c2.differentiable (by decide) x)
    dsimp [bdF, lhsF, wrRepF, remF]; linarith
  have hint_bd : IntegrableOn bdF (Ioi 0) :=
    ((hint_lhs.sub (hint_wrRep.fun_add hint_rem)).congr_fun hpt.symm measurableSet_Ioi)
  have hbd_int0 : ∫ x in Ioi (0 : ℝ), bdF x = 0 := by
    have h0 := setIntegral_Ioi_eq_sub_of_continuousOn_Ici hΦ_cont.continuousOn hΦ_deriv hint_bd
      hΦ_tend
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, sub_zero] at h0; exact h0
  have hrep_int : (∫ x in Ioi (0 : ℝ), lhsF x) =
      ∫ x in Ioi (0 : ℝ), (wrRepF x + remF x) := by
    have heq := (setIntegral_congr_fun measurableSet_Ioi hpt).symm.trans hbd_int0
    rw [integral_sub hint_lhs (hint_wrRep.fun_add hint_rem), sub_eq_zero] at heq
    exact heq
  have hdiff_int : (∫ x in Ioi (0 : ℝ), (wrRepF x + remF x)) -
      ∫ x in Ioi (0 : ℝ), (wrLitF x + remF x) =
      ∫ x in Ioi (0 : ℝ), (wrRepF x - wrLitF x) := by
    rw [← integral_sub (hint_wrRep.fun_add hint_rem) (hint_wrLit.fun_add hint_rem)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hgap_pos : 0 < ∫ x in Ioi (0 : ℝ), (wrRepF x - wrLitF x) := by
    have hgap_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ wrRepF x - wrLitF x := fun x hx ↦ by
      rw [hwrRep_eq x hx, hwrLit_eq x]
      have hw_le : extW1 x ^ 2 ≤ 1 := by
        have := abs_lt.mp (abs_extW1_lt_one x); nlinarith
      rw [← sub_div]
      exact div_nonneg (by nlinarith [sq_nonneg (extW1 x)]) (by positivity)
    have hgap_cont : ContinuousOn (fun x ↦ wrRepF x - wrLitF x) (Ioi 0) := by
      have hW : Continuous extW1 := (contDiff_extW1 (n := 0)).continuous
      have h1 : Continuous (fun x ↦ extW1 x ^ 2 / (4 * extC x ^ 6) -
          extW1 x ^ 4 / (4 * extC x ^ 6)) :=
        ((hW.pow 2).div (continuous_const.mul (continuous_extC.pow 6))
          fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 (extC_pos z).ne')).sub
          ((hW.pow 4).div (continuous_const.mul (continuous_extC.pow 6))
            fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 (extC_pos z).ne'))
      exact h1.continuousOn.congr fun x hx ↦ by rw [hwrRep_eq x hx, hwrLit_eq x]
    have hgap_at1 : 0 < wrRepF 1 - wrLitF 1 := by
      rw [hwrRep_eq 1 zero_lt_one, hwrLit_eq 1, ← sub_div,
        show extW1 1 ^ 2 - extW1 1 ^ 4 = extW1 1 ^ 2 * (1 - extW1 1 ^ 2) by ring]
      have hw_pos : 0 < extW1 1 ^ 2 := sq_pos_of_pos (hW₁_pos 1 zero_lt_one)
      have hw_lt : extW1 1 ^ 2 < 1 := by
        have := abs_lt.mp (abs_extW1_lt_one 1); nlinarith
      exact div_pos (mul_pos hw_pos (by linarith)) (by have := extC_pos 1; positivity)
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      hgap_nn) (hint_wrRep.sub hint_wrLit)).mpr <| by
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
          ((hgap_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).eventually
            (Ioi_mem_nhds hgap_at1))
        let δ := min ε (1 / 2)
        have hδ : 0 < δ := lt_min hε (by norm_num)
        have hsub : Ioo (1 - δ) (1 + δ) ⊆
            Function.support (fun x ↦ wrRepF x - wrLitF x) ∩ Ioi 0 := fun y hy ↦ by
          have hy_pos : 0 < y := by linarith [hy.1, show δ ≤ 1 / 2 from min_le_right _ _]
          have hyd : dist y 1 < ε := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hy.1, show δ ≤ ε from min_le_left _ _],
                   by linarith [hy.2, show δ ≤ ε from min_le_left _ _]⟩
          exact ⟨ne_of_gt (hball hyd), hy_pos⟩
        exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith) :
          0 < volume (Ioo (1 - δ) (1 + δ))).trans_le (measure_mono hsub)
  intro hlit
  change (∫ x in Ioi (0 : ℝ), lhsF x) = ∫ x in Ioi (0 : ℝ), (wrLitF x + remF x) at hlit
  linarith

end Repaired517AndErrata

/-! ### 3. Repaired `(5.20)`, `(5.21)`, and Uniqueness `(5.15)` of Positive Solutions -/
section PositiveSolutionUniqueness

/-- Repaired integral Picone identity `(5.20)` on `(0, ∞)` for any two positive half-line static
solutions `W₁, W₂` (with `W₁²` restored in the Wronskian denominator). -/
theorem repaired_picone_integral_5_19 {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂)
    (hpos₁ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x) (hpos₂ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₂ x) :
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    IntegrableOn (fun x ↦ deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) (Ioi 0) ∧
      IntegrableOn (fun x ↦ (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) +
        (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (deriv w x ^ 2 / extC x ^ 2 -
          (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) =
        ∫ x in Ioi (0 : ℝ),
          ((deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) +
            (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2) := by
  intro w
  have hnn₁ : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W₁ x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW₁]) fun h ↦ (hpos₁ x h).le
  have hnn₂ : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W₂ x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW₂]) fun h ↦ (hpos₂ x h).le
  have hne₁ : ∃ x ∈ Ioi (0 : ℝ), W₁ x ≠ 0 := ⟨1, zero_lt_one, (hpos₁ 1 zero_lt_one).ne'⟩
  have hne₂ : ∃ x ∈ Ioi (0 : ℝ), W₂ x ≠ 0 := ⟨1, zero_lt_one, (hpos₂ 1 zero_lt_one).ne'⟩
  have hd1_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv W₁ x := fun x hx ↦ hW₁.deriv_pos hnn₁ hne₁ hx
  have hd2_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv W₂ x := fun x hx ↦ hW₂.deriv_pos hnn₂ hne₂ hx
  have hd1_le : ∀ x ∈ Ioi (0 : ℝ), deriv W₁ x ≤ 2 := fun x hx ↦ hW₁.deriv_le_two hpos₁ hx
  have hd2_le : ∀ x ∈ Ioi (0 : ℝ), deriv W₂ x ≤ 2 := fun x hx ↦ hW₂.deriv_le_two hpos₂ hx
  have hw_abs : ∀ x ∈ Ici (0 : ℝ), |w x| ≤ 1 := fun x hx ↦ by
    have h1 := (abs_lt.mp (hW₁.abs_lt_one x hx))
    have h2 := (abs_lt.mp (hW₂.abs_lt_one x hx))
    dsimp [w]; rw [abs_le]
    exact ⟨by linarith [hnn₁ x hx, h2.2], by linarith [hnn₂ x hx, h1.2]⟩
  have hdw_eq : ∀ x ∈ Ioi (0 : ℝ), deriv w x = deriv W₁ x - deriv W₂ x := fun x hx ↦
    ((((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)).differentiableAt (by decide)).hasDerivAt.sub
      (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx)).differentiableAt
        (by decide)).hasDerivAt).deriv
  have hdw_abs : ∀ x ∈ Ioi (0 : ℝ), |deriv w x| ≤ 2 := fun x hx ↦ by
    rw [hdw_eq x hx, abs_le]
    exact ⟨by linarith [hd1_pos x hx, hd2_le x hx], by linarith [hd2_pos x hx, hd1_le x hx]⟩
  let lhsF : ℝ → ℝ := fun x ↦ deriv w x ^ 2 / extC x ^ 2 -
    (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2
  let wrF : ℝ → ℝ := fun x ↦
    (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2)
  let remF : ℝ → ℝ := fun x ↦ (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2
  let bdF : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)) x
  have hW₁_c1 : ContinuousOn W₁ (Ioi 0) := (hls_c2 hW₁).continuousOn.mono Ioi_subset_Ici_self
  have hW₂_c1 : ContinuousOn W₂ (Ioi 0) := (hls_c2 hW₂).continuousOn.mono Ioi_subset_Ici_self
  have hdW₁_c : ContinuousOn (deriv W₁) (Ioi 0) := by
    have h1 := ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp
      (hls_c2 hW₁)).2.2.continuousOn.mono Ioi_subset_Ici_self
    exact h1.congr fun x hx ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
  have hdW₂_c : ContinuousOn (deriv W₂) (Ioi 0) := by
    have h1 := ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp
      (hls_c2 hW₂)).2.2.continuousOn.mono Ioi_subset_Ici_self
    exact h1.congr fun x hx ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
  have hdw_c : ContinuousOn (deriv w) (Ioi 0) :=
    (hdW₁_c.fun_sub hdW₂_c).congr fun x hx ↦ hdw_eq x hx
  have hint_lhs : IntegrableOn lhsF (Ioi 0) := by
    have hm : AEStronglyMeasurable lhsF (volume.restrict (Ioi 0)) := by
      have hc : ContinuousOn lhsF (Ioi 0) := by
        dsimp [lhsF]
        refine ((hdw_c.pow 2).div (continuous_extC.continuousOn.pow 2)
          fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne').sub ?_
        have hw_c : ContinuousOn w (Ioi 0) := hW₁_c1.sub hW₂_c1
        exact ((((continuousOn_const.sub (hW₁_c1.pow 2)).sub (hW₂_c1.pow 2)).sub
          (hW₁_c1.mul hW₂_c1)).mul (hw_c.pow 2)).div (continuous_extC.continuousOn.pow 2)
          fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioi
    refine (integrable_inv_extC_sq.integrableOn.const_mul 7).mono' hm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    have hx0 : 0 ≤ x := hx.le
    have h1 : |W₁ x| ≤ 1 := (hW₁.abs_lt_one x hx0).le
    have h2 : |W₂ x| ≤ 1 := (hW₂.abs_lt_one x hx0).le
    have hw_sq : w x ^ 2 ≤ 1 := by
      have := hw_abs x hx0; rw [← sq_abs]; nlinarith [abs_nonneg (w x)]
    have hdw_sq : deriv w x ^ 2 ≤ 4 := by
      have := hdw_abs x hx; rw [← sq_abs]; nlinarith [abs_nonneg (deriv w x)]
    have hpot : |1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x| ≤ 3 := by
      have hW1_2 : W₁ x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (W₁ x)]
      have hW2_2 : W₂ x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (W₂ x)]
      have hpr : |W₁ x * W₂ x| ≤ 1 := by
        rw [abs_mul]
        calc |W₁ x| * |W₂ x| ≤ 1 * |W₂ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ 1 := by linarith
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hpr).1, (abs_le.mp hpr).2,
        sq_nonneg (W₁ x), sq_nonneg (W₂ x)]
    rw [Real.norm_eq_abs]
    dsimp [lhsF]
    rw [show deriv w x ^ 2 / extC x ^ 2 -
          (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2 =
        (deriv w x ^ 2 - (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2) *
          (extC x ^ 2)⁻¹ by ring, abs_mul,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos (extC_pos x)))]
    have hnum : |deriv w x ^ 2 - (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2| ≤ 7 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg (w x))]
      nlinarith [sq_nonneg (w x)]
    nlinarith [inv_pos.mpr (sq_pos_of_pos (extC_pos x))]
  have hint_rem : IntegrableOn remF (Ioi 0) := by
    have hm : AEStronglyMeasurable remF (volume.restrict (Ioi 0)) := by
      have hw_c : ContinuousOn w (Ioi 0) := hW₁_c1.sub hW₂_c1
      have hc : ContinuousOn remF (Ioi 0) :=
        (((hW₁_c1.mul hW₂_c1).add (hW₂_c1.pow 2)).mul (hw_c.pow 2)).div
          (continuous_extC.continuousOn.pow 2) fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioi
    refine (integrable_inv_extC_sq.integrableOn.const_mul 2).mono' hm ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    have hx0 : 0 ≤ x := hx.le
    have hw_sq : w x ^ 2 ≤ 1 := by
      have := hw_abs x hx0; rw [← sq_abs]; nlinarith [abs_nonneg (w x)]
    have h1 : W₁ x < 1 := (abs_lt.mp (hW₁.abs_lt_one x hx0)).2
    have h2 : W₂ x < 1 := (abs_lt.mp (hW₂.abs_lt_one x hx0)).2
    have hfac : 0 ≤ (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 :=
      mul_nonneg (by nlinarith [hpos₁ x hx, hpos₂ x hx]) (sq_nonneg _)
    have h12 : W₁ x * W₂ x + W₂ x ^ 2 ≤ 2 := by nlinarith [hpos₁ x hx, hpos₂ x hx]
    have hfac_le : (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 ≤ 2 := by
      calc (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 ≤ 2 * 1 :=
            mul_le_mul h12 hw_sq (sq_nonneg _) zero_le_two
        _ = 2 := mul_one 2
    rw [Real.norm_eq_abs]
    dsimp [remF]
    rw [abs_div, abs_of_pos (sq_pos_of_pos (extC_pos x)), abs_of_nonneg hfac, div_eq_mul_inv]
    nlinarith [inv_pos.mpr (sq_pos_of_pos (extC_pos x))]
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := halfLine_pos_linear_lower_bound hW₁ hpos₁
  obtain ⟨M, hM_nn, hM_bd⟩ := wronskian_isBigO_sq_Icc hW₁ hW₂
  have hm_wr : AEStronglyMeasurable wrF (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn wrF (Ioi 0) := by
      dsimp [wrF]
      have hw_c : ContinuousOn w (Ioi 0) := hW₁_c1.sub hW₂_c1
      exact (((hdw_c.mul hW₁_c1).sub (hw_c.mul hdW₁_c)).pow 2).div
        ((continuous_extC.continuousOn.pow 2).mul (hW₁_c1.pow 2))
        fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (extC_pos x).ne') (pow_ne_zero 2 (hpos₁ x hx).ne')
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hint_wr_01 : IntegrableOn wrF (Ioo 0 1) := by
    refine (integrableOn_const (C := (M / c₀) ^ 2) (hs := by simp) (hC := by simp)).mono'
      (hm_wr.mono_set Ioo_subset_Ioi_self) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with x hx
    have hnum := hM_bd x hx
    have hden : c₀ * x ≤ W₁ x := hc₀_lb x (Ioo_subset_Icc_self hx)
    have hq : |deriv w x * W₁ x - w x * deriv W₁ x| / W₁ x ≤ M / c₀ := by
      have hxW : 0 < W₁ x := hpos₁ x hx.1
      rw [div_le_div_iff₀ hxW hc₀_pos]
      have hx2 : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
      calc |deriv w x * W₁ x - w x * deriv W₁ x| * c₀ ≤ (M * x ^ 2) * c₀ :=
            mul_le_mul_of_nonneg_right hnum hc₀_pos.le
        _ ≤ (M * x) * c₀ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx2 hM_nn) hc₀_pos.le
        _ = M * (c₀ * x) := by ring
        _ ≤ M * W₁ x := mul_le_mul_of_nonneg_left hden hM_nn
    have hC1 : 1 ≤ extC x ^ 2 := by nlinarith [one_le_extC x]
    rw [Real.norm_eq_abs]
    dsimp [wrF]
    rw [abs_of_nonneg (by positivity)]
    calc (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2)
        ≤ (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (1 * W₁ x ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by have := hpos₁ x hx.1; positivity)
            (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _))
      _ = (|deriv w x * W₁ x - w x * deriv W₁ x| / W₁ x) ^ 2 := by
          rw [one_mul, div_pow, sq_abs]
      _ ≤ (M / c₀) ^ 2 := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hpos₁ x hx.1).le) hq 2
  have hint_wr_1inf : IntegrableOn wrF (Ioi 1) := by
    have hW1_1 : 0 < W₁ 1 := hpos₁ 1 zero_lt_one
    refine (integrable_inv_extC_sq.integrableOn.const_mul ((4 / W₁ 1) ^ 2)).mono'
      (hm_wr.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x (hx : 1 < x)
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hW1_ge : W₁ 1 ≤ W₁ x := (hW₁.strictMonoOn hnn₁ hne₁).monotoneOn
      (by norm_num) hx_pos.le hx.le
    have hnum_bd : |deriv w x * W₁ x - w x * deriv W₁ x| ≤ 4 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (hpos₁ x hx_pos), abs_of_pos (hd1_pos x hx_pos)]
      have hdw_b : |deriv w x| ≤ 2 := hdw_abs x hx_pos
      have hW1_b : W₁ x ≤ 1 := (abs_lt.mp (hW₁.abs_lt_one x hx_pos.le)).2.le
      have hw_b : |w x| ≤ 1 := hw_abs x hx_pos.le
      have hd1_b : deriv W₁ x ≤ 2 := hd1_le x hx_pos
      nlinarith [abs_nonneg (deriv w x), abs_nonneg (w x), (hpos₁ x hx_pos).le,
        (hd1_pos x hx_pos).le]
    have hq : |deriv w x * W₁ x - w x * deriv W₁ x| / W₁ x ≤ 4 / W₁ 1 :=
      (div_le_div_of_nonneg_right hnum_bd (hpos₁ x hx_pos).le).trans
        (div_le_div_of_nonneg_left (by norm_num) hW1_1 hW1_ge)
    rw [Real.norm_eq_abs]
    dsimp [wrF]
    rw [abs_of_nonneg (by positivity),
      show (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) =
          (|deriv w x * W₁ x - w x * deriv W₁ x| / W₁ x) ^ 2 * (extC x ^ 2)⁻¹ by
        rw [div_pow, sq_abs]; ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hpos₁ x hx_pos).le) hq 2)
      (inv_nonneg.mpr (sq_nonneg _))
  have hint_wr : IntegrableOn wrF (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) =ᵐ[volume] ((Ioo (0 : ℝ) 1 ∪ Ioi 1) : Set ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton 1), by
        simp [sdiff_eq_empty.mpr (union_subset Ioo_subset_Ioi_self (Ioi_subset_Ioi zero_le_one))]⟩
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt,
        mem_singleton_iff] at hx ⊢
      exact le_antisymm hx.2.2 (hx.2.1 hx.1)
    exact (hint_wr_01.union hint_wr_1inf).congr_set_ae hsplit
  have hpt : EqOn bdF (fun x ↦ lhsF x - (wrF x + remF x)) (Ioi 0) := fun x hx ↦ by
    have hid := picone_quotient_identity_repaired_5_17 hW₁ hx (hpos₁ x hx).ne'
      (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx)).differentiableAt (by decide))
    dsimp [bdF, lhsF, wrF, remF]; linarith
  have hint_bd : IntegrableOn bdF (Ioi 0) :=
    ((hint_lhs.sub (hint_wr.fun_add hint_rem)).congr_fun hpt.symm measurableSet_Ioi)
  let Φ : ℝ → ℝ := fun y ↦ if y = 0 then 0 else deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y)
  have hΦ_eq : ∀ y ∈ Ioi (0 : ℝ), Φ y = deriv W₁ y * w y ^ 2 / (extC y ^ 2 * W₁ y) := fun y hy ↦
    by dsimp [Φ]; simp [hy.ne']
  have hw_le_two_mul : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ 2 * x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [w, hls_zero hW₁, hls_zero hW₂]
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope w (deriv w) hx_pos
        (((hls_c2 hW₁).continuousOn.sub (hls_c2 hW₂).continuousOn).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
        fun y hy ↦
          ((((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hy.1)).differentiableAt
            (by decide)).hasDerivAt.fun_sub
            (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hy.1)).differentiableAt
              (by decide)).hasDerivAt).congr_deriv (hdw_eq y hy.1).symm
      have hw0 : w 0 = 0 := by simp [w, hls_zero hW₁, hls_zero hW₂]
      rw [hw0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hs
      rw [← hs, abs_mul, abs_of_pos hx_pos]
      exact mul_le_mul_of_nonneg_right (hdw_abs ξ hξ.1) hx_pos.le
  have hΦ_cont : ContinuousOn Φ (Ici 0) := by
    intro y (hy : 0 ≤ y)
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [ContinuousWithinAt, show Φ 0 = 0 by simp [Φ], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let δ := min 1 (c₀ * ε / 10)
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      refine ⟨δ, hδ, fun z (hz : 0 ≤ z) hzd ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hzd ⊢
      rcases eq_or_lt_of_le hz with rfl | hz_pos
      · simpa [Φ] using hε
      · have hz_lt : z < δ := by rwa [abs_of_pos hz_pos] at hzd
        have hz_cc : z ∈ Icc (0 : ℝ) 1 := ⟨hz_pos.le, (hz_lt.trans_le (min_le_left _ _)).le⟩
        rw [hΦ_eq z hz_pos, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (w z)),
          abs_of_pos (mul_pos (sq_pos_of_pos (extC_pos z)) (hpos₁ z hz_pos))]
        have hdw_z : |deriv W₁ z| ≤ 2 := by
          rw [abs_of_pos (hd1_pos z hz_pos)]; exact hd1_le z hz_pos
        have hw_z : w z ^ 2 ≤ 4 * z ^ 2 := by
          have := hw_le_two_mul z hz_cc
          calc w z ^ 2 = |w z| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            _ = 4 * z ^ 2 := by ring
        have hC1 : 1 ≤ extC z ^ 2 := by nlinarith [one_le_extC z]
        have hden_lb : c₀ * z ≤ extC z ^ 2 * W₁ z := by
          calc c₀ * z ≤ W₁ z := hc₀_lb z hz_cc
            _ = 1 * W₁ z := (one_mul _).symm
            _ ≤ extC z ^ 2 * W₁ z := mul_le_mul_of_nonneg_right hC1 (hpos₁ z hz_pos).le
        have hbd1 : |deriv W₁ z| * w z ^ 2 / (extC z ^ 2 * W₁ z) ≤ (8 / c₀) * z := by
          rw [div_le_iff₀ (mul_pos (sq_pos_of_pos (extC_pos z)) (hpos₁ z hz_pos))]
          calc |deriv W₁ z| * w z ^ 2 ≤ 2 * (4 * z ^ 2) :=
                mul_le_mul hdw_z hw_z (sq_nonneg _) zero_le_two
            _ = (8 / c₀) * z * (c₀ * z) := by field_simp [hc₀_pos.ne']; ring
            _ ≤ (8 / c₀) * z * (extC z ^ 2 * W₁ z) :=
                mul_le_mul_of_nonneg_left hden_lb (by positivity)
        have hbd2 : (8 / c₀) * z < ε := by
          have hlt : z < c₀ * ε / 10 := hz_lt.trans_le (min_le_right _ _)
          calc (8 / c₀) * z < (8 / c₀) * (c₀ * ε / 10) :=
                mul_lt_mul_of_pos_left hlt (by positivity)
            _ = 4 / 5 * ε := by field_simp [hc₀_pos.ne']; ring
            _ < ε := by linarith
        exact hbd1.trans_lt hbd2
    · have hc_Ioi : ContinuousOn (fun z ↦ deriv W₁ z * w z ^ 2 / (extC z ^ 2 * W₁ z)) (Ioi 0) :=
        (hdW₁_c.mul ((hW₁_c1.sub hW₂_c1).pow 2)).div
          ((continuous_extC.continuousOn.pow 2).mul hW₁_c1)
          fun z hz ↦ mul_ne_zero (pow_ne_zero 2 (extC_pos z).ne') (hpos₁ z hz).ne'
      have hc_at := (hc_Ioi.continuousAt (Ioi_mem_nhds hy_pos)).continuousWithinAt (s := Ici 0)
      exact hc_at.congr_of_eventuallyEq (nhdsWithin_le_nhds (Filter.eventually_of_mem
        (Ioi_mem_nhds hy_pos) fun z hz ↦ hΦ_eq z hz)) (hΦ_eq y hy_pos)
  have hΦ_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt Φ (bdF y) y := fun y hy ↦ by
    have hev : Φ =ᶠ[𝓝 y] fun z ↦ deriv W₁ z * w z ^ 2 / (extC z ^ 2 * W₁ z) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hΦ_eq z hz
    have hdiff_q : DifferentiableAt ℝ (fun z ↦ deriv W₁ z * w z ^ 2 / (extC z ^ 2 * W₁ z)) y := by
      have hd_W1 : DifferentiableAt ℝ (deriv W₁) y :=
        (((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hy)).derivWithin (m := 1)
          (by norm_num)).differentiableAt (by decide)
      have hw_d : DifferentiableAt ℝ w y :=
        (((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hy)).differentiableAt (by decide)).sub
          (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hy)).differentiableAt (by decide))
      have hC_d : DifferentiableAt ℝ (fun z ↦ extC z ^ 2) y :=
        ((contDiff_extC (n := 1)).pow 2).differentiable (by decide) y
      have hW1_d : DifferentiableAt ℝ W₁ y :=
        ((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hy)).differentiableAt (by decide)
      exact (hd_W1.mul (hw_d.pow 2)).div (hC_d.mul hW1_d)
        (mul_ne_zero (pow_ne_zero 2 (extC_pos y).ne') (hpos₁ y hy).ne')
    exact hdiff_q.hasDerivAt.congr_of_eventuallyEq hev
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    have hW1_1 : 0 < W₁ 1 := hpos₁ 1 zero_lt_one
    refine squeeze_zero_norm' ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (8 / W₁ 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hW1_ge : W₁ 1 ≤ W₁ x := (hW₁.strictMonoOn hnn₁ hne₁).monotoneOn
      (by norm_num) hx_pos.le hx
    have hden_pos : 0 < extC x ^ 2 * W₁ x := mul_pos (sq_pos_of_pos (extC_pos x)) (hpos₁ x hx_pos)
    have hden1_pos : 0 < extC x ^ 2 * W₁ 1 := mul_pos (sq_pos_of_pos (extC_pos x)) hW1_1
    rw [Real.norm_eq_abs, hΦ_eq x hx_pos, abs_div, abs_mul, abs_of_pos (hd1_pos x hx_pos),
      abs_of_nonneg (sq_nonneg (w x)), abs_of_pos hden_pos]
    have hw_sq : w x ^ 2 ≤ 1 := by
      have := hw_abs x hx_pos.le; rw [← sq_abs]; nlinarith [abs_nonneg (w x)]
    calc deriv W₁ x * w x ^ 2 / (extC x ^ 2 * W₁ x)
        ≤ (2 * 1) / (extC x ^ 2 * W₁ 1) := div_le_div₀ (by positivity)
          (mul_le_mul (hd1_le x hx_pos) hw_sq (sq_nonneg _) zero_le_two)
          hden1_pos (mul_le_mul_of_nonneg_left hW1_ge (sq_nonneg _))
      _ = (2 / W₁ 1) * (extC x ^ 2)⁻¹ := by ring
      _ ≤ (2 / W₁ 1) * (4 * Real.exp (-|x|)) := mul_le_mul_of_nonneg_left
          (inv_extC_sq_le_four_mul_exp_neg_abs x) (by positivity)
      _ = (8 / W₁ 1) * Real.exp (-x) := by rw [abs_of_pos hx_pos]; ring
  have hbd_int0 : ∫ x in Ioi (0 : ℝ), bdF x = 0 := by
    have h0 := setIntegral_Ioi_eq_sub_of_continuousOn_Ici hΦ_cont hΦ_deriv hint_bd hΦ_tend
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, sub_zero] at h0; exact h0
  refine ⟨hint_lhs, hint_wr.fun_add hint_rem, ?_⟩
  have heq := (setIntegral_congr_fun measurableSet_Ioi hpt).symm.trans hbd_int0
  rw [integral_sub hint_lhs (hint_wr.fun_add hint_rem), sub_eq_zero] at heq
  exact heq

/-- Integration-by-parts vanishing identity `(5.21)` for any two positive half-line static
solutions `W₁, W₂`:
`∫_0^∞ ((w')² / C² - (1 - W₁² - W₂² - W₁ W₂) w² / C²) dx = 0`. -/
theorem diff_energy_integral_eq_zero_5_20 {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂)
    (hpos₁ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x) (hpos₂ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₂ x) :
    let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
    ∫ x in Ioi (0 : ℝ), (deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) = 0 := by
  intro w
  have hnn₁ : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W₁ x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW₁]) fun h ↦ (hpos₁ x h).le
  have hnn₂ : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W₂ x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW₂]) fun h ↦ (hpos₂ x h).le
  have hne₁ : ∃ x ∈ Ioi (0 : ℝ), W₁ x ≠ 0 := ⟨1, zero_lt_one, (hpos₁ 1 zero_lt_one).ne'⟩
  have hne₂ : ∃ x ∈ Ioi (0 : ℝ), W₂ x ≠ 0 := ⟨1, zero_lt_one, (hpos₂ 1 zero_lt_one).ne'⟩
  have hdw_eq : ∀ x ∈ Ioi (0 : ℝ), deriv w x = deriv W₁ x - deriv W₂ x := fun x hx ↦
    ((((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)).differentiableAt (by decide)).hasDerivAt.sub
      (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx)).differentiableAt
        (by decide)).hasDerivAt).deriv
  have hw_abs : ∀ x ∈ Ici (0 : ℝ), |w x| ≤ 1 := fun x hx ↦ by
    have h1 := (abs_lt.mp (hW₁.abs_lt_one x hx))
    have h2 := (abs_lt.mp (hW₂.abs_lt_one x hx))
    dsimp [w]; rw [abs_le]
    exact ⟨by linarith [hnn₁ x hx, h2.2], by linarith [hnn₂ x hx, h1.2]⟩
  have hdw_abs : ∀ x ∈ Ioi (0 : ℝ), |deriv w x| ≤ 2 := fun x hx ↦ by
    rw [hdw_eq x hx, abs_le]
    exact ⟨by linarith [hW₁.deriv_pos hnn₁ hne₁ hx, hW₂.deriv_le_two hpos₂ hx],
      by linarith [hW₂.deriv_pos hnn₂ hne₂ hx, hW₁.deriv_le_two hpos₁ hx]⟩
  let Φ : ℝ → ℝ :=
    fun x ↦ w x * (derivWithin W₁ (Ici 0) x - derivWithin W₂ (Ici 0) x) / extC x ^ 2
  have hW₁_dw : ContDiffOn ℝ 1 (derivWithin W₁ (Ici 0)) (Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp (hls_c2 hW₁)).2.2
  have hW₂_dw : ContDiffOn ℝ 1 (derivWithin W₂ (Ici 0)) (Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp (hls_c2 hW₂)).2.2
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    (((hls_c2 hW₁).continuousOn.sub (hls_c2 hW₂).continuousOn).mul
      (hW₁_dw.continuousOn.sub hW₂_dw.continuousOn)).div
      (continuous_extC.continuousOn.pow 2) fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
  have hΦ_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt Φ (deriv w x ^ 2 / extC x ^ 2 -
        (1 - W₁ x ^ 2 - W₂ x ^ 2 - W₁ x * W₂ x) * w x ^ 2 / extC x ^ 2) x := fun x hx ↦ by
    have hev : Φ =ᶠ[𝓝 x] fun y ↦ w y * (deriv w y / extC y ^ 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        dsimp [Φ]
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy), derivWithin_of_mem_nhds (Ici_mem_nhds hy),
          ← hdw_eq y hy]
        ring
    have hw_hd : HasDerivAt w (deriv w x) x :=
      (((((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)).differentiableAt
        (by decide)).hasDerivAt.sub
        (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx)).differentiableAt
          (by decide)).hasDerivAt).congr_deriv (hdw_eq x hx).symm)
    have hq_hd := hW₁.hasDerivAt_diff_div_extC_sq_Ioi hW₂ hx
    exact ((hw_hd.fun_mul hq_hd).congr_of_eventuallyEq hev).congr_deriv (by dsimp [w]; ring)
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 8)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    have heq : Φ x = w x * deriv w x / extC x ^ 2 := by
      dsimp [Φ]
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), derivWithin_of_mem_nhds (Ici_mem_nhds hx),
        ← hdw_eq x hx]
    rw [heq, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (extC_pos x)), div_eq_mul_inv]
    calc |w x| * |deriv w x| * (extC x ^ 2)⁻¹
        ≤ (1 * 2) * (4 * Real.exp (-|x|)) := mul_le_mul
          (mul_le_mul (hw_abs x hx.le) (hdw_abs x hx) (abs_nonneg _) zero_le_one)
          (inv_extC_sq_le_four_mul_exp_neg_abs x) (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
      _ = 8 * Real.exp (-x) := by rw [abs_of_pos hx]; ring
  have hint := (repaired_picone_integral_5_19 hW₁ hW₂ hpos₁ hpos₂).1
  have h0 := setIntegral_Ioi_eq_sub_of_continuousOn_Ici hΦ_cont hΦ_deriv hint hΦ_tend
  have hΦ0 : Φ 0 = 0 := by simp [Φ, w, hls_zero hW₁, hls_zero hW₂]
  rwa [hΦ0, sub_zero] at h0

/-- Uniqueness of positive half-line static solutions: any two `IsHalfLineStaticSol` solutions
positive on `(0, ∞)` coincide everywhere on `[0, ∞)`. -/
theorem IsHalfLineStaticSol.eqOn_of_pos {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsHalfLineStaticSol W₁) (hW₂ : IsHalfLineStaticSol W₂)
    (hpos₁ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₁ x) (hpos₂ : ∀ x ∈ Ioi (0 : ℝ), 0 < W₂ x) :
    EqOn W₁ W₂ (Ici 0) := by
  let w : ℝ → ℝ := fun y ↦ W₁ y - W₂ y
  let rhsF : ℝ → ℝ := fun x ↦
    (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) +
      (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2
  obtain ⟨_, hint_rhs, hrep⟩ := repaired_picone_integral_5_19 hW₁ hW₂ hpos₁ hpos₂
  have hlhs0 := diff_energy_integral_eq_zero_5_20 hW₁ hW₂ hpos₁ hpos₂
  have hrhs0 : ∫ x in Ioi (0 : ℝ), rhsF x = 0 := (hrep.symm.trans hlhs0)
  have hrhs_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ rhsF x := fun x hx ↦ by
    dsimp [rhsF]
    have h1 := hpos₁ x hx
    have h2 := hpos₂ x hx
    positivity
  have hae0 : rhsF =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hrhs_nn) hint_rhs).mp hrhs0
  have hrhs_cont : ContinuousOn rhsF (Ioi 0) := by
    have hW₁_c : ContinuousOn W₁ (Ioi 0) := (hls_c2 hW₁).continuousOn.mono Ioi_subset_Ici_self
    have hW₂_c : ContinuousOn W₂ (Ioi 0) := (hls_c2 hW₂).continuousOn.mono Ioi_subset_Ici_self
    have hdW₁_c : ContinuousOn (deriv W₁) (Ioi 0) :=
      (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp
        (hls_c2 hW₁)).2.2.continuousOn.mono Ioi_subset_Ici_self).congr
        fun x hx ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
    have hdW₂_c : ContinuousOn (deriv W₂) (Ioi 0) :=
      (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp
        (hls_c2 hW₂)).2.2.continuousOn.mono Ioi_subset_Ici_self).congr
        fun x hx ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
    have hdw_c : ContinuousOn (deriv w) (Ioi 0) := (hdW₁_c.fun_sub hdW₂_c).congr fun x hx ↦
      ((((hls_c2 hW₁).contDiffAt (Ici_mem_nhds hx)).differentiableAt
        (by decide)).hasDerivAt.fun_sub
        (((hls_c2 hW₂).contDiffAt (Ici_mem_nhds hx)).differentiableAt
          (by decide)).hasDerivAt).deriv
    have hw_c : ContinuousOn w (Ioi 0) := hW₁_c.sub hW₂_c
    dsimp [rhsF]
    refine ((((hdw_c.mul hW₁_c).sub (hw_c.mul hdW₁_c)).pow 2).div
      ((continuous_extC.continuousOn.pow 2).mul (hW₁_c.pow 2))
      fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (extC_pos x).ne')
        (pow_ne_zero 2 (hpos₁ x hx).ne')).add
      ((((hW₁_c.mul hW₂_c).add (hW₂_c.pow 2)).mul (hw_c.pow 2)).div
        (continuous_extC.continuousOn.pow 2) fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne')
  have hzero_Ioi : ∀ x ∈ Ioi (0 : ℝ), rhsF x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos_x : 0 < rhsF x := lt_of_le_of_ne (hrhs_nn x hx) (Ne.symm hne)
    obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
      ((hrhs_cont.continuousAt (Ioi_mem_nhds hx)).eventually (Ioi_mem_nhds hpos_x))
    let δ := min ε (x / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hx)
    have hsub : Ioo (x - δ) (x + δ) ⊆ {y ∈ Ioi (0 : ℝ) | rhsF y ≠ 0} := fun y hy ↦ by
      have hy_pos : 0 < y := by linarith [hy.1, show δ ≤ x / 2 from min_le_right _ _]
      have hyd : dist y x < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, show δ ≤ ε from min_le_left _ _],
               by linarith [hy.2, show δ ≤ ε from min_le_left _ _]⟩
      exact ⟨hy_pos, ne_of_gt (hmem hyd)⟩
    have hnull : volume {y ∈ Ioi (0 : ℝ) | rhsF y ≠ 0} = 0 := by
      have hae0' : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), rhsF y = 0 := hae0
      rw [ae_restrict_iff' measurableSet_Ioi] at hae0'
      exact measure_mono_null
        (fun y hy ↦ show ¬(y ∈ Ioi (0 : ℝ) → rhsF y = 0) from fun h ↦ hy.2 (h hy.1))
        (ae_iff.mp hae0')
    have hpos_v : 0 < volume (Ioo (x - δ) (x + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact ((hpos_v.trans_le (measure_mono hsub)).ne') hnull
  intro x (hx : 0 ≤ x)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hls_zero hW₁, hls_zero hW₂]
  · have hr := hzero_Ioi x hx_pos
    have ht1 : 0 ≤ (deriv w x * W₁ x - w x * deriv W₁ x) ^ 2 / (extC x ^ 2 * W₁ x ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have h1 := hpos₁ x hx_pos
    have h2 := hpos₂ x hx_pos
    have ht2 : 0 ≤ (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2 := by positivity
    have ht2_eq : (W₁ x * W₂ x + W₂ x ^ 2) * w x ^ 2 / extC x ^ 2 = 0 := by
      dsimp [rhsF] at hr; linarith
    have hnum0 := (div_eq_zero_iff.mp ht2_eq).resolve_right (pow_ne_zero 2 (extC_pos x).ne')
    have hw_sq0 : w x ^ 2 = 0 := (mul_eq_zero.mp hnum0).resolve_left (by nlinarith)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw_sq0)

/-- Characterization `(5.15)`: every half-line static solution positive on `(0, ∞)` coincides with
`extW1(x) = tanh(x / 2)` on `[0, ∞)`. -/
theorem IsHalfLineStaticSol.eqOn_extW1_of_pos {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) : EqOn W extW1 (Ici 0) :=
  hW.eqOn_of_pos isHalfLineStaticSol_extW1 hpos fun x hx ↦ by
    rw [← extW1_zero]; exact strictMono_extW1 hx

/-- Any nonnegative, non-identically-zero half-line static solution coincides with `extW1` on
`[0, ∞)`. -/
theorem IsHalfLineStaticSol.eqOn_extW1_of_nonneg_ne_zero {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x)
    (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) : EqOn W extW1 (Ici 0) :=
  hW.eqOn_extW1_of_pos fun x hx ↦ by
    rw [← hls_zero hW]; exact hW.strictMonoOn hnn hne (mem_Ici.mpr le_rfl) hx.le hx

/-- Odd extension `oddExtend W` of any positive half-line static solution equals `extW1` on all of
`ℝ`. -/
theorem IsHalfLineStaticSol.oddExtend_eq_extW1_of_pos {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) : oddExtend W = extW1 := by
  have heq := hW.eqOn_extW1_of_pos hpos
  ext x; rcases le_total 0 x with hx | hx
  · rw [oddExtend_of_nonneg W hx]; exact heq hx
  · rw [oddExtend_of_nonpos (hls_zero hW) hx, heq (neg_nonneg.mpr hx), extW1_neg, neg_neg]

end PositiveSolutionUniqueness

end Papers.arxiv_2012_12452
