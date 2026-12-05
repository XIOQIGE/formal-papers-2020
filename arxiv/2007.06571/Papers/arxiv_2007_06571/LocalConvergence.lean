module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, "Inverse Cubic
   Iteration", arXiv:2007.06571v1, https://arxiv.org/abs/2007.06571v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.HermiteGenocchi
public import PaperLib.NumericalAnalysis.NonlinearEquations.InverseChainRule
public import Papers.arxiv_2007_06571.Derivation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Cubic Iteration: Asymptotic Error Expansion, Local Convergence, and Cost

Formalization of Sections 4--5 and Figure 1 of Robert M. Corless, *"Inverse Cubic Iteration"*
(`arXiv:2007.06571v1`), covering:

1. **Asymptotic error expansion and residual asymptotics (Section 4)**:
   - `asymptoticErrorConst` and `residualErrorConst`: repaired fourth-derivative and
     residual-to-residual asymptotic error constants at a simple root `r` of a `C^4` function
     `f : 𝕜 → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`);
   - `iciStep_sub_div_sq_tendsto`, `iciStep_residual_iterate_tendsto`,
     `iciStep_residual_ratio_tendsto`, and `exists_ball_iciStep_sub_le`;
   - `iciOrbit_backward_error`: exact backward-error property.
2. **Log-error recurrence and local order `1 + √3` convergence (Section 4)**:
   - `log_error_recurrence_solution`: closed-form Binet solution and asymptotic ratio limit
     `twoStepOrder = 1 + √3` for `ln ε_{n+2} = 2 (ln ε_{n+1} + ln ε_n)`;
   - `guardedIciStep`, `guardedIciPairOrbit`, `guardedIciOrbit`: root-stopped ICI step and
     orbits;
   - `exists_ball_guardedIciPairOrbit_converges`, `exists_ball_iciPairOrbit_converges`,
     `iciOrbit_local_convergence`, and `iciPairOrbit_exact_order`.
3. **Exponential benchmark `(x ^ 2 + x) * exp (-x) - 1 / 3` (Section 4 & Figure 1)**:
   - `expBenchmarkFun`, `contDiff_expBenchmarkFun`, `deriv_expBenchmarkFun`,
     `deriv_expBenchmarkFun_neg_of_ge_two`, `existsUnique_expBenchmarkFun_root`, and
     `expBenchmarkFun_local_ici_convergence`.
4. **Iteration cost and dyadic error-exponent comparison with Newton's method (Section 5)**:
   - `dyadicIciExponent`, `dyadicNewtonExponent`, `dyadicIciExponent_error_recurrence`,
     `dyadicNewtonExponent_error_recurrence`, `dyadicNewtonExponent_le_dyadicIciExponent`,
     `dyadicNewtonExponent_lt_dyadicIciExponent`, `dyadic_comparison_init_quarter`,
     `dyadic_comparison_init_half`, and `dyadic_comparison_init_eighth`.

## Main declarations

- `asymptoticErrorConst`, `asymptoticErrorConst_def`, `residualErrorConst`,
  `residualErrorConst_def`, `iciStep_sub_div_sq_tendsto`, `iciStep_residual_iterate_tendsto`,
  `iciStep_residual_ratio_tendsto`, `exists_ball_iciStep_sub_le`, `iciOrbit_backward_error`
- `log_error_recurrence_solution`, `guardedIciStep`, `guardedIciStep_def`,
  `guardedIciStep_eq_iciStep`, `guardedIciPairOrbit`, `guardedIciOrbit`, `guardedIciOrbit_def`,
  `exists_ball_guardedIciPairOrbit_converges`, `exists_ball_iciPairOrbit_converges`,
  `iciOrbit_local_convergence`, `iciPairOrbit_exact_order`
- `expBenchmarkFun`, `expBenchmarkFun_def`, `contDiff_expBenchmarkFun`, `deriv_expBenchmarkFun`,
  `deriv_expBenchmarkFun_neg_of_ge_two`, `existsUnique_expBenchmarkFun_root`,
  `expBenchmarkFun_local_ici_convergence`
- `dyadicIciExponent`, `dyadicIciExponent_def`, `dyadicNewtonExponent`,
  `dyadicNewtonExponent_def`, `dyadicIciExponent_error_recurrence`,
  `dyadicNewtonExponent_error_recurrence`, `dyadicNewtonExponent_le_dyadicIciExponent`,
  `dyadicNewtonExponent_lt_dyadicIciExponent`, `dyadic_comparison_init_quarter`,
  `dyadic_comparison_init_half`, `dyadic_comparison_init_eighth`

## Source correspondence

- `InverseCubicIteration.tex`, Section 4 (The order of the method),
  Figure 1, and Section 5 (The cost of the method).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies in Sections 4--5 and
Figure 1, formalized in `Papers/arxiv_2007_06571/ErrataWitnesses.lean`.
-/

@[expose] public section

open Filter Metric Topology
open scoped Real
open NumericalAnalysis.NonlinearEquations

namespace Papers.arxiv_2007_06571

/-! ### 1. Fourth-Derivative Asymptotic Error Expansion and Residual Asymptotics (Section 4) -/

section AsymptoticExpansion

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Repaired fourth-derivative asymptotic error constant for `iciStep` at a simple root `r` of
`f : 𝕜 → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`):
`(f⁽⁴⁾(r) f'(r)² - 10 f'(r) f''(r) f'''(r) + 15 f''(r)³) / (24 f'(r)³)`. -/
noncomputable def asymptoticErrorConst (f : 𝕜 → 𝕜) (r : 𝕜) : 𝕜 :=
  (iteratedDeriv 4 f r * deriv f r ^ 2 -
    10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
    15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 3)

/-- Definitional unfolding of `asymptoticErrorConst`. -/
theorem asymptoticErrorConst_def (f : 𝕜 → 𝕜) (r : 𝕜) :
    asymptoticErrorConst f r =
      (iteratedDeriv 4 f r * deriv f r ^ 2 -
        10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
        15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 3) :=
  rfl

/-- Residual-to-residual asymptotic error constant for `iciStep` at a simple root `r`:
`(f⁽⁴⁾(r) f'(r)² - 10 f'(r) f''(r) f'''(r) + 15 f''(r)³) / (24 f'(r)⁶)`. -/
noncomputable def residualErrorConst (f : 𝕜 → 𝕜) (r : 𝕜) : 𝕜 :=
  (iteratedDeriv 4 f r * deriv f r ^ 2 -
    10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
    15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 6)

/-- Definitional unfolding of `residualErrorConst`. -/
theorem residualErrorConst_def (f : 𝕜 → 𝕜) (r : 𝕜) :
    residualErrorConst f r =
      (iteratedDeriv 4 f r * deriv f r ^ 2 -
        10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
        15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 6) :=
  rfl

private lemma exists_ball_contDiffOn_of_at {f : 𝕜 → 𝕜} {r : 𝕜} (hf : ContDiffAt 𝕜 4 f r) :
    ∃ δ > 0, ContDiffOn 𝕜 4 f (ball r δ) := by
  obtain ⟨s, hs, hf_on⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ_pos, hf_on.mono hsub⟩

private lemma iciStep_sub_root_eq {f g : 𝕜 → 𝕜} {r : 𝕜} {ρ : ℝ}
    (hg_on : ContDiffOn 𝕜 4 g (ball 0 ρ)) (hg0 : g 0 = r) (hρ_pos : 0 < ρ)
    (hg_props : ∀ y ∈ ball (0 : 𝕜) ρ,
      f (g y) = y ∧ deriv f (g y) ≠ 0 ∧ deriv g y = (deriv f (g y))⁻¹)
    {x₀ x₁ : 𝕜} (hx₀_mem : f x₀ ∈ ball (0 : 𝕜) ρ) (hx₁_mem : f x₁ ∈ ball (0 : 𝕜) ρ)
    (hx₀_inv : g (f x₀) = x₀) (hx₁_inv : g (f x₁) = x₁)
    (hd₀ : deriv f x₀ ≠ 0) (hd₁ : deriv f x₁ ≠ 0) (hx : x₀ ≠ x₁) :
    iciStep f (deriv f) x₀ x₁ - r =
      -(f x₀ ^ 2 * f x₁ ^ 2 * divDiff4 g 0 (f x₀) (f x₀) (f x₁) (f x₁)) := by
  have hy : f x₀ ≠ f x₁ := fun h ↦ hx (by rw [← hx₀_inv, ← hx₁_inv, h])
  have hdg0 : deriv g (f x₀) = (deriv f x₀)⁻¹ := by
    have h := (hg_props (f x₀) hx₀_mem).2.2
    rwa [hx₀_inv] at h
  have hdg1 : deriv g (f x₁) = (deriv f x₁)⁻¹ := by
    have h := (hg_props (f x₁) hx₁_mem).2.2
    rwa [hx₁_inv] at h
  have h0 := iciStep_eq_eval_zero_invCubicHermitePoly f (deriv f) hy hd₀ hd₁
  have hrem :=
    sub_cubicHermitePoly_eval_eq_divDiff4 hg_on (mem_ball_self hρ_pos) hx₀_mem hx₁_mem hy
  rw [hx₀_inv, hx₁_inv, hdg0, hdg1, hg0] at hrem
  have hsq : (0 - f x₀) ^ 2 * (0 - f x₁) ^ 2 = f x₀ ^ 2 * f x₁ ^ 2 := by ring
  rw [hsq] at hrem
  change r - (invCubicHermitePoly x₀ x₁ (f x₀) (f x₁) (deriv f x₀) (deriv f x₁)).eval 0 =
    f x₀ ^ 2 * f x₁ ^ 2 * divDiff4 g 0 (f x₀) (f x₀) (f x₁) (f x₁) at hrem
  rw [h0, ← hrem, neg_sub]

/-- Repaired fourth-derivative asymptotic error expansion near a simple root `r` of a `C^4`
function `f : 𝕜 → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`):
`(iciStep f (deriv f) x₀ x₁ - r) / ((x₀ - r) * (x₁ - r)) ^ 2 → asymptoticErrorConst f r`
as `(x₀, x₁) → (r, r)` with `x₀ ≠ x₁`, `x₀ ≠ r`, `x₁ ≠ r`. -/
theorem iciStep_sub_div_sq_tendsto {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    Tendsto
      (fun p : 𝕜 × 𝕜 ↦ (iciStep f (deriv f) p.1 p.2 - r) / ((p.1 - r) * (p.2 - r)) ^ 2)
      (𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r})
      (𝓝 (asymptoticErrorConst f r)) := by
  obtain ⟨g, ρ, δ, M₄, hρ_pos, hδ_pos, -, hg0, hg_on, hg_props, -, hx_props, hg4⟩ :=
    exists_localInverse_contDiff4 hf hfr hf'
  have hg_at : ContDiffAt 𝕜 4 g 0 := hg_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ_pos))
  have hdiag := tendsto_divDiff4_diag hg_at
  have hf_cont : ContinuousAt f r := (hf.differentiableAt (by decide)).continuousAt
  have hcomp_diag : Tendsto
      (fun p : 𝕜 × 𝕜 ↦ divDiff4 g 0 (f p.1) (f p.1) (f p.2) (f p.2))
      (𝓝 (r, r)) (𝓝 (iteratedDeriv 4 g 0 / 24)) := by
    rw [Metric.tendsto_nhds] at hdiag ⊢
    intro ε hε
    obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdiag ε hε)
    have h1 : ∀ᶠ p : 𝕜 × 𝕜 in 𝓝 (r, r), dist (f p.1) 0 < δ' := by
      have hc1 : ContinuousAt (fun p : 𝕜 × 𝕜 ↦ f p.1) (r, r) := hf_cont.comp continuousAt_fst
      simpa [hfr] using Metric.tendsto_nhds.mp hc1.tendsto δ' hδ'
    have h2 : ∀ᶠ p : 𝕜 × 𝕜 in 𝓝 (r, r), dist (f p.2) 0 < δ' := by
      have hc2 : ContinuousAt (fun p : 𝕜 × 𝕜 ↦ f p.2) (r, r) := hf_cont.comp continuousAt_snd
      simpa [hfr] using Metric.tendsto_nhds.mp hc2.tendsto δ' hδ'
    filter_upwards [h1, h2] with p hp1 hp2
    exact hball (y := (f p.1, f p.2)) (mem_ball.mpr (max_lt hp1 hp2))
  have hd_at : HasDerivAt f (deriv f r) r := (hf.differentiableAt (by decide)).hasDerivAt
  have hslope_at : Tendsto (fun x : 𝕜 ↦ (f x - f r) / (x - r)) (𝓝[≠] r) (𝓝 (deriv f r)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_at).congr fun x ↦ ?_
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  set F : 𝕜 × 𝕜 → 𝕜 := fun p ↦
    -((f p.1 - f r) / (p.1 - r)) ^ 2 * ((f p.2 - f r) / (p.2 - r)) ^ 2 *
      divDiff4 g 0 (f p.1) (f p.1) (f p.2) (f p.2)
  have hF_lim : -(deriv f r) ^ 2 * (deriv f r) ^ 2 * (iteratedDeriv 4 g 0 / 24) =
      asymptoticErrorConst f r := by
    rw [hg4, asymptoticErrorConst_def]
    field_simp [hf']
    ring
  let l : Filter (𝕜 × 𝕜) := 𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r}
  have hl_fst : Tendsto Prod.fst l (𝓝[≠] r) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inf_left continuous_fst.continuousAt, ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun p hp ↦ hp.2.1
  have hl_snd : Tendsto Prod.snd l (𝓝[≠] r) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inf_left continuous_snd.continuousAt, ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun p hp ↦ hp.2.2
  have hF_tend : Tendsto F l (𝓝 (asymptoticErrorConst f r)) := by
    rw [← hF_lim]
    exact (((hslope_at.comp hl_fst).pow 2).neg.mul ((hslope_at.comp hl_snd).pow 2)).mul
      (hcomp_diag.mono_left inf_le_left)
  refine hF_tend.congr' ?_
  have hball1 : ∀ᶠ p : 𝕜 × 𝕜 in l, p.1 ∈ ball r δ :=
    tendsto_inf_left continuous_fst.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
  have hball2 : ∀ᶠ p : 𝕜 × 𝕜 in l, p.2 ∈ ball r δ :=
    tendsto_inf_left continuous_snd.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
  have hset : ∀ᶠ p : 𝕜 × 𝕜 in l, p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  filter_upwards [hball1, hball2, hset] with p hp1 hp2 ⟨hne, hp1r, hp2r⟩
  obtain ⟨hf1_mem, hg1_inv, hd1⟩ := hx_props p.1 hp1
  obtain ⟨hf2_mem, hg2_inv, hd2⟩ := hx_props p.2 hp2
  have hsub := iciStep_sub_root_eq hg_on hg0 hρ_pos hg_props hf1_mem hf2_mem hg1_inv hg2_inv
    hd1 hd2 hne
  have hp1_sub : p.1 - r ≠ 0 := sub_ne_zero.mpr hp1r
  have hp2_sub : p.2 - r ≠ 0 := sub_ne_zero.mpr hp2r
  dsimp only [F]
  rw [hfr, sub_zero, sub_zero, hsub]
  field_simp [hp1_sub, hp2_sub]

/-- Residual error normalized by iterate errors:
`f (iciStep f (deriv f) x₀ x₁) / ((x₀ - r) * (x₁ - r)) ^ 2 → deriv f r * asymptoticErrorConst f r`
as `(x₀, x₁) → (r, r)` with `x₀ ≠ x₁`, `x₀ ≠ r`, `x₁ ≠ r`. -/
theorem iciStep_residual_iterate_tendsto {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    Tendsto
      (fun p : 𝕜 × 𝕜 ↦ f (iciStep f (deriv f) p.1 p.2) / ((p.1 - r) * (p.2 - r)) ^ 2)
      (𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r})
      (𝓝 (deriv f r * asymptoticErrorConst f r)) := by
  let l : Filter (𝕜 × 𝕜) := 𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r}
  have herr := iciStep_sub_div_sq_tendsto hf hfr hf'
  have hden_zero : Tendsto (fun p : 𝕜 × 𝕜 ↦ ((p.1 - r) * (p.2 - r)) ^ 2) l (𝓝 0) := by
    refine tendsto_inf_left ?_
    have h1 : Tendsto (fun p : 𝕜 × 𝕜 ↦ p.1 - r) (𝓝 (r, r)) (𝓝 0) := by
      have hc : ContinuousAt (fun p : 𝕜 × 𝕜 ↦ p.1 - r) (r, r) :=
        continuous_fst.continuousAt.sub tendsto_const_nhds
      simpa using hc.tendsto
    have h2 : Tendsto (fun p : 𝕜 × 𝕜 ↦ p.2 - r) (𝓝 (r, r)) (𝓝 0) := by
      have hc : ContinuousAt (fun p : 𝕜 × 𝕜 ↦ p.2 - r) (r, r) :=
        continuous_snd.continuousAt.sub tendsto_const_nhds
      simpa using hc.tendsto
    simpa using (h1.mul h2).pow 2
  have hstep_tend : Tendsto (fun p : 𝕜 × 𝕜 ↦ iciStep f (deriv f) p.1 p.2) l (𝓝 r) := by
    have hdiff : Tendsto (fun p : 𝕜 × 𝕜 ↦
        ((iciStep f (deriv f) p.1 p.2 - r) / ((p.1 - r) * (p.2 - r)) ^ 2) *
          ((p.1 - r) * (p.2 - r)) ^ 2) l (𝓝 0) := by
      simpa using herr.mul hden_zero
    have hdiff' : Tendsto (fun p : 𝕜 × 𝕜 ↦ iciStep f (deriv f) p.1 p.2 - r) l (𝓝 0) := by
      refine hdiff.congr' ?_
      have hset : ∀ᶠ p : 𝕜 × 𝕜 in l, p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r :=
        eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
      filter_upwards [hset] with p ⟨_, hp1, hp2⟩
      have hne : ((p.1 - r) * (p.2 - r)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hp1) (sub_ne_zero.mpr hp2))
      exact div_mul_cancel₀ _ hne
    simpa using hdiff'.add (tendsto_const_nhds (x := r))
  let secF : 𝕜 → 𝕜 := fun y ↦ if y = r then deriv f r else (f y - f r) / (y - r)
  have hd_r : HasDerivAt f (deriv f r) r := (hf.differentiableAt (by decide)).hasDerivAt
  have hsec_eq_r : secF r = deriv f r := by simp [secF]
  have hsec_cont : ContinuousAt secF r := by
    rw [ContinuousAt, hsec_eq_r, Metric.tendsto_nhds_nhds]
    have hsl := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd_r)
    intro ε hε
    obtain ⟨δ, hδ, hmem⟩ := hsl ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    by_cases hyr : y = r
    · simp [secF, hyr, hε]
    · have hmem' := hmem hyr hy
      simpa [secF, hyr, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hmem'
  have hprod : Tendsto (fun p : 𝕜 × 𝕜 ↦
      secF (iciStep f (deriv f) p.1 p.2) *
        ((iciStep f (deriv f) p.1 p.2 - r) / ((p.1 - r) * (p.2 - r)) ^ 2))
      l (𝓝 (deriv f r * asymptoticErrorConst f r)) :=
    ((hsec_eq_r ▸ hsec_cont.tendsto).comp hstep_tend).mul herr
  refine hprod.congr' ?_
  refine Eventually.of_forall fun p ↦ ?_
  dsimp only
  by_cases hp : iciStep f (deriv f) p.1 p.2 = r
  · simp [secF, hp, hfr]
  · have hne : iciStep f (deriv f) p.1 p.2 - r ≠ 0 := sub_ne_zero.mpr hp
    have hsec_val : secF (iciStep f (deriv f) p.1 p.2) =
        f (iciStep f (deriv f) p.1 p.2) / (iciStep f (deriv f) p.1 p.2 - r) := by
      simp only [secF, hp, ite_false, hfr, sub_zero]
    rw [hsec_val]
    field_simp [hne]

/-- Residual-to-residual asymptotic expansion:
`f (iciStep f (deriv f) x₀ x₁) / (f x₀ * f x₁) ^ 2 → residualErrorConst f r`
as `(x₀, x₁) → (r, r)` with `x₀ ≠ x₁`, `x₀ ≠ r`, `x₁ ≠ r`. -/
theorem iciStep_residual_ratio_tendsto {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    Tendsto
      (fun p : 𝕜 × 𝕜 ↦ f (iciStep f (deriv f) p.1 p.2) / (f p.1 * f p.2) ^ 2)
      (𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r})
      (𝓝 (residualErrorConst f r)) := by
  let l : Filter (𝕜 × 𝕜) := 𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r}
  have hres := iciStep_residual_iterate_tendsto hf hfr hf'
  have hd_at : HasDerivAt f (deriv f r) r := (hf.differentiableAt (by decide)).hasDerivAt
  have hslope_at : Tendsto (fun x : 𝕜 ↦ (f x - f r) / (x - r)) (𝓝[≠] r) (𝓝 (deriv f r)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_at).congr fun x ↦ ?_
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hl_fst : Tendsto Prod.fst l (𝓝[≠] r) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inf_left continuous_fst.continuousAt, ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun p hp ↦ hp.2.1
  have hl_snd : Tendsto Prod.snd l (𝓝[≠] r) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inf_left continuous_snd.continuousAt, ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun p hp ↦ hp.2.2
  have hden : Tendsto (fun p : 𝕜 × 𝕜 ↦
      ((f p.1 - f r) / (p.1 - r)) ^ 2 * ((f p.2 - f r) / (p.2 - r)) ^ 2)
      l (𝓝 (deriv f r ^ 2 * deriv f r ^ 2)) :=
    ((hslope_at.comp hl_fst).pow 2).mul ((hslope_at.comp hl_snd).pow 2)
  have hden_ne : deriv f r ^ 2 * deriv f r ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hf') (pow_ne_zero 2 hf')
  have hdiv := hres.div hden hden_ne
  have hlim_eq : (deriv f r * asymptoticErrorConst f r) / (deriv f r ^ 2 * deriv f r ^ 2) =
      residualErrorConst f r := by
    rw [asymptoticErrorConst_def, residualErrorConst_def]
    field_simp [hf']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  have hset : ∀ᶠ p : 𝕜 × 𝕜 in l, p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  filter_upwards [hset] with p ⟨_, hp1, hp2⟩
  have h1 : p.1 - r ≠ 0 := sub_ne_zero.mpr hp1
  have h2 : p.2 - r ≠ 0 := sub_ne_zero.mpr hp2
  simp only [Pi.div_apply, hfr, sub_zero]
  field_simp [h1, h2]

/-- Local quadratic-product error bound for a single `iciStep` near a simple root `r`:
`‖iciStep f (deriv f) x₀ x₁ - r‖ ≤ C * (‖x₀ - r‖ * ‖x₁ - r‖) ^ 2` for all `x₀ ≠ x₁` in a
sufficiently small ball `ball r δ`. -/
theorem exists_ball_iciStep_sub_le {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃x₀ x₁ : 𝕜⦄, x₀ ∈ ball r δ → x₁ ∈ ball r δ → x₀ ≠ x₁ →
      ‖iciStep f (deriv f) x₀ x₁ - r‖ ≤ C * (‖x₀ - r‖ * ‖x₁ - r‖) ^ 2 := by
  obtain ⟨g, ρ, δ₁, M₄, hρ_pos, hδ₁_pos, hM₄_pos, hg0, hg_on, hg_props, hM₄_bnd, hx_props, -⟩ :=
    exists_localInverse_contDiff4 hf hfr hf'
  obtain ⟨δ₂, hδ₂_pos, hf_on⟩ := exists_ball_contDiffOn_of_at hf
  let δ : ℝ := min δ₁ (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hδ₂_pos)
  have hcb_sub : closedBall r δ ⊆ ball r δ₂ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
  have hf1_on : ContDiffOn 𝕜 1 f (ball r δ₂) := hf_on.of_le (by decide)
  have hc1 : ContinuousOn (deriv f) (ball r δ₂) := by
    simpa [iteratedDeriv_one] using
      (hf1_on.continuousOn_iteratedDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
        fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_ball hx).symm
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall r δ).bddAbove_image (hc1.mono hcb_sub).norm
  have hM₁_nn : 0 ≤ M₁ :=
    (norm_nonneg (deriv f r)).trans (hM₁ ⟨r, mem_closedBall_self hδ_pos.le, rfl⟩)
  let C : ℝ := (M₄ / 24) * M₁ ^ 4 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨δ, hδ_pos, C, hC_pos, fun x₀ x₁ hx₀ hx₁ hne ↦ ?_⟩
  have hx₀_1 : x₀ ∈ ball r δ₁ := ball_subset_ball (min_le_left _ _) hx₀
  have hx₁_1 : x₁ ∈ ball r δ₁ := ball_subset_ball (min_le_left _ _) hx₁
  obtain ⟨hf0_mem, hg0_inv, hd0⟩ := hx_props x₀ hx₀_1
  obtain ⟨hf1_mem, hg1_inv, hd1⟩ := hx_props x₁ hx₁_1
  have hsub := iciStep_sub_root_eq hg_on hg0 hρ_pos hg_props hf0_mem hf1_mem hg0_inv hg1_inv
    hd0 hd1 hne
  have hdiv : ‖divDiff4 g 0 (f x₀) (f x₀) (f x₁) (f x₁)‖ ≤ M₄ / 24 :=
    norm_divDiff4_le hg_on (mem_ball_self hρ_pos) hf0_mem hf0_mem hf1_mem hf1_mem hM₄_bnd
  have hlip : ∀ x ∈ ball r δ, ‖f x‖ ≤ M₁ * ‖x - r‖ := by
    intro x hx
    have hx2 : x ∈ ball r δ₂ := (ball_subset_closedBall.trans hcb_sub) hx
    have hr2 : r ∈ ball r δ₂ := mem_ball_self hδ₂_pos
    have hdiff := divDiff1_sub_eq hf1_on hr2 hx2
    rw [hfr, sub_zero, mul_comm] at hdiff
    have hint : ‖divDiff1 f r x‖ ≤ M₁ := by
      have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖deriv f (r + (t : 𝕜) * (x - r))‖ ≤ M₁ := by
        intro t ht
        rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
        have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
        have hconv : r + (t : 𝕜) * (x - r) = (1 - t) • r + t • x := by
          rw [RCLike.real_smul_eq_coe_mul (K := 𝕜) (1 - t) r,
            RCLike.real_smul_eq_coe_mul (K := 𝕜) t x, RCLike.ofReal_sub, RCLike.ofReal_one]
          ring
        have hmem : r + (t : 𝕜) * (x - r) ∈ closedBall r δ := by
          rw [hconv]
          exact ball_subset_closedBall
            ((convex_ball r δ) (mem_ball_self hδ_pos) hx (sub_nonneg.mpr ht_cc.2)
              ht_cc.1 (sub_add_cancel 1 t))
        exact hM₁ ⟨_, hmem, rfl⟩
      rw [divDiff1_def]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle
    calc
      ‖f x‖ = ‖divDiff1 f r x * (x - r)‖ := by rw [hdiff]
      _ = ‖divDiff1 f r x‖ * ‖x - r‖ := norm_mul _ _
      _ ≤ M₁ * ‖x - r‖ := mul_le_mul_of_nonneg_right hint (norm_nonneg _)
  have hf0_le : ‖f x₀‖ ≤ M₁ * ‖x₀ - r‖ := hlip x₀ hx₀
  have hf1_le : ‖f x₁‖ ≤ M₁ * ‖x₁ - r‖ := hlip x₁ hx₁
  rw [hsub, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow]
  have hbnd1 : ‖f x₀‖ ^ 2 * ‖f x₁‖ ^ 2 ≤ (M₁ * ‖x₀ - r‖) ^ 2 * (M₁ * ‖x₁ - r‖) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf0_le 2)
      (pow_le_pow_left₀ (norm_nonneg _) hf1_le 2) (sq_nonneg _) (sq_nonneg _)
  calc
    ‖f x₀‖ ^ 2 * ‖f x₁‖ ^ 2 * ‖divDiff4 g 0 (f x₀) (f x₀) (f x₁) (f x₁)‖
      ≤ (M₁ * ‖x₀ - r‖) ^ 2 * (M₁ * ‖x₁ - r‖) ^ 2 * (M₄ / 24) :=
        mul_le_mul hbnd1 hdiv (norm_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (M₄ / 24) * M₁ ^ 4 * (‖x₀ - r‖ * ‖x₁ - r‖) ^ 2 := by ring
    _ ≤ C * (‖x₀ - r‖ * ‖x₁ - r‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (by simp [C]) (sq_nonneg _)

end AsymptoticExpansion

/-- Backward-error property: every iterate `x_k = iciOrbit f f' x₀ k` is an exact root of the
perturbed equation `F(x) = f(x) - y_k` where `y_k = f(x_k)`. -/
theorem iciOrbit_backward_error {K : Type*} [Field K] (f f' : K → K) (x₀ : K) (k : ℕ) :
    let x := iciOrbit f f' x₀ k
    let y := f x
    (fun z ↦ f z - y) x = 0 :=
  sub_self (f (iciOrbit f f' x₀ k))

/-! ### 2. Log-Error Recurrence Solution and Order `1 + √3` (Section 4) -/

/-- Exact solution of the logarithmic error recurrence: any positive sequence `ε : ℕ → ℝ`
satisfying `ε (n + 2) = (ε n * ε (n + 1)) ^ 2` satisfies `ln ε_{n+2} = 2 (ln ε_{n+1} + ln ε_n)`,
matches `linearRecurrenceTwo (ln ε_0) (ln ε_1) n` identically, and whenever `ε_1 ≤ ε_0 < 1`
satisfies `ln ε_{n+1} / ln ε_n → twoStepOrder = 1 + √3`. -/
theorem log_error_recurrence_solution {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (hrec : ∀ n, ε (n + 2) = (ε n * ε (n + 1)) ^ 2) :
    (∀ n, Real.log (ε (n + 2)) = 2 * (Real.log (ε (n + 1)) + Real.log (ε n))) ∧
    (∀ n, Real.log (ε n) = linearRecurrenceTwo (Real.log (ε 0)) (Real.log (ε 1)) n) ∧
    (ε 1 ≤ ε 0 → ε 0 < 1 →
      Tendsto (fun n ↦ Real.log (ε (n + 1)) / Real.log (ε n)) atTop (𝓝 twoStepOrder)) := by
  have hlog_rec : ∀ n, Real.log (ε (n + 2)) = 2 * (Real.log (ε (n + 1)) + Real.log (ε n)) := by
    intro n
    rw [hrec n, Real.log_pow, Real.log_mul (hpos n).ne' (hpos (n + 1)).ne']
    push_cast
    ring
  have hbinet :
      ∀ n, Real.log (ε n) = linearRecurrenceTwo (Real.log (ε 0)) (Real.log (ε 1)) n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih0 ih1 =>
      rw [linearRecurrenceTwo_succ_succ, ← ih0, ← ih1, hlog_rec n]
  refine ⟨hlog_rec, hbinet, fun h10 h01 ↦ ?_⟩
  have hne : Real.log (ε 1) ≠ twoStepConjugate * Real.log (ε 0) := by
    have hlog0_neg : Real.log (ε 0) < 0 := Real.log_neg (hpos 0) h01
    have hlog1_le : Real.log (ε 1) ≤ Real.log (ε 0) := Real.log_le_log (hpos 1) h10
    have hconj_lt : twoStepConjugate < 1 := by
      have hsq : (0 : ℝ) < √3 := by positivity
      rw [twoStepConjugate_def]
      linarith
    have hmul : Real.log (ε 0) < twoStepConjugate * Real.log (ε 0) := by
      simpa using mul_lt_mul_of_neg_right hconj_lt hlog0_neg
    linarith
  have hlim := tendsto_linearRecurrenceTwo_div_succ hne
  exact hlim.congr fun n ↦ by rw [← hbinet (n + 1), ← hbinet n]

/-! ### 3. Guarded & Unguarded Local Convergence and Exact Order `1 + √3` (Section 4) -/

section GuardedOrbitDefs

/-- Root-stopped Inverse Cubic Iteration step: agrees identically with `iciStep f f' x₀ x₁`
whenever `f x₁ ≠ 0` and `x₀ ≠ x₁`, returns `x₁` if `f x₁ = 0`, and falls back to `newtonScalarStep`
if `x₀ = x₁`. -/
def guardedIciStep {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ x₁ : K) : K :=
  if f x₁ = 0 then x₁
  else if x₀ = x₁ then newtonScalarStep f f' x₁
  else iciStep f f' x₀ x₁

/-- Definitional unfolding of `guardedIciStep`. -/
theorem guardedIciStep_def {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ x₁ : K) :
    guardedIciStep f f' x₀ x₁ =
      if f x₁ = 0 then x₁
      else if x₀ = x₁ then newtonScalarStep f f' x₁
      else iciStep f f' x₀ x₁ :=
  rfl

/-- Agreement of `guardedIciStep` with `iciStep` when `f x₁ ≠ 0` and `x₀ ≠ x₁`. -/
@[simp]
theorem guardedIciStep_eq_iciStep {K : Type*} [Field K] [DecidableEq K] {f f' : K → K} {x₀ x₁ : K}
    (h1 : f x₁ ≠ 0) (hx : x₀ ≠ x₁) :
    guardedIciStep f f' x₀ x₁ = iciStep f f' x₀ x₁ := by
  simp only [guardedIciStep_def, h1, hx, ite_false]

/-- Root-stopped two-point Inverse Cubic Iteration orbit starting from `(x₀, x₁)`. -/
def guardedIciPairOrbit {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ x₁ : K) : ℕ → K
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
      guardedIciStep f f' (guardedIciPairOrbit f f' x₀ x₁ n)
        (guardedIciPairOrbit f f' x₀ x₁ (n + 1))

/-- Initial term `guardedIciPairOrbit f f' x₀ x₁ 0 = x₀`. -/
@[simp]
theorem guardedIciPairOrbit_zero {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ x₁ : K) :
    guardedIciPairOrbit f f' x₀ x₁ 0 = x₀ :=
  rfl

/-- Second term `guardedIciPairOrbit f f' x₀ x₁ 1 = x₁`. -/
@[simp]
theorem guardedIciPairOrbit_one {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ x₁ : K) :
    guardedIciPairOrbit f f' x₀ x₁ 1 = x₁ :=
  rfl

/-- Two-step recurrence relation for `guardedIciPairOrbit`. -/
@[simp]
theorem guardedIciPairOrbit_succ_succ {K : Type*} [Field K] [DecidableEq K] (f f' : K → K)
    (x₀ x₁ : K) (n : ℕ) :
    guardedIciPairOrbit f f' x₀ x₁ (n + 2) =
      guardedIciStep f f' (guardedIciPairOrbit f f' x₀ x₁ n)
        (guardedIciPairOrbit f f' x₀ x₁ (n + 1)) :=
  rfl

/-- Root-stopped single-initial-guess ICI orbit initialized with one Newton step
`x₁ = newtonScalarStep f f' x₀`. -/
def guardedIciOrbit {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K) : ℕ → K :=
  guardedIciPairOrbit f f' x₀ (newtonScalarStep f f' x₀)

/-- Definitional unfolding of `guardedIciOrbit`. -/
theorem guardedIciOrbit_def {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K) :
    guardedIciOrbit f f' x₀ = guardedIciPairOrbit f f' x₀ (newtonScalarStep f f' x₀) :=
  rfl

/-- Initial term `guardedIciOrbit f f' x₀ 0 = x₀`. -/
@[simp]
theorem guardedIciOrbit_zero {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K) :
    guardedIciOrbit f f' x₀ 0 = x₀ :=
  rfl

/-- First iterate `guardedIciOrbit f f' x₀ 1 = newtonScalarStep f f' x₀`. -/
@[simp]
theorem guardedIciOrbit_one {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K) :
    guardedIciOrbit f f' x₀ 1 = newtonScalarStep f f' x₀ :=
  rfl

/-- Two-step recurrence relation for `guardedIciOrbit`. -/
@[simp]
theorem guardedIciOrbit_succ_succ {K : Type*} [Field K] [DecidableEq K] (f f' : K → K) (x₀ : K)
    (n : ℕ) :
    guardedIciOrbit f f' x₀ (n + 2) =
      guardedIciStep f f' (guardedIciOrbit f f' x₀ n) (guardedIciOrbit f f' x₀ (n + 1)) :=
  rfl

end GuardedOrbitDefs

section LocalConvergenceProofs

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Local super-exponential convergence and order-`1 + √3` decay of `guardedIciPairOrbit` near a
simple root `r`: whenever `x₀, x₁ ∈ ball r δ` with `x₀ ≠ x₁` (or `x₁ = r`), the sequence
converges to `r` and satisfies `‖x n - r‖ ≤ C ^ (-1 / 3) * η ^ (twoStepOrder ^ n)` with
`η ∈ [0, 1)`. -/
theorem exists_ball_guardedIciPairOrbit_converges {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∃ C > 0, (∀ u ∈ ball r δ, ∀ v ∈ ball r δ, f u = f v → u = v) ∧
      ∀ ⦃x₀ x₁ : 𝕜⦄, x₀ ∈ ball r δ → x₁ ∈ ball r δ → (x₀ ≠ x₁ ∨ x₁ = r) →
        Tendsto (guardedIciPairOrbit f (deriv f) x₀ x₁) atTop (𝓝 r) ∧
        (∀ n, guardedIciPairOrbit f (deriv f) x₀ x₁ n ∈ ball r δ ∧
          (guardedIciPairOrbit f (deriv f) x₀ x₁ n ≠ guardedIciPairOrbit f (deriv f) x₀ x₁ (n + 1) ∨
            guardedIciPairOrbit f (deriv f) x₀ x₁ (n + 1) = r)) ∧
        (∀ n, ‖guardedIciPairOrbit f (deriv f) x₀ x₁ (n + 2) - r‖ ≤
          C * (‖guardedIciPairOrbit f (deriv f) x₀ x₁ n - r‖ *
            ‖guardedIciPairOrbit f (deriv f) x₀ x₁ (n + 1) - r‖) ^ 2) ∧
        (∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ n,
          ‖guardedIciPairOrbit f (deriv f) x₀ x₁ n - r‖ ≤
            C ^ (-(1 : ℝ) / 3) * η ^ (twoStepOrder ^ n)) := by
  obtain ⟨δ₀, hδ₀_pos, C₀, hC₀_pos, hstep⟩ := exists_ball_iciStep_sub_le hf hfr hf'
  obtain ⟨g, ρ_loc, δ_loc, M_loc, hρ_loc, hδ_loc_pos, hM_loc, hg0, hg_on_loc, hg_props_loc,
    hM_bnd_loc, hx_loc, hg4_loc⟩ := exists_localInverse_contDiff4 hf hfr hf'
  have hC₀_1 : 1 < C₀ + 1 := lt_add_of_pos_left 1 hC₀_pos
  have hC₀_1_pos : 0 < C₀ + 1 := zero_lt_one.trans hC₀_1
  let C : ℝ := C₀ + 1
  let δ : ℝ := min (min δ₀ δ_loc) ((2 * C)⁻¹)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ_loc_pos) (inv_pos.mpr (by positivity))
  have hδ_le0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_loc : δ ≤ δ_loc := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_inv : δ ≤ (2 * C)⁻¹ := min_le_right _ _
  have hδ_lt_one : δ < 1 := hδ_le_inv.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hC₀_le : C₀ ≤ C := le_add_of_nonneg_right zero_le_one
  have hC_half : C * (2 * C)⁻¹ = (1 : ℝ) / 2 := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hC₀_1_pos.ne', one_mul]
    norm_num
  have hinv_rpow : (2 * C)⁻¹ < C ^ (-(1 : ℝ) / 3) := by
    have h3 : ((1 : ℝ) / 3 : ℝ) ≤ (1 : ℝ) := by norm_num
    have hC_pow : C ^ ((1 : ℝ) / 3) ≤ C ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hC₀_1.le h3
    rw [Real.rpow_one] at hC_pow
    have hC_lt : C ^ ((1 : ℝ) / 3) < 2 * C := by linarith
    have hpos_pow : 0 < C ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hC₀_1_pos _
    rw [show (-(1 : ℝ) / 3 : ℝ) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hC₀_1_pos.le]
    exact inv_strictAnti₀ hpos_pow hC_lt
  have hinj : ∀ u ∈ ball r δ, ∀ v ∈ ball r δ, f u = f v → u = v := by
    intro u hu v hv hfv
    have hu_inv : g (f u) = u := (hx_loc u (ball_subset_ball hδ_le_loc hu)).2.1
    have hv_inv : g (f v) = v := (hx_loc v (ball_subset_ball hδ_le_loc hv)).2.1
    rw [← hu_inv, ← hv_inv, hfv]
  have hroot_only : ∀ x ∈ ball r δ, f x = 0 → x = r :=
    fun x hx hfx ↦ hinj x hx r (mem_ball_self hδ_pos) (hfx.trans hfr.symm)
  refine ⟨δ, hδ_pos, C, hC₀_1_pos, hinj, fun x₀ x₁ hx₀ hx₁ hinit ↦ ?_⟩
  let x : ℕ → 𝕜 := guardedIciPairOrbit f (deriv f) x₀ x₁
  have hstep_small : ∀ ⦃u v : 𝕜⦄, u ∈ ball r δ → v ∈ ball r δ → (u ≠ v ∨ v = r) →
      ‖guardedIciStep f (deriv f) u v - r‖ ≤ C * (‖u - r‖ * ‖v - r‖) ^ 2 ∧
      ‖guardedIciStep f (deriv f) u v - r‖ ≤ (1 / 4) * ‖v - r‖ ∧
      (guardedIciStep f (deriv f) u v ≠ v ∨ guardedIciStep f (deriv f) u v = r) := by
    intro u v hu hv hcond
    by_cases hfv : f v = 0
    · obtain rfl : v = r := hroot_only v hv hfv
      simp only [guardedIciStep_def, hfr, ite_true, sub_self, norm_zero, mul_zero]
      norm_num
    · have hv_ne : v ≠ r := fun eq_ ↦ hfv (eq_ ▸ hfr)
      have huv : u ≠ v := hcond.resolve_right hv_ne
      have hst := hstep (ball_subset_ball hδ_le0 hu) (ball_subset_ball hδ_le0 hv) huv
      have hst1 : ‖guardedIciStep f (deriv f) u v - r‖ ≤ C * (‖u - r‖ * ‖v - r‖) ^ 2 := by
        rw [guardedIciStep_eq_iciStep hfv huv]
        exact hst.trans (mul_le_mul_of_nonneg_right hC₀_le (sq_nonneg _))
      refine ⟨hst1, ?_⟩
      rw [mem_ball, dist_eq_norm] at hu hv
      have hu_lt : ‖u - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hu hδ_le_inv
      have hv_lt : ‖v - r‖ < 1 := lt_trans hv hδ_lt_one
      have hcontract : ‖guardedIciStep f (deriv f) u v - r‖ ≤ (1 / 4) * ‖v - r‖ := by
        have h2 : C * ‖u - r‖ ≤ 1 / 2 := by
          calc
            C * ‖u - r‖ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hu_lt.le hC₀_1_pos.le
            _ = 1 / 2 := hC_half
        have h3 : ‖u - r‖ * ‖v - r‖ ≤ 1 / 2 := by
          have h4 : ‖u - r‖ ≤ 1 / 2 :=
            le_trans hu_lt.le (inv_le_of_inv_le₀ (by norm_num) (by linarith))
          exact (mul_le_mul h4 hv_lt.le (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
        calc
          ‖guardedIciStep f (deriv f) u v - r‖
            ≤ C * (‖u - r‖ * ‖v - r‖) ^ 2 := hst1
          _ = (C * ‖u - r‖) * (‖u - r‖ * ‖v - r‖) * ‖v - r‖ := by ring
          _ ≤ (1 / 2) * (1 / 2) * ‖v - r‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul h2 h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
          _ = (1 / 4) * ‖v - r‖ := by ring
      refine ⟨hcontract, Or.inl fun heq ↦ ?_⟩
      rw [heq] at hcontract
      have hpos_v : 0 < ‖v - r‖ := norm_sub_pos_iff.mpr hv_ne
      linarith
  have hinv :
      ∀ n : ℕ, x n ∈ ball r δ ∧ x (n + 1) ∈ ball r δ ∧ (x n ≠ x (n + 1) ∨ x (n + 1) = r) := by
    intro n
    induction n with
    | zero => exact ⟨hx₀, hx₁, hinit⟩
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hcond⟩
      obtain ⟨_, hcontract, hnext⟩ := hstep_small hk0 hk1 hcond
      have hk1' := hk1
      rw [mem_ball, dist_eq_norm] at hk1'
      have hk2_ball : x (k + 2) ∈ ball r δ := by
        rw [mem_ball, dist_eq_norm]
        have hk2_eq : x (k + 2) = guardedIciStep f (deriv f) (x k) (x (k + 1)) := rfl
        rw [hk2_eq]
        linarith [norm_nonneg (x (k + 1) - r)]
      exact ⟨hk1, hk2_ball, hnext.imp Ne.symm id⟩
  have hrec : ∀ n : ℕ, ‖x (n + 2) - r‖ ≤ C * (‖x n - r‖ * ‖x (n + 1) - r‖) ^ 2 :=
    fun n ↦ (hstep_small (hinv n).1 (hinv n).2.1 (hinv n).2.2).1
  have hrec_abs : ∀ n : ℕ, |‖x (n + 2) - r‖| ≤ C * (|‖x n - r‖| * |‖x (n + 1) - r‖|) ^ 2 := by
    intro n
    simpa only [abs_of_nonneg (norm_nonneg _)] using hrec n
  have hmax : max |‖x 0 - r‖| |‖x 1 - r‖| < C ^ (-(1 : ℝ) / 3) := by
    have hx0' := hx₀
    have hx1' := hx₁
    rw [mem_ball, dist_eq_norm] at hx0' hx1'
    have h0_lt : ‖x 0 - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hx0' hδ_le_inv
    have h1_lt : ‖x 1 - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hx1' hδ_le_inv
    have h0 : |‖x 0 - r‖| < (2 * C)⁻¹ := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact h0_lt
    have h1 : |‖x 1 - r‖| < (2 * C)⁻¹ := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact h1_lt
    exact lt_trans (max_lt h0 h1) hinv_rpow
  obtain ⟨η, hη, hdec, htend_norm⟩ :=
    exists_decay_of_mul_sq_recurrence (e := fun n ↦ ‖x n - r‖) hC₀_1_pos hrec_abs hmax
  have htend : Tendsto x atTop (𝓝 r) := tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact ⟨htend, fun n ↦ ⟨(hinv n).1, (hinv n).2.2⟩, hrec,
    ⟨η, hη, fun n ↦ by simpa only [abs_of_nonneg (norm_nonneg _)] using hdec n⟩⟩

/-- Local super-exponential convergence of the unguarded two-point orbit `iciPairOrbit` near a
simple root `r` whenever consecutive iterates do not hit `r` prematurely (`x n ≠ r`). -/
theorem exists_ball_iciPairOrbit_converges {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃x₀ x₁ : 𝕜⦄, x₀ ∈ ball r δ → x₁ ∈ ball r δ →
      x₀ ≠ x₁ → (∀ n, iciPairOrbit f (deriv f) x₀ x₁ n ≠ r) →
      Tendsto (iciPairOrbit f (deriv f) x₀ x₁) atTop (𝓝 r) ∧
      (∀ n, ‖iciPairOrbit f (deriv f) x₀ x₁ (n + 2) - r‖ ≤
        C * (‖iciPairOrbit f (deriv f) x₀ x₁ n - r‖ *
          ‖iciPairOrbit f (deriv f) x₀ x₁ (n + 1) - r‖) ^ 2) ∧
      (∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ n,
        ‖iciPairOrbit f (deriv f) x₀ x₁ n - r‖ ≤ C ^ (-(1 : ℝ) / 3) * η ^ (twoStepOrder ^ n)) := by
  obtain ⟨δ₀, hδ₀_pos, C₀, hC₀_pos, hstep⟩ := exists_ball_iciStep_sub_le hf hfr hf'
  have hC : 1 < C₀ + 1 := lt_add_of_pos_left 1 hC₀_pos
  have hC_pos : 0 < C₀ + 1 := zero_lt_one.trans hC
  let C : ℝ := C₀ + 1
  have hC₀_le : C₀ ≤ C := le_add_of_nonneg_right zero_le_one
  let δ : ℝ := min δ₀ ((2 * C)⁻¹)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (inv_pos.mpr (by positivity))
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_inv : δ ≤ (2 * C)⁻¹ := min_le_right _ _
  have hδ_lt_one : δ < 1 := hδ_le_inv.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hC_half : C * (2 * C)⁻¹ = (1 : ℝ) / 2 := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
    norm_num
  have hinv_rpow : (2 * C)⁻¹ < C ^ (-(1 : ℝ) / 3) := by
    have h3 : ((1 : ℝ) / 3 : ℝ) ≤ (1 : ℝ) := by norm_num
    have hC_pow : C ^ ((1 : ℝ) / 3) ≤ C ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hC.le h3
    rw [Real.rpow_one] at hC_pow
    have hC_lt : C ^ ((1 : ℝ) / 3) < 2 * C := by linarith
    have hpos_pow : 0 < C ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hC_pos _
    rw [show (-(1 : ℝ) / 3 : ℝ) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hC_pos.le]
    exact inv_strictAnti₀ hpos_pow hC_lt
  refine ⟨δ, hδ_pos, C, hC_pos, fun x₀ x₁ hx₀ hx₁ hne hnr ↦ ?_⟩
  let x : ℕ → 𝕜 := iciPairOrbit f (deriv f) x₀ x₁
  have hstep_u : ∀ ⦃u v : 𝕜⦄, u ∈ ball r δ → v ∈ ball r δ → u ≠ v → v ≠ r →
      ‖iciStep f (deriv f) u v - r‖ ≤ C * (‖u - r‖ * ‖v - r‖) ^ 2 ∧
      ‖iciStep f (deriv f) u v - r‖ ≤ (1 / 4) * ‖v - r‖ ∧
      iciStep f (deriv f) u v ≠ v := by
    intro u v hu hv huv hv_nr
    have hst := (hstep (ball_subset_ball hδ_le0 hu) (ball_subset_ball hδ_le0 hv) huv).trans
      (mul_le_mul_of_nonneg_right hC₀_le (sq_nonneg _))
    rw [mem_ball, dist_eq_norm] at hu hv
    have hu_lt : ‖u - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hu hδ_le_inv
    have hv_lt : ‖v - r‖ < 1 := lt_trans hv hδ_lt_one
    have hcontract : ‖iciStep f (deriv f) u v - r‖ ≤ (1 / 4) * ‖v - r‖ := by
      have h2 : C * ‖u - r‖ ≤ 1 / 2 := by
        calc
          C * ‖u - r‖ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hu_lt.le hC_pos.le
          _ = 1 / 2 := hC_half
      have h3 : ‖u - r‖ * ‖v - r‖ ≤ 1 / 2 := by
        have h4 : ‖u - r‖ ≤ 1 / 2 :=
          le_trans hu_lt.le (inv_le_of_inv_le₀ (by norm_num) (by linarith))
        exact (mul_le_mul h4 hv_lt.le (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
      calc
        ‖iciStep f (deriv f) u v - r‖
          ≤ C * (‖u - r‖ * ‖v - r‖) ^ 2 := hst
        _ = (C * ‖u - r‖) * (‖u - r‖ * ‖v - r‖) * ‖v - r‖ := by ring
        _ ≤ (1 / 2) * (1 / 2) * ‖v - r‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul h2 h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ = (1 / 4) * ‖v - r‖ := by ring
    refine ⟨hst, hcontract, fun heq ↦ ?_⟩
    rw [heq] at hcontract
    have hpos_v : 0 < ‖v - r‖ := norm_sub_pos_iff.mpr hv_nr
    linarith
  have hinv : ∀ n : ℕ, x n ∈ ball r δ ∧ x (n + 1) ∈ ball r δ ∧ x n ≠ x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hx₀, hx₁, hne⟩
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hk_ne⟩
      obtain ⟨_, hcontract, hnext_ne⟩ := hstep_u hk0 hk1 hk_ne (hnr (k + 1))
      have hk1' := hk1
      rw [mem_ball, dist_eq_norm] at hk1'
      have hk2_ball : x (k + 2) ∈ ball r δ := by
        rw [mem_ball, dist_eq_norm]
        have hk2_eq : x (k + 2) = iciStep f (deriv f) (x k) (x (k + 1)) := rfl
        rw [hk2_eq]
        linarith [norm_nonneg (x (k + 1) - r)]
      exact ⟨hk1, hk2_ball, hnext_ne.symm⟩
  have hrec : ∀ n : ℕ, ‖x (n + 2) - r‖ ≤ C * (‖x n - r‖ * ‖x (n + 1) - r‖) ^ 2 :=
    fun n ↦ (hstep_u (hinv n).1 (hinv n).2.1 (hinv n).2.2 (hnr (n + 1))).1
  have hrec_abs : ∀ n : ℕ, |‖x (n + 2) - r‖| ≤ C * (|‖x n - r‖| * |‖x (n + 1) - r‖|) ^ 2 := by
    intro n
    simpa only [abs_of_nonneg (norm_nonneg _)] using hrec n
  have hmax : max |‖x 0 - r‖| |‖x 1 - r‖| < C ^ (-(1 : ℝ) / 3) := by
    have hx0' := hx₀
    have hx1' := hx₁
    rw [mem_ball, dist_eq_norm] at hx0' hx1'
    have h0_lt : ‖x 0 - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hx0' hδ_le_inv
    have h1_lt : ‖x 1 - r‖ < (2 * C)⁻¹ := lt_of_lt_of_le hx1' hδ_le_inv
    have h0 : |‖x 0 - r‖| < (2 * C)⁻¹ := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact h0_lt
    have h1 : |‖x 1 - r‖| < (2 * C)⁻¹ := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact h1_lt
    exact lt_trans (max_lt h0 h1) hinv_rpow
  obtain ⟨η, hη, hdec, htend_norm⟩ :=
    exists_decay_of_mul_sq_recurrence (e := fun n ↦ ‖x n - r‖) hC_pos hrec_abs hmax
  have htend : Tendsto x atTop (𝓝 r) := tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact ⟨htend, hrec, ⟨η, hη, fun n ↦ by simpa only [abs_of_nonneg (norm_nonneg _)] using hdec n⟩⟩

private lemma exists_ball_guardedIciOrbit_core {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∃ δ₀ > 0, ∃ C > 0, (∀ u ∈ ball r δ₀, ∀ v ∈ ball r δ₀, f u = f v → u = v) ∧
      ∀ ⦃x₀ : 𝕜⦄, x₀ ∈ ball r δ →
        Tendsto (guardedIciOrbit f (deriv f) x₀) atTop (𝓝 r) ∧
        (∀ n : ℕ, guardedIciOrbit f (deriv f) x₀ n ∈ ball r δ₀ ∧
          (guardedIciOrbit f (deriv f) x₀ n ≠ guardedIciOrbit f (deriv f) x₀ (n + 1) ∨
            guardedIciOrbit f (deriv f) x₀ (n + 1) = r)) ∧
        (∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ n,
          ‖guardedIciOrbit f (deriv f) x₀ n - r‖ ≤
            C ^ (-(1 : ℝ) / 3) * η ^ (twoStepOrder ^ n)) := by
  obtain ⟨δ₀, hδ₀_pos, C, hC_pos, hinj₀, hguard⟩ :=
    exists_ball_guardedIciPairOrbit_converges hf hfr hf'
  obtain ⟨δ₁, hδ₁_pos, hf_on⟩ := exists_ball_contDiffOn_of_at hf
  have hf1_on : ContDiffOn 𝕜 1 f (ball r δ₁) := hf_on.of_le (by decide)
  have hf'_cont : ContinuousAt (deriv f) r := by
    have hc1 : ContinuousOn (iteratedDeriv 1 f) (ball r δ₁) :=
      (hf1_on.continuousOn_iteratedDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr
        fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_ball hx).symm
    simpa [iteratedDeriv_one] using hc1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₁_pos))
  obtain ⟨δ₂, hδ₂_pos, hf'_ne⟩ := Metric.eventually_nhds_iff_ball.mp (hf'_cont.eventually_ne hf')
  have hnewt_cont : ContinuousAt (newtonScalarStep f (deriv f)) r := by
    have hfun : newtonScalarStep f (deriv f) = fun x ↦ x - f x / deriv f x := rfl
    rw [hfun]
    exact continuousAt_id.sub ((hf.differentiableAt (by decide)).continuousAt.div hf'_cont hf')
  have hnewt_r : newtonScalarStep f (deriv f) r = r := by
    simp [newtonScalarStep_apply, hfr]
  obtain ⟨δ_newt, hδ_newt_pos, hnewt_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp (hnewt_r ▸ hnewt_cont.tendsto) δ₀ hδ₀_pos
  let δ : ℝ := min δ₀ (min δ_newt δ₂)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hδ_newt_pos hδ₂_pos)
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  refine ⟨δ, hδ_pos, δ₀, hδ₀_pos, C, hC_pos, hinj₀, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_0 : x₀ ∈ ball r δ₀ := ball_subset_ball hδ_le0 hx₀
  have hx₀_newt : dist x₀ r < δ_newt :=
    (mem_ball.mp hx₀).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₀_2 : x₀ ∈ ball r δ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx₀
  have hx₁_0 : newtonScalarStep f (deriv f) x₀ ∈ ball r δ₀ := by
    simpa [mem_ball] using hnewt_ball hx₀_newt
  have hinit : x₀ ≠ newtonScalarStep f (deriv f) x₀ ∨ newtonScalarStep f (deriv f) x₀ = r := by
    by_cases hxr : x₀ = r
    · exact Or.inr (hxr ▸ hnewt_r)
    · left
      intro heq
      have hfx_ne : f x₀ ≠ 0 := fun hfz ↦
        hxr (hinj₀ x₀ hx₀_0 r (mem_ball_self hδ₀_pos) (hfz.trans hfr.symm))
      have hsub : f x₀ / deriv f x₀ = 0 := by
        have : x₀ - f x₀ / deriv f x₀ = x₀ := heq.symm
        linear_combination -this
      rcases div_eq_zero_iff.mp hsub with hfx | hdfx
      · exact hfx_ne hfx
      · exact hf'_ne x₀ hx₀_2 hdfx
  obtain ⟨htend, hinv, -, hdec⟩ := hguard hx₀_0 hx₁_0 hinit
  exact ⟨htend, hinv, hdec⟩

/-- Unconditional single-initial-guess local convergence and order `1 + √3` super-exponential
decay near any simple root `r` of a `C^4` function `f : 𝕜 → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`). -/
theorem iciOrbit_local_convergence {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃x₀ : 𝕜⦄, x₀ ∈ ball r δ →
      Tendsto (guardedIciOrbit f (deriv f) x₀) atTop (𝓝 r) ∧
      (∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ n,
        ‖guardedIciOrbit f (deriv f) x₀ n - r‖ ≤ C ^ (-(1 : ℝ) / 3) * η ^ (twoStepOrder ^ n)) := by
  obtain ⟨δ, hδ, _, _, C, hC, _, hcore⟩ := exists_ball_guardedIciOrbit_core hf hfr hf'
  exact ⟨δ, hδ, C, hC, fun x₀ hx₀ ↦ ⟨(hcore hx₀).1, (hcore hx₀).2.2⟩⟩

/-- Exact Q-order `1 + √3`, R-order `1 + √3`, and asymptotic constant
`‖asymptoticErrorConst f r‖ ^ (1 / √3)` for any non-stationary convergent two-point ICI orbit at
a simple root `r` with `asymptoticErrorConst f r ≠ 0`. -/
theorem iciPairOrbit_exact_order {f : 𝕜 → 𝕜} {r x₀ x₁ : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0)
    (hC : asymptoticErrorConst f r ≠ 0)
    (htend : Tendsto (iciPairOrbit f (deriv f) x₀ x₁) atTop (𝓝 r))
    (hdiff : ∀ᶠ n in atTop,
      iciPairOrbit f (deriv f) x₀ x₁ n ≠ iciPairOrbit f (deriv f) x₀ x₁ (n + 1))
    (hne : ∀ᶠ n in atTop, iciPairOrbit f (deriv f) x₀ x₁ n ≠ r) :
    let x := iciPairOrbit f (deriv f) x₀ x₁
    Tendsto (fun n ↦ ‖x (n + 1) - r‖ / ‖x n - r‖ ^ twoStepOrder) atTop
      (𝓝 (‖asymptoticErrorConst f r‖ ^ (1 / √3))) ∧
    Tendsto (fun n ↦ Real.log ‖x (n + 1) - r‖ / Real.log ‖x n - r‖) atTop
      (𝓝 twoStepOrder) ∧
    Tendsto (fun n ↦ (-Real.log ‖x n - r‖) ^ (1 / (n : ℝ))) atTop
      (𝓝 twoStepOrder) := by
  intro x
  let e : ℕ → ℝ := fun n ↦ ‖x n - r‖
  have hL : 0 < ‖asymptoticErrorConst f r‖ := norm_pos_iff.mpr hC
  have he_ne : ∀ᶠ n in atTop, e n ≠ 0 :=
    hne.mono fun n hn ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  have he_tend : Tendsto e atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hexp := iciStep_sub_div_sq_tendsto hf hfr hf'
  have hp_tend : Tendsto (fun n : ℕ ↦ (x n, x (n + 1))) atTop
      (𝓝 (r, r) ⊓ 𝓟 {p : 𝕜 × 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r}) := by
    rw [tendsto_inf, tendsto_principal]
    refine ⟨?_, ?_⟩
    · rw [nhds_prod_eq]
      exact htend.prodMk (htend.comp (tendsto_add_atTop_nat 1))
    · filter_upwards [hdiff, hne, (tendsto_add_atTop_nat 1).eventually hne] with n h1 h2 h3
      exact ⟨h1, h2, h3⟩
  have hnorm_tend : Tendsto
      (fun n ↦ |e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) atTop
      (𝓝 ‖asymptoticErrorConst f r‖) := by
    have hcomp := (hexp.comp hp_tend).norm
    refine hcomp.congr fun n ↦ ?_
    have hx2 : x (n + 2) = iciStep f (deriv f) (x n) (x (n + 1)) := rfl
    simp only [Function.comp_apply, e, hx2, abs_of_nonneg (norm_nonneg _), norm_div, norm_pow,
      norm_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [e, abs_of_nonneg (norm_nonneg _)] using
      tendsto_abs_div_rpow_twoStepOrder_of_mul_sq_asymptotic hL he_ne he_tend hnorm_tend
  · simpa only [e, abs_of_nonneg (norm_nonneg _)] using
      tendsto_log_div_of_mul_sq_asymptotic hL he_ne he_tend hnorm_tend
  · simpa only [e, abs_of_nonneg (norm_nonneg _)] using
      tendsto_rpow_neg_log_of_mul_sq_asymptotic hL he_ne he_tend hnorm_tend

end LocalConvergenceProofs

/-! ### 4. Exponential Rootfinding Benchmark (Section 4 & Figure 1) -/

/-- Exponential benchmark function `f(x) = (x ^ 2 + x) * exp (-x) - 1 / 3` from Figure 1. -/
noncomputable def expBenchmarkFun (x : ℝ) : ℝ :=
  (x ^ 2 + x) * Real.exp (-x) - 1 / 3

/-- Definitional unfolding of `expBenchmarkFun`. -/
theorem expBenchmarkFun_def (x : ℝ) :
    expBenchmarkFun x = (x ^ 2 + x) * Real.exp (-x) - 1 / 3 :=
  rfl

/-- Smoothness (`C^∞`) of `expBenchmarkFun`. -/
theorem contDiff_expBenchmarkFun : ContDiff ℝ ⊤ expBenchmarkFun := by
  have h : expBenchmarkFun = fun x : ℝ ↦ (x ^ 2 + x) * Real.exp (-x) - 1 / 3 := rfl
  rw [h]
  fun_prop

/-- Analytic derivative of `expBenchmarkFun`: `-(x ^ 2 - x - 1) * Real.exp (-x)`. -/
theorem deriv_expBenchmarkFun (x : ℝ) :
    deriv expBenchmarkFun x = -(x ^ 2 - x - 1) * Real.exp (-x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t) (2 * x + 1) x := by
    convert (hasDerivAt_pow 2 x).add (hasDerivAt_id x) using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hsub : HasDerivAt expBenchmarkFun (-(x ^ 2 - x - 1) * Real.exp (-x)) x := by
    rw [show expBenchmarkFun = fun t : ℝ ↦ (t ^ 2 + t) * Real.exp (-t) - 1 / 3 from rfl]
    convert (h1.mul h2).sub_const (1 / 3 : ℝ) using 1
    ring
  exact hsub.deriv

/-- Away from its critical points `(1 ± √5) / 2 < 2`, `expBenchmarkFun` has strictly negative
derivative throughout `[2, ∞)`. -/
theorem deriv_expBenchmarkFun_neg_of_ge_two {x : ℝ} (hx : 2 ≤ x) :
    deriv expBenchmarkFun x < 0 := by
  have hderiv := deriv_expBenchmarkFun x
  have hquad : 0 < x ^ 2 - x - 1 := by nlinarith
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [hderiv]
  nlinarith

/-- Existence and uniqueness of a simple real root `r ∈ Set.Ioo (2 : ℝ) 5` of `expBenchmarkFun`
with `deriv expBenchmarkFun r < 0`. -/
theorem existsUnique_expBenchmarkFun_root :
    ∃! r : ℝ, r ∈ Set.Ioo (2 : ℝ) 5 ∧ expBenchmarkFun r = 0 ∧ deriv expBenchmarkFun r < 0 := by
  have hexp2_lt : Real.exp 2 < 18 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos 1]
  have hexp5_gt : (90 : ℝ) < Real.exp 5 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
    have hval : (90 : ℝ) < ∑ i ∈ Finset.range 7, (5 : ℝ) ^ i / ↑(Nat.factorial i) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hf2 : 0 < expBenchmarkFun 2 := by
    rw [expBenchmarkFun_def, Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [sub_pos, lt_mul_inv_iff₀ hpos]
    linarith
  have hf5 : expBenchmarkFun 5 < 0 := by
    rw [expBenchmarkFun_def, Real.exp_neg]
    have hpos : 0 < Real.exp 5 := Real.exp_pos 5
    rw [sub_neg, mul_inv_lt_iff₀ hpos]
    linarith
  have hcont : ContinuousOn expBenchmarkFun (Set.Icc 2 5) :=
    contDiff_expBenchmarkFun.continuous.continuousOn
  obtain ⟨r, hr_icc, hr_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5) hcont ⟨hf5.le, hf2.le⟩
  have hr2 : r ≠ 2 := fun h ↦ by subst h; linarith
  have hr5 : r ≠ 5 := fun h ↦ by subst h; linarith
  have hr_ioo : r ∈ Set.Ioo (2 : ℝ) 5 :=
    ⟨lt_of_le_of_ne hr_icc.1 hr2.symm, lt_of_le_of_ne hr_icc.2 hr5⟩
  have hr_deriv : deriv expBenchmarkFun r < 0 :=
    deriv_expBenchmarkFun_neg_of_ge_two hr_icc.1
  have hanti : StrictAntiOn expBenchmarkFun (Set.Icc 2 5) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 2 5) hcont ?_
    intro x hx
    exact deriv_expBenchmarkFun_neg_of_ge_two (interior_subset hx).1
  refine ⟨r, ⟨hr_ioo, hr_eq, hr_deriv⟩, fun y ⟨hy_ioo, hy_eq, _⟩ ↦ ?_⟩
  exact hanti.injOn (Set.Ioo_subset_Icc_self hy_ioo) hr_icc (hy_eq.trans hr_eq.symm)

/-- Local order `1 + √3` convergence of `guardedIciOrbit` around the simple root `r ≥ 2` of
`expBenchmarkFun`. -/
theorem expBenchmarkFun_local_ici_convergence {r : ℝ} (hr : expBenchmarkFun r = 0)
    (hr_ge : 2 ≤ r) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃x₀ : ℝ⦄, x₀ ∈ ball r δ →
      Tendsto (guardedIciOrbit expBenchmarkFun (deriv expBenchmarkFun) x₀) atTop (𝓝 r) ∧
      (∃ η ∈ Set.Ico (0 : ℝ) 1, ∀ n,
        ‖guardedIciOrbit expBenchmarkFun (deriv expBenchmarkFun) x₀ n - r‖ ≤
          C ^ (-(1 : ℝ) / 3) * η ^ (twoStepOrder ^ n)) :=
  iciOrbit_local_convergence (contDiff_expBenchmarkFun.contDiffAt.of_le (by decide)) hr
    (deriv_expBenchmarkFun_neg_of_ge_two hr_ge).ne

/-! ### 5. Iteration Cost and Dyadic Error Comparison with Newton's Method (Section 5) -/

/-- Unit-constant dyadic error-exponent sequence `a_n` (representing error `2 ^ (-a_n)`) for
ICI starting from initial error `2 ^ (-k)` (`a_0 = k`) and one Newton step (`a_1 = 2 * k`). -/
def dyadicIciExponent (k : ℕ) : ℕ → ℕ
  | 0 => k
  | 1 => 2 * k
  | n + 2 => 2 * (dyadicIciExponent k (n + 1) + dyadicIciExponent k n)

/-- Initial term `dyadicIciExponent k 0 = k`. -/
@[simp] theorem dyadicIciExponent_zero (k : ℕ) : dyadicIciExponent k 0 = k := rfl

/-- First Newton-step term `dyadicIciExponent k 1 = 2 * k`. -/
@[simp] theorem dyadicIciExponent_one (k : ℕ) : dyadicIciExponent k 1 = 2 * k := rfl

/-- Two-step recurrence `dyadicIciExponent k (n + 2) = 2 * (a_{n+1} + a_n)`. -/
@[simp] theorem dyadicIciExponent_succ_succ (k n : ℕ) :
    dyadicIciExponent k (n + 2) = 2 * (dyadicIciExponent k (n + 1) + dyadicIciExponent k n) :=
  rfl

/-- Definitional specification of `dyadicIciExponent`. -/
theorem dyadicIciExponent_def (k : ℕ) :
    dyadicIciExponent k 0 = k ∧
    dyadicIciExponent k 1 = 2 * k ∧
    (∀ n, dyadicIciExponent k (n + 2) =
      2 * (dyadicIciExponent k (n + 1) + dyadicIciExponent k n)) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Unit-constant dyadic error-exponent sequence `b_n = k * 2 ^ n` (representing error
`2 ^ (-b_n)`) for Newton's method starting from initial error `2 ^ (-k)`. -/
def dyadicNewtonExponent (k n : ℕ) : ℕ :=
  k * 2 ^ n

/-- Definitional unfolding of `dyadicNewtonExponent`. -/
theorem dyadicNewtonExponent_def (k n : ℕ) :
    dyadicNewtonExponent k n = k * 2 ^ n :=
  rfl

/-- Exact dyadic error recurrence `(2 : ℝ) ^ (-a_{n+2}) = ((2 : ℝ) ^ (-a_n) *
(2 : ℝ) ^ (-a_{n+1})) ^ 2` for `dyadicIciExponent`. -/
theorem dyadicIciExponent_error_recurrence (k n : ℕ) :
    (2 : ℝ) ^ (-(dyadicIciExponent k (n + 2) : ℤ)) =
      ((2 : ℝ) ^ (-(dyadicIciExponent k n : ℤ)) *
        (2 : ℝ) ^ (-(dyadicIciExponent k (n + 1) : ℤ))) ^ 2 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h2, ← zpow_natCast, ← zpow_mul]
  congr 1
  simp only [dyadicIciExponent_succ_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
  ring

/-- Exact dyadic error recurrence `(2 : ℝ) ^ (-b_{n+1}) = ((2 : ℝ) ^ (-b_n)) ^ 2` for
`dyadicNewtonExponent`. -/
theorem dyadicNewtonExponent_error_recurrence (k n : ℕ) :
    (2 : ℝ) ^ (-(dyadicNewtonExponent k (n + 1) : ℤ)) =
      ((2 : ℝ) ^ (-(dyadicNewtonExponent k n : ℤ))) ^ 2 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  simp only [dyadicNewtonExponent_def, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- In the unit-constant model, ICI never achieves a smaller dyadic error exponent than Newton's
method at any step `n : ℕ`. -/
theorem dyadicNewtonExponent_le_dyadicIciExponent (k n : ℕ) :
    dyadicNewtonExponent k n ≤ dyadicIciExponent k n := by
  rw [dyadicNewtonExponent_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [dyadicIciExponent_one, mul_comm]
    · have ih0 : k * 2 ^ n ≤ dyadicIciExponent k n := ih n (by omega)
      have ih1 : k * 2 ^ (n + 1) ≤ dyadicIciExponent k (n + 1) := ih (n + 1) (by omega)
      have hpow : k * 2 ^ (n + 2) = 2 * (k * 2 ^ (n + 1)) := by
        rw [pow_succ]
        ring
      rw [dyadicIciExponent_succ_succ, hpow]
      omega

/-- For any positive initial exponent `k ≥ 1` and any step `n ≥ 3`, ICI strictly exceeds Newton's
method in dyadic error exponent (`dyadicNewtonExponent k n < dyadicIciExponent k n`). -/
theorem dyadicNewtonExponent_lt_dyadicIciExponent {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    dyadicNewtonExponent k n < dyadicIciExponent k n := by
  rw [dyadicNewtonExponent_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · omega
    · omega
    · omega
    · rcases n with _ | n
      · rw [Nat.zero_add, dyadicIciExponent_succ_succ, dyadicIciExponent_succ_succ,
          dyadicIciExponent_zero, dyadicIciExponent_one]
        have h8 : k * 2 ^ 3 = 8 * k := by ring
        omega
      · have ih1 := ih (n + 3) (by omega) (by omega)
        have hpow : k * 2 ^ (n + 1 + 3) = 2 * (k * 2 ^ (n + 3)) := by
          rw [Nat.add_assoc, pow_succ]
          ring
        have hpos : 0 < dyadicIciExponent k (n + 2) := by
          have h2 : 0 < k * 2 ^ (n + 2) := Nat.mul_pos hk (by positivity)
          have hle := dyadicNewtonExponent_le_dyadicIciExponent k (n + 2)
          rw [dyadicNewtonExponent_def] at hle
          omega
        rw [Nat.add_assoc, dyadicIciExponent_succ_succ, hpow]
        have hadd : n + 2 + 1 = n + 3 := rfl
        rw [hadd]
        omega

/-- Dyadic comparison for initial error `2⁻²` (`k = 2`): ICI exponents
`2, 4, 12, 32, 88` reach `88 > 52` at step `4`, beating Newton's `32 ≤ 52` at step `4` and
`64 > 52` at step `5` by one iteration. -/
theorem dyadic_comparison_init_quarter :
    dyadicIciExponent 2 0 = 2 ∧
    dyadicIciExponent 2 1 = 4 ∧
    dyadicIciExponent 2 2 = 12 ∧
    dyadicIciExponent 2 3 = 32 ∧
    dyadicIciExponent 2 4 = 88 ∧
    dyadicNewtonExponent 2 4 = 32 ∧
    dyadicNewtonExponent 2 5 = 64 ∧
    52 < dyadicIciExponent 2 4 ∧
    dyadicNewtonExponent 2 4 ≤ 52 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- Dyadic comparison for initial error `2⁻¹` (`k = 1`): ICI exponents
`1, 2, 6, 16, 44, 120` reach `120 > 52` at step `5`, beating Newton's `32 ≤ 52` at step `5` and
`64 > 52` at step `6`. -/
theorem dyadic_comparison_init_half :
    dyadicIciExponent 1 0 = 1 ∧
    dyadicIciExponent 1 1 = 2 ∧
    dyadicIciExponent 1 2 = 6 ∧
    dyadicIciExponent 1 3 = 16 ∧
    dyadicIciExponent 1 4 = 44 ∧
    dyadicIciExponent 1 5 = 120 ∧
    dyadicNewtonExponent 1 5 = 32 ∧
    dyadicNewtonExponent 1 6 = 64 ∧
    52 < dyadicIciExponent 1 5 ∧
    dyadicNewtonExponent 1 5 ≤ 52 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- Dyadic comparison for initial error `2⁻³` (`k = 3`): ICI exponents
`3, 6, 18, 48, 132` reach `132 > 52` at step `4`, beating Newton's `48 ≤ 52` at step `4` and
`96 > 52` at step `5`. -/
theorem dyadic_comparison_init_eighth :
    dyadicIciExponent 3 0 = 3 ∧
    dyadicIciExponent 3 1 = 6 ∧
    dyadicIciExponent 3 2 = 18 ∧
    dyadicIciExponent 3 3 = 48 ∧
    dyadicIciExponent 3 4 = 132 ∧
    dyadicNewtonExponent 3 4 = 48 ∧
    dyadicNewtonExponent 3 5 = 96 ∧
    52 < dyadicIciExponent 3 4 ∧
    dyadicNewtonExponent 3 4 ≤ 52 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Papers.arxiv_2007_06571
