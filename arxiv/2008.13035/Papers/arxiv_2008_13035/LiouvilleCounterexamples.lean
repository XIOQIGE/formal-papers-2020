/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuri Ashrafyan, Dominik L. Michels, "On Ambarzumyan-type Inverse Problems of Vibrating String
Equations", arXiv:2008.13035v1 (2020-08-29), https://arxiv.org/abs/2008.13035. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2008_13035.LiouvilleAppendix
public import Papers.arxiv_2008_13035.LiouvilleTransform
public import Papers.arxiv_2008_13035.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix: Counterexamples to Printed Boundary Formulas (`arXiv:2008.13035v1`)

Constructs explicit smooth counterexamples refuting the printed boundary-parameter transformation
formulas in the Appendix (lines 597 and 605) of *On Ambarzumyan-type Inverse Problems of Vibrating
String Equations* (`arXiv:2008.13035v1`):

1. **Constant density `p ≡ 1`** (`counterexample_appendix_bc_const`): at `(γ, δ) = (π/4, 0)`,
   the printed formula gives `cot α = 1/π`, forcing `λ₀(1, α, 0) > 0` while `π^2 μ₀(0, π/4, 0) < 0`.
2. **Nonconstant left boundary** (`counterexample_appendix_bc_left_nonconst`): at
   `p(x) = (1 + x)^(-4)` and `(γ, δ) = (π/2, 0)`, the printed formula yields `cot α = -1/(2π)` and
   `λ₀(p, α, 0) < π^2 = (π^2 / c^2) μ₀(q, π/2, 0)`.
3. **Nonconstant right boundary** (`counterexample_appendix_bc_right_nonconst`): at
   `p(x) = (2 - x)^(-4)` and `(γ, δ) = (π, π/2)`, the printed formula yields `cot β = 1/(2π)` and
   `λ₀(p, π, β) < π^2 = (π^2 / c^2) μ₀(q, π, π/2)`.

## Main declarations

* `Papers.arxiv_2008_13035.counterexample_appendix_bc_const`,
  `Papers.arxiv_2008_13035.counterexample_appendix_bc_left_nonconst`,
  `Papers.arxiv_2008_13035.counterexample_appendix_bc_right_nonconst`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Appendix, lines 594–611). See `README.md`
  (`## Formalization Notes`) for the derivation and comparison.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2008_13035

section Counterexamples

private lemma cos_div_sin_pi_div_two_sub_arctan_ce (t : ℝ) :
    Real.cos (Real.pi / 2 - Real.arctan t) / Real.sin (Real.pi / 2 - Real.arctan t) = t := by
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
    Real.tan_arctan]

private lemma exists_pos_lb_on_Icc {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    ∃ c_p > 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), c_p ≤ p t := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hp_cont
  exact ⟨p x₀, hp_pos x₀ hx₀, (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht ↦ hmin ht)⟩

private lemma weightedSLBoundarySol_const_zero_eq {b α x : ℝ} (hb : 0 ≤ b) (hx : x ∈ Icc 0 b) :
    ODE.weightedSLBoundarySol 1 0 0 α 0 b x = Real.sin α - x * Real.cos α := by
  have hw : IntegrableOn (1 : ℝ → ℝ) (Icc 0 b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  let y : ℝ → ℝ := fun t ↦ Real.sin α - t * Real.cos α
  let y' : ℝ → ℝ := fun _ ↦ -Real.cos α
  have hsol : ODE.IsWeightedSLSolOn 1 0 0 0 b y y' := by
    refine ⟨hb, hw, integrableOn_zero,
      continuousOn_const.sub (continuousOn_id.mul continuousOn_const),
      continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · dsimp only [y, y']
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    · dsimp only [y', Pi.zero_apply]
      simp only [zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
  exact (ODE.eqOn_of_isWeightedSLSolOn
    (ODE.isWeightedSLSolOn_weightedSLBoundarySol hb hw integrableOn_zero 0 α)
    hsol (left_mem_Icc.mpr hb)
    (by simp [y, ODE.weightedSLBoundarySol_initial])
    (by simp [y', ODE.weightedSLBoundarySolDeriv_initial])).1 hx

private lemma arctan_one_div_pi_bounds {k : ℝ} (hk : 1 ≤ k) :
    0 < Real.arctan (1 / (k * Real.pi)) ∧ Real.arctan (1 / (k * Real.pi)) < Real.pi / 4 :=
  ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_one ▸ Real.arctan_lt_arctan_iff.mpr
    ((div_lt_one (by positivity)).mpr (by nlinarith [Real.two_le_pi]))⟩

/-- Explicit counterexample to the printed left boundary formula at constant density `p ≡ 1`
and `(γ, δ) = (π / 4, 0)`: the printed formula yields `cot α = 1 / π` (`α ∈ (π / 4, π / 2)`),
giving `0 < stringEigenvalue 1 α 0 0` whereas `π ^ 2 * slEigenvalue 0 (π / 4) 0 0 < 0`. -/
theorem counterexample_appendix_bc_const :
    let γ : ℝ := Real.pi / 4
    let δ : ℝ := 0
    let α : ℝ := Real.pi / 2 - Real.arctan ((1 / Real.pi) * (Real.cos γ / Real.sin γ))
    α ∈ Ioo (Real.pi / 4) (Real.pi / 2) ∧ Real.cos α / Real.sin α = 1 / Real.pi ∧
      0 < stringEigenvalue 1 α δ 0 ∧ Real.pi ^ 2 * slEigenvalue 0 γ δ 0 < 0 := by
  intro γ δ α
  have hcot1 : Real.cos γ / Real.sin γ = 1 := by
    simp only [γ, Real.cos_pi_div_four, Real.sin_pi_div_four]; exact div_self (by positivity)
  have hα_def : α = Real.pi / 2 - Real.arctan (1 / Real.pi) := by
    dsimp only [α]; rw [hcot1, mul_one]
  obtain ⟨hat1, hat2⟩ := arctan_one_div_pi_bounds (k := 1) le_rfl
  rw [one_mul] at hat1 hat2
  have hα_mem : α ∈ Ioo (Real.pi / 4) (Real.pi / 2) := by
    rw [hα_def]; exact ⟨by linarith, by linarith⟩
  have hcot_α : Real.cos α / Real.sin α = 1 / Real.pi := by
    rw [hα_def, cos_div_sin_pi_div_two_sub_arctan_ce]
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos, hα_mem.1]) (by linarith [Real.pi_pos, hα_mem.2])
  have h1pi : (0 : ℝ) < 1 / Real.pi ∧ 1 / Real.pi < 1 :=
    ⟨by positivity, (div_lt_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])⟩
  have hcos_α_eq : Real.cos α = (1 / Real.pi) * Real.sin α := (div_eq_iff hsin_α.ne').mp hcot_α
  have hcos_α_pos : 0 < Real.cos α := by rw [hcos_α_eq]; exact mul_pos h1pi.1 hsin_α
  have hcos_lt : Real.cos α < Real.sin α := by nlinarith [h1pi.2, hsin_α]
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hlb1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hlt_str : 0 < stringEigenvalue 1 α δ 0 := by
    rw [stringEigenvalue_def]
    refine (ODE.weightedSLPruferPhase_terminal_lt_iff_lt_slSeparatedEigenvalue zero_lt_one hw1
      integrableOn_zero zero_lt_one hlb1 ⟨by linarith [Real.pi_pos, hα_mem.1],
        by linarith [Real.pi_pos, hα_mem.2]⟩ ⟨le_rfl, Real.pi_pos⟩ (n := 0)).mp ?_
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]; by_contra! hle
    obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Icc zero_le_one
      (ODE.continuousOn_weightedSLPruferPhase (q := 0) zero_le_one hw1 integrableOn_zero 0
        (Real.pi - α))
      ⟨by rw [ODE.weightedSLPruferPhase_initial]; linarith [hα_mem.1, Real.pi_pos], hle⟩
    have hsol_x := ODE.weightedSLBoundarySol_eq_mul_sin (q := 0) zero_le_one hw1
      integrableOn_zero hx (lam := 0) (γ := α)
    rw [weightedSLBoundarySol_const_zero_eq zero_le_one hx, hx_eq, Real.sin_pi, mul_zero] at hsol_x
    linarith [mul_le_of_le_one_left hcos_α_pos.le hx.2]
  have hlt_sl : slEigenvalue 0 γ δ 0 < 0 := by
    have hwpi : IntegrableOn (1 : ℝ → ℝ) (Icc 0 Real.pi) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    rw [slEigenvalue_def]
    refine (ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt Real.pi_pos hwpi
      integrableOn_zero zero_lt_one (Eventually.of_forall fun _ ↦ le_rfl)
      ⟨by dsimp only [γ]; positivity, by dsimp only [γ]; linarith [Real.pi_pos]⟩
      ⟨le_rfl, Real.pi_pos⟩ (n := 0)).mp ?_
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
    have h1_mem : (1 : ℝ) ∈ Icc 0 Real.pi := ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
    have hsol1 := ODE.weightedSLBoundarySol_eq_mul_sin (q := 0) Real.pi_pos.le hwpi
      integrableOn_zero h1_mem (lam := 0) (γ := γ)
    rw [weightedSLBoundarySol_const_zero_eq Real.pi_pos.le h1_mem,
      show Real.sin γ - 1 * Real.cos γ = 0 by
        simp only [γ, one_mul, Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self]] at hsol1
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
      ((mul_eq_zero.mp hsol1.symm).resolve_left (ODE.weightedSLPruferAmp_ne_zero _ _ _ _ _ _ _))
    have hθ1_pos := ODE.weightedSLPruferPhase_pos_of_mem_Ioc hwpi integrableOn_zero
      (lam := 0) (θ₀ := Real.pi - γ) (by dsimp only [γ]; linarith [Real.pi_pos])
      ⟨zero_lt_one, by linarith [Real.two_le_pi]⟩
    have hk_pos : (0 : ℤ) < k :=
      Int.cast_pos.mp (pos_of_mul_pos_left (hk.symm ▸ hθ1_pos) Real.pi_pos.le)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hk_pos
    exact (by nlinarith [Real.pi_pos] : Real.pi ≤ (k : ℝ) * Real.pi).trans_lt
      (ODE.weightedSLPruferPhase_gt_of_eq_int_mul_pi hwpi integrableOn_zero
        h1_mem hk.symm ⟨by linarith [Real.two_le_pi], le_rfl⟩)
  exact ⟨hα_mem, hcot_α, hlt_str, mul_neg_of_pos_of_neg (pow_pos Real.pi_pos 2) hlt_sl⟩

private lemma zpow_neg_four_liouville_props {a b : ℝ} (hb2 : b ^ 2 = 1)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a + b * x) :
    let p : ℝ → ℝ := fun x ↦ (a + b * x) ^ (-4 : ℤ)
    ContDiffOn ℝ 2 p (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 < p x) ∧
      (∀ x ∈ Icc 0 1, HasDerivAt p (-4 * b * (a + b * x) ^ (-5 : ℤ)) x) ∧
      liouvilleNormConst p = 1 / (a * (a + b)) ∧
      liouvilleTransformedPot p =ᵐ[volume.restrict (Icc 0 Real.pi)] 0 := by
  intro p
  have hp_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p x := fun x hx ↦ zpow_pos (hpos x hx) (-4)
  have hp_cont : ContDiffOn ℝ 2 p (Icc 0 1) := by
    rw [show p = fun x ↦ ((a + b * x) ^ 4)⁻¹ from funext fun x ↦ by simp [p, zpow_neg]]
    exact ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).pow 4).inv
      fun x hx ↦ pow_ne_zero 4 (hpos x hx).ne'
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun t ↦ a + b * t) b x := fun x ↦
    ((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)).congr_deriv (by ring)
  have hp_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt p (-4 * b * (a + b * x) ^ (-5 : ℤ)) x :=
    fun x hx ↦ by
      have hd := (hasDerivAt_zpow (-4) (a + b * x) (Or.inl (hpos x hx).ne')).comp x (hd_lin x)
      simpa only [Function.comp_def] using hd.congr_deriv (by
        simp only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat]
        ring)
  have hc : liouvilleNormConst p = 1 / (a * (a + b)) := by
    rw [liouvilleNormConst_def]
    let F : ℝ → ℝ := fun t ↦ -b * (a + b * t)⁻¹
    have hcongr : ∫ t in (0 : ℝ)..1, Real.sqrt (p t) = ∫ t in (0 : ℝ)..1, ((a + b * t) ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have heq : (a + b * t) ^ (-4 : ℤ) = (((a + b * t) ^ 2)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, zpow_neg]; norm_num
        dsimp only [p]; rw [heq, Real.sqrt_sq (by positivity)]
    have hderivF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (((a + b * t) ^ 2)⁻¹) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      refine (((hd_lin t).inv (hpos t ht).ne').const_mul (-b)).congr_deriv ?_
      rw [show -b * (-b / (a + b * t) ^ 2) = b ^ 2 / (a + b * t) ^ 2 by ring, hb2, one_div]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF
      ((((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2).inv₀
        fun t ht ↦ pow_ne_zero 2 (hpos t ht).ne').intervalIntegrable_of_Icc zero_le_one)]
    have ha0 : a ≠ 0 := by simpa using (hpos 0 (left_mem_Icc.mpr zero_le_one)).ne'
    have hab1 : a + b ≠ 0 := by simpa using (hpos 1 (right_mem_Icc.mpr zero_le_one)).ne'
    dsimp only [F]; field_simp [ha0, hab1]; ring_nf; rw [hb2]; ring
  have hq : liouvilleTransformedPot p =ᵐ[volume.restrict (Icc 0 Real.pi)] 0 := by
    have hs := uniqueDiffOn_Icc zero_lt_one
    have hp' : EqOn (derivWithin p (Icc 0 1)) (fun x ↦ -4 * b * (a + b * x) ^ (-5 : ℤ))
        (Icc 0 1) := fun x hx ↦ (hp_deriv x hx).hasDerivWithinAt.derivWithin (hs x hx)
    have hp'' : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (derivWithin p (Icc 0 1)) (Icc 0 1) x = 20 * b ^ 2 * (a + b * x) ^ (-6 : ℤ) :=
      fun x hx ↦ by
        rw [derivWithin_congr hp' (hp' hx)]
        have hd' : HasDerivAt (fun t ↦ -4 * b * (a + b * t) ^ (-5 : ℤ))
            (20 * b ^ 2 * (a + b * x) ^ (-6 : ℤ)) x := by
          refine (((hasDerivAt_zpow (-5) (a + b * x) (Or.inl (hpos x hx).ne')).comp x
            (hd_lin x)).const_mul (-4 * b)).congr_deriv ?_
          simp only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat]; ring
        exact hd'.hasDerivWithinAt.derivWithin (hs x hx)
    filter_upwards [liouvilleTransformedPot_ae_eq_closed hp_cont hp_pos,
      ae_restrict_mem measurableSet_Icc] with ξ hξ hξ_mem
    have hx := mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos hξ_mem
    have hu : a + b * liouvilleCoordInv p ξ ≠ 0 := (hpos _ hx).ne'
    rw [hξ, liouvilleTransformedPotClosed_def, hp' hx, hp'' _ hx]
    dsimp only [p]; generalize a + b * liouvilleCoordInv p ξ = u at hu ⊢
    simp only [Pi.zero_apply, zpow_neg]; field_simp [hu]; ring
  exact ⟨hp_cont, hp_pos, hp_deriv, hc, hq⟩

private lemma slEigenvalue_zero_quarter_of_sol {γ δ : ℝ} {y y' : ℝ → ℝ}
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hdy : ∀ t, HasDerivAt y (y' t) t) (hdy' : ∀ t, HasDerivAt y' (-(1 / 4) * y t) t)
    (hbc : ODE.HasSeparatedBC y y' 0 Real.pi γ δ)
    (hne : ∃ x ∈ Icc 0 Real.pi, y x ≠ 0) (hpos : ∀ x ∈ Ioo 0 Real.pi, 0 < y x) :
    slEigenvalue 0 γ δ 0 = 1 / 4 := by
  have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hdy t).continuousAt
  have hy'_c : Continuous y' := continuous_iff_continuousAt.mpr fun t ↦ (hdy' t).continuousAt
  have hsol : ODE.IsWeightedSLSolOn 1 0 (1 / 4 : ℝ) 0 Real.pi y y' := by
    rw [ODE.isWeightedSLSolOn_one_iff]
    refine ⟨Real.pi_pos.le, integrableOn_zero, hy_c.continuousOn, hy'_c.continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdy s)
        hy'_c.continuousOn.intervalIntegrable]; ring
    · have hcongr : ∫ s in (0 : ℝ)..t, ((0 : ℝ → ℝ) s - (1 / 4 : ℝ)) * y s =
          ∫ s in (0 : ℝ)..t, (-(1 / 4 : ℝ) * y s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [Pi.zero_apply, zero_sub]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdy' s)
        (continuous_const.mul hy_c).continuousOn.intervalIntegrable]
      ring
  have hemp : {x ∈ Ioo 0 Real.pi | y x = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hx, h0⟩ ↦ (hpos x hx).ne' h0
  exact slEigenvalue_def .. ▸ ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard Real.pi_pos
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) integrableOn_zero zero_lt_one
    (Eventually.of_forall fun _ ↦ le_rfl) hγ hδ).mpr
    ⟨y, y', hsol, hbc, hne, by rw [hemp, Set.ncard_empty]⟩).symm

private lemma slEigenvalue_zero_half_pi_zero : slEigenvalue 0 (Real.pi / 2) 0 0 = 1 / 4 :=
  slEigenvalue_zero_quarter_of_sol (y := fun ξ ↦ Real.cos (ξ / 2))
    (y' := fun ξ ↦ -(1 / 2) * Real.sin (ξ / 2))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨le_rfl, Real.pi_pos⟩
    (fun t ↦ by
      refine ((Real.hasDerivAt_cos (t / 2)).comp t
        ((hasDerivAt_id' t).div_const 2)).congr_deriv ?_
      ring)
    (fun t ↦ by
      refine (((Real.hasDerivAt_sin (t / 2)).comp t
        ((hasDerivAt_id' t).div_const 2)).const_mul (-(1 / 2))).congr_deriv ?_
      ring)
    ⟨by simp, by simp⟩ ⟨0, left_mem_Icc.mpr Real.pi_pos.le, by simp⟩
    fun x hx ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩

private lemma slEigenvalue_zero_pi_half_pi : slEigenvalue 0 Real.pi (Real.pi / 2) 0 = 1 / 4 :=
  slEigenvalue_zero_quarter_of_sol (y := fun ξ ↦ Real.sin (ξ / 2))
    (y' := fun ξ ↦ (1 / 2) * Real.cos (ξ / 2))
    ⟨Real.pi_pos, le_rfl⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (fun t ↦ by
      refine ((Real.hasDerivAt_sin (t / 2)).comp t
        ((hasDerivAt_id' t).div_const 2)).congr_deriv ?_
      ring)
    (fun t ↦ by
      refine (((Real.hasDerivAt_cos (t / 2)).comp t
        ((hasDerivAt_id' t).div_const 2)).const_mul (1 / 2)).congr_deriv ?_
      ring)
    ⟨by simp, by simp⟩ ⟨Real.pi, right_mem_Icc.mpr Real.pi_pos.le, by simp⟩
    fun x hx ↦ Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])

/-- Explicit counterexample to the printed left boundary formula for nonconstant density
`p(x) = (1 + x) ^ (-4 : ℤ)` and `(γ, δ) = (π / 2, 0)`: the printed formula yields
`cot α = -1 / (2 * π)` (`α ∈ (π / 2, 3 * π / 4)`), giving
`stringEigenvalue p α 0 0 < π ^ 2 = (π ^ 2 / c ^ 2) * slEigenvalue q (π / 2) 0 0`. -/
theorem counterexample_appendix_bc_left_nonconst :
    let p : ℝ → ℝ := fun x ↦ (1 + x) ^ (-4 : ℤ)
    let c : ℝ := liouvilleNormConst p
    let γ : ℝ := Real.pi / 2
    let δ : ℝ := 0
    let α : ℝ := Real.pi / 2 - Real.arctan
      ((c / Real.pi) * ((Real.cos γ / Real.sin γ) / Real.sqrt (p 0) +
        deriv p 0 / (4 * p 0 ^ ((3 : ℝ) / 2))))
    α ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4) ∧
      Real.cos α / Real.sin α = -(1 / (2 * Real.pi)) ∧
      (Real.pi ^ 2 / c ^ 2) * slEigenvalue (liouvilleTransformedPot p) γ δ 0 = Real.pi ^ 2 ∧
      stringEigenvalue p α δ 0 < Real.pi ^ 2 := by
  intro p c γ δ α
  have hp_eq : p = fun x ↦ (1 + 1 * x) ^ (-4 : ℤ) := funext fun x ↦ by simp [p]
  obtain ⟨hp_cont, hp_pos, hp_deriv, hc_eq, hq_ae⟩ :=
    zpow_neg_four_liouville_props (a := 1) (b := 1) (by norm_num) fun x hx ↦ by linarith [hx.1]
  rw [← hp_eq] at hp_cont hp_pos hp_deriv hc_eq hq_ae
  have hc : c = 1 / 2 := by dsimp only [c]; rw [hc_eq]; norm_num
  have hp0 : p 0 = 1 := by simp [p]
  have hd0 : deriv p 0 = -4 := by
    have h := (hp_deriv 0 (left_mem_Icc.mpr zero_le_one)).deriv; simpa [hp_eq] using h
  have hα_def : α = Real.pi / 2 - Real.arctan (-(1 / (2 * Real.pi))) := by
    dsimp only [α]; rw [hc, hp0, hd0, show Real.cos γ = 0 by simp [γ]]; norm_num; ring
  have hα_mem : α ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
    obtain ⟨h1, h2⟩ := arctan_one_div_pi_bounds (k := 2) (by norm_num)
    rw [hα_def, Real.arctan_neg]; exact ⟨by linarith, by linarith⟩
  have hcot_α : Real.cos α / Real.sin α = -(1 / (2 * Real.pi)) := by
    rw [hα_def, cos_div_sin_pi_div_two_sub_arctan_ce]
  have hsl : (Real.pi ^ 2 / c ^ 2) * slEigenvalue (liouvilleTransformedPot p) γ δ 0 =
      Real.pi ^ 2 := by
    rw [slEigenvalue_def, ODE.slSeparatedEigenvalue_congr_ae EventuallyEq.rfl hq_ae,
      ← slEigenvalue_def, slEigenvalue_zero_half_pi_zero, hc]; ring
  have htrue : stringEigenvalue p (3 * Real.pi / 4) δ 0 = Real.pi ^ 2 := by
    have hdw0 : derivWithin p (Icc 0 1) 0 = -4 := by
      rw [(hp_deriv 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]; norm_num
    have hAG : liouvilleAlphaOfGamma c (p 0) (derivWithin p (Icc 0 1) 0) γ = 3 * Real.pi / 4 := by
      rw [liouvilleAlphaOfGamma_def,
        ite_eq_right_iff.mpr fun hm ↦ by dsimp only [γ] at hm; linarith [Real.pi_pos],
        hc, hp0, hdw0, show Real.cos γ = 0 by simp [γ]]; norm_num; ring
    have hspec := stringEigenvalue_of_gamma_delta_eq_pi_sq_div_c_sq_mul_slEigenvalue
      0 hp_cont hp_pos (γ := γ) (δ := δ)
      ⟨by dsimp only [γ]; positivity, by dsimp only [γ]; linarith [Real.pi_pos]⟩
      ⟨le_rfl, Real.pi_pos⟩
    simpa [c, δ, hAG, hsl] using hspec
  have hp_int : IntegrableOn p (Icc 0 1) := hp_cont.continuousOn.integrableOn_Icc
  obtain ⟨c_p, hc_p, hp_lb⟩ := exists_pos_lb_on_Icc hp_cont.continuousOn hp_pos
  have hθ_true : ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2)
      (Real.pi - 3 * Real.pi / 4) 0 1 1 = Real.pi := by
    rw [← htrue, stringEigenvalue_def]
    simpa using ODE.weightedSLPruferPhase_slSeparatedEigenvalue_terminal (q := 0) zero_lt_one
      hp_int integrableOn_zero hc_p hp_lb (γ := 3 * Real.pi / 4) (δ := 0)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨le_rfl, Real.pi_pos⟩ (n := 0)
  have hθ_le : Real.pi ≤ ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2) (Real.pi - α) 0 1 1 :=
    hθ_true.symm.trans_le <| ODE.weightedSLPruferPhase_le_weightedSLPruferPhase (q₁ := 0) (q₂ := 0)
      (lam₁ := Real.pi ^ 2) (lam₂ := Real.pi ^ 2) (θ₀₁ := Real.pi - 3 * Real.pi / 4)
      (θ₀₂ := Real.pi - α) hp_int integrableOn_zero hp_int integrableOn_zero
      (by linarith [hα_mem.2]) (Eventually.of_forall fun _ ↦ le_rfl) (right_mem_Icc.mpr zero_le_one)
  have hθ_ne : ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2) (Real.pi - α) 0 1 1 ≠ Real.pi := by
    intro hθ_eq
    have hw : ∀ θ₀, ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2) (Real.pi - θ₀) 0 1 1 =
        Real.pi → ODE.weightedSLBoundarySol p 0 (Real.pi ^ 2) θ₀ 0 1 1 = 0 := fun θ₀ h ↦ by
      rw [ODE.weightedSLBoundarySol_eq_mul_sin (q := 0) zero_le_one hp_int integrableOn_zero
        (right_mem_Icc.mpr zero_le_one), h, Real.sin_pi, mul_zero]
    have hgl := ODE.green_lagrange_wronskian_weighted
      (ODE.isWeightedSLSolOn_weightedSLBoundarySol (q := 0) zero_le_one hp_int
        integrableOn_zero (Real.pi ^ 2) (3 * Real.pi / 4))
      (ODE.isWeightedSLSolOn_weightedSLBoundarySol (q := 0) zero_le_one hp_int
        integrableOn_zero (Real.pi ^ 2) α)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [sub_self, zero_mul, intervalIntegral.integral_zero, hw _ hθ_true, hw _ hθ_eq,
      ODE.weightedSLBoundarySol_initial, ODE.weightedSLBoundarySolDeriv_initial] at hgl
    have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith [hα_mem.2] : α - 3 * Real.pi / 4 < 0)
      (by linarith [hα_mem.1, Real.pi_pos] : -Real.pi < α - 3 * Real.pi / 4)
    rw [Real.sin_sub] at hsin_neg; linarith
  have hlt_str : stringEigenvalue p α δ 0 < Real.pi ^ 2 := by
    rw [stringEigenvalue_def]
    refine (ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt (q := 0) zero_lt_one
      hp_int integrableOn_zero hc_p hp_lb ⟨by linarith [Real.pi_pos, hα_mem.1],
        by linarith [Real.pi_pos, hα_mem.2]⟩ ⟨le_rfl, Real.pi_pos⟩ (n := 0)).mp ?_
    simpa [δ] using lt_of_le_of_ne hθ_le hθ_ne.symm
  exact ⟨hα_mem, hcot_α, hsl, hlt_str⟩

/-- Explicit counterexample to the printed right boundary formula for nonconstant density
`p(x) = (2 - x) ^ (-4 : ℤ)` and `(γ, δ) = (π, π / 2)`: the printed formula yields
`cot β = 1 / (2 * π)` (`β ∈ (π / 4, π / 2)`), giving
`stringEigenvalue p π β 0 < π ^ 2 = (π ^ 2 / c ^ 2) * slEigenvalue q π (π / 2) 0`. -/
theorem counterexample_appendix_bc_right_nonconst :
    let p : ℝ → ℝ := fun x ↦ (2 - x) ^ (-4 : ℤ)
    let c : ℝ := liouvilleNormConst p
    let γ : ℝ := Real.pi
    let δ : ℝ := Real.pi / 2
    let β : ℝ := Real.pi / 2 - Real.arctan
      ((c / Real.pi) * ((Real.cos δ / Real.sin δ) / Real.sqrt (p 1) +
        deriv p 1 / (4 * p 1 ^ ((3 : ℝ) / 2))))
    β ∈ Ioo (Real.pi / 4) (Real.pi / 2) ∧
      Real.cos β / Real.sin β = 1 / (2 * Real.pi) ∧
      (Real.pi ^ 2 / c ^ 2) * slEigenvalue (liouvilleTransformedPot p) γ δ 0 = Real.pi ^ 2 ∧
      stringEigenvalue p γ β 0 < Real.pi ^ 2 := by
  intro p c γ δ β
  have hp_eq : p = fun x ↦ (2 + (-1) * x) ^ (-4 : ℤ) := funext fun x ↦ by simp [p, sub_eq_add_neg]
  obtain ⟨hp_cont, hp_pos, hp_deriv, hc_eq, hq_ae⟩ :=
    zpow_neg_four_liouville_props (a := 2) (b := -1) (by norm_num) fun x hx ↦ by linarith [hx.2]
  rw [← hp_eq] at hp_cont hp_pos hp_deriv hc_eq hq_ae
  have hc : c = 1 / 2 := by dsimp only [c]; rw [hc_eq]; norm_num
  have hp1 : p 1 = 1 := by dsimp only [p]; norm_num
  have hd1 : deriv p 1 = 4 := by rw [(hp_deriv 1 (right_mem_Icc.mpr zero_le_one)).deriv]; norm_num
  have hβ_def : β = Real.pi / 2 - Real.arctan (1 / (2 * Real.pi)) := by
    dsimp only [β]; rw [hc, hp1, hd1, show Real.cos δ = 0 by simp [δ]]; norm_num; ring
  have hβ_mem : β ∈ Ioo (Real.pi / 4) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := arctan_one_div_pi_bounds (k := 2) (by norm_num)
    rw [hβ_def]; exact ⟨by linarith, by linarith⟩
  have hcot_β : Real.cos β / Real.sin β = 1 / (2 * Real.pi) := by
    rw [hβ_def, cos_div_sin_pi_div_two_sub_arctan_ce]
  have hsl : (Real.pi ^ 2 / c ^ 2) * slEigenvalue (liouvilleTransformedPot p) γ δ 0 =
      Real.pi ^ 2 := by
    rw [slEigenvalue_def, ODE.slSeparatedEigenvalue_congr_ae EventuallyEq.rfl hq_ae,
      ← slEigenvalue_def, slEigenvalue_zero_pi_half_pi, hc]; ring
  have htrue : stringEigenvalue p γ (Real.pi / 4) 0 = Real.pi ^ 2 := by
    have hdw1 : derivWithin p (Icc 0 1) 1 = 4 := by
      rw [(hp_deriv 1 (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))]; norm_num
    have hBD : liouvilleBetaOfDelta c (p 1) (derivWithin p (Icc 0 1) 1) δ = Real.pi / 4 := by
      rw [liouvilleBetaOfDelta_def,
        ite_eq_right_iff.mpr fun hm ↦ by dsimp only [δ] at hm; linarith [Real.pi_pos],
        hc, hp1, hdw1, show Real.cos δ = 0 by simp [δ]]; norm_num; ring
    simpa [c, γ, hBD, hsl] using stringEigenvalue_of_gamma_delta_eq_pi_sq_div_c_sq_mul_slEigenvalue
      0 hp_cont hp_pos (γ := γ) (δ := δ) ⟨Real.pi_pos, le_rfl⟩
      ⟨by dsimp only [δ]; positivity, by dsimp only [δ]; linarith [Real.pi_pos]⟩
  have hp_int : IntegrableOn p (Icc 0 1) := hp_cont.continuousOn.integrableOn_Icc
  obtain ⟨c_p, hc_p, hp_lb⟩ := exists_pos_lb_on_Icc hp_cont.continuousOn hp_pos
  have hθ_true : ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2) (Real.pi - γ) 0 1 1 =
      3 * Real.pi / 4 := by
    rw [← htrue, stringEigenvalue_def, ODE.weightedSLPruferPhase_slSeparatedEigenvalue_terminal
      (q := 0) zero_lt_one hp_int integrableOn_zero hc_p hp_lb (γ := γ) (δ := Real.pi / 4)
      ⟨Real.pi_pos, le_rfl⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (n := 0)]; ring
  have hlt_str : stringEigenvalue p γ β 0 < Real.pi ^ 2 := by
    rw [stringEigenvalue_def]
    refine (ODE.lt_weightedSLPruferPhase_terminal_iff_slSeparatedEigenvalue_lt zero_lt_one hp_int
      integrableOn_zero hc_p hp_lb ⟨Real.pi_pos, le_rfl⟩
      ⟨by linarith [Real.pi_pos, hβ_mem.1], by linarith [Real.pi_pos, hβ_mem.2]⟩ (n := 0)).mp ?_
    simp only [Nat.cast_zero, zero_mul, zero_add]
    change Real.pi - β < ODE.weightedSLPruferPhase p 0 (Real.pi ^ 2) (Real.pi - γ) 0 1 1
    rw [hθ_true]; linarith [hβ_mem.1]
  exact ⟨hβ_mem, hcot_β, hsl, hlt_str⟩

end Counterexamples

end Papers.arxiv_2008_13035
