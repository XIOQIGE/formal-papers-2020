module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Crespo, Salomón Rebollo-perdomo,
   Jorge L. Zapata, "Addition theorems for Ck real functions and applications in ordinary
   differential equations", arXiv:2012.04168, https://arxiv.org/abs/2012.04168. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2012_04168.AdditionDomain
import PaperLib.Analysis.Calculus.TaylorJet.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Double-Angle Formula Functional Equation and Taylor Expansion

This module formalizes the functional equation (`doubleAngleFunctionalEq_near` and
`doubleAngleFunctionalEq_of_isDoubleAngleFormulaOn`) satisfied by a local double-angle formula `R`
of a solution `x(t)` to an autonomous scalar ordinary differential equation `x'(t) = f(x(t))` with
`x(0) = x₀` and `f(x₀) ≠ 0`, together with the Taylor polynomial truncation procedure
(`doubleAngle_taylorPoly_coeff_eq_zero`) and the explicit formulas for the derivatives
`R^{(m)}(x₀)` from order `0` (`doubleAngle_iteratedDeriv_zero`) up to order `10`
(`doubleAngle_iteratedDeriv_ten`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_04168

open Filter Topology
open PaperLib (TruncatedPolynomial)

/-! ### Functional Equation for the Double-Angle Formula -/

/-- If `x` solves `x'(t) = f(x(t))` near `t = 0` with `x(0) = x₀` and `f(x₀) ≠ 0`, and `R` is a
`C¹` double-angle formula satisfying `x(2 * t) = R(x(t))` near `0`, then `R(x₀) = x₀` and
`2 * f(R(y)) = deriv R y * f(y)` for all `y` in a neighborhood of `x₀`. -/
theorem doubleAngleFunctionalEq_near {x R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hx₀ : x 0 = x₀)
    (hx_ode : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt x (f (x t)) t)
    (hx_double : ∀ᶠ t in nhds (0 : ℝ), x (2 * t) = R (x t))
    (hR : ContDiffAt ℝ 1 R x₀) (hf : ContinuousAt f x₀) :
    R x₀ = x₀ ∧ ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y := by
  have hR₀ : R x₀ = x₀ := by
    have h0 := hx_double.self_of_nhds
    simp only [mul_zero, hx₀] at h0
    exact h0.symm
  have hx_deriv0 : HasDerivAt x (f x₀) 0 := by
    simpa only [hx₀] using hx_ode.self_of_nhds
  have hx_cont0 : ContinuousAt x 0 := hx_deriv0.continuousAt
  have hf_at0 : ContinuousAt f (x 0) := by rwa [hx₀]
  have hfx_cont : ContinuousAt (fun t ↦ f (x t)) 0 := hf_at0.comp hx_cont0
  have hx_strict : HasStrictDerivAt x (f x₀) 0 := by
    simpa only [hx₀] using hasStrictDerivAt_of_hasDerivAt_of_continuousAt hx_ode hfx_cont
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.equivOfInverse
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f x₀))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f x₀)⁻¹)
      (fun a ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          smul_eq_mul, mul_assoc, mul_inv_cancel₀ hf₀, mul_one])
      (fun a ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          smul_eq_mul, mul_assoc, inv_mul_cancel₀ hf₀, mul_one])
  have hx_strict_fderiv : HasStrictFDerivAt x (e : ℝ →L[ℝ] ℝ) 0 := by
    convert hx_strict.hasStrictFDerivAt using 1
    refine ContinuousLinearMap.ext fun a ↦ ?_
    simp [e]
  have hmap : Filter.map x (nhds 0) = nhds x₀ := by
    simpa only [hx₀] using hx_strict_fderiv.map_nhds_eq_of_equiv
  have hR_diff_near : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ R y := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := (hR.contDiffOn (m := 1) le_rfl) (by simp)
    obtain ⟨V, hV_sub, hV_open, hx₀_V⟩ := mem_nhds_iff.mp hU_nhds
    filter_upwards [hV_open.mem_nhds hx₀_V] with y hy
    exact ((hU_cd.mono hV_sub).differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hy)
  have hxt_tend : Filter.Tendsto x (nhds 0) (nhds x₀) := by
    simpa only [hx₀] using hx_cont0.tendsto
  have hR_diff_xt : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ R (x t) :=
    hxt_tend.eventually hR_diff_near
  have hx_ode_2t : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt x (f (x (2 * t))) (2 * t) := by
    have hcont2 : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ 2 * t) (nhds 0) (nhds 0) := by
      simpa only [mul_zero] using hcont2.tendsto 0
    exact ht0.eventually hx_ode
  have h_ev_t : ∀ᶠ t in nhds (0 : ℝ), 2 * f (R (x t)) = deriv R (x t) * f (x t) := by
    filter_upwards [hx_ode, hx_ode_2t, hx_double, eventually_eventually_nhds.mpr hx_double,
      hR_diff_xt] with t ht ht2 hdbl hdbl_nhds hRt
    have h_lhs : HasDerivAt (fun s ↦ x (2 * s)) (f (x (2 * t)) * 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
        (hasDerivAt_id t).const_mul 2
      have hcomp : HasDerivAt (x ∘ fun s : ℝ ↦ 2 * s) (f (x (2 * t)) * (2 * 1)) t :=
        ht2.comp t hlin
      simpa only [Function.comp_def, mul_one] using hcomp
    have h_rhs : HasDerivAt (fun s ↦ R (x s)) (deriv R (x t) * f (x t)) t :=
      hRt.hasDerivAt.comp t ht
    have h_lhs' : HasDerivAt (fun s ↦ R (x s)) (f (x (2 * t)) * 2) t :=
      h_lhs.congr_of_eventuallyEq (hdbl_nhds.mono fun s hs ↦ hs.symm)
    have h_eq_deriv := h_lhs'.unique h_rhs
    rw [hdbl] at h_eq_deriv
    linarith
  refine ⟨hR₀, ?_⟩
  rw [← hmap, Filter.eventually_map]
  exact h_ev_t

/-- If `x` solves `x'(t) = f(x(t))` on an open set `I` containing `0` with `x(0) = x₀` and
`f(x₀) ≠ 0`, and `R` is a `C¹` double-angle formula for `x` on `I` with open domain `U`, then
`R(x₀) = x₀` and `2 * f(R(y)) = deriv R y * f(y)` for all `y` in a neighborhood of `x₀`. -/
theorem doubleAngleFunctionalEq_of_isDoubleAngleFormulaOn
    {x R f : ℝ → ℝ} {I U : Set ℝ} {x₀ : ℝ}
    (h_double : IsDoubleAngleFormulaOn x I U R)
    (hI_open : IsOpen I) (h0 : 0 ∈ I) (hU_open : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hx₀ : x 0 = x₀) (hx_ode : ∀ t ∈ I, HasDerivAt x (f (x t)) t)
    (hf₀ : f x₀ ≠ 0) (hf : ContinuousAt f x₀) :
    R x₀ = x₀ ∧ ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y := by
  have h_dbl := (isDoubleAngleFormulaOn_iff x I U R).mp h_double
  have hx_ode_near : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt x (f (x t)) t :=
    Filter.eventually_of_mem (hI_open.mem_nhds h0) hx_ode
  have hx_double_near : ∀ᶠ t in nhds (0 : ℝ), x (2 * t) = R (x t) := by
    have hcont2 : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
    have h2I : ∀ᶠ t in nhds (0 : ℝ), 2 * t ∈ I :=
      (by simpa only [mul_zero] using hcont2.tendsto 0 :
        Filter.Tendsto (fun t : ℝ ↦ 2 * t) (nhds 0) (nhds 0)).eventually
        (hI_open.mem_nhds h0)
    filter_upwards [hI_open.mem_nhds h0, h2I] with t ht h2t
    exact (h_dbl t ht h2t).2.symm
  have hx₀_U : x₀ ∈ U := by
    rw [← hx₀]
    exact (h_dbl 0 h0 (by simpa only [mul_zero] using h0)).1
  have hR_at : ContDiffAt ℝ 1 R x₀ := hR.contDiffAt (hU_open.mem_nhds hx₀_U)
  exact doubleAngleFunctionalEq_near hf₀ hx₀ hx_ode_near hx_double_near hR_at hf

/-! ### Polynomial Jet Truncation Lemmas -/

private lemma contDiffAt_poly_eval (p : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k (fun h ↦ p.eval h) x := by
  have heq : (fun h ↦ p.eval h) =
      fun h ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * h ^ i := by
    ext h
    exact p.eval_eq_sum_range h
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

/-- If a real polynomial `p` satisfies `p(h) = o(h^k)` as `h → 0`, then all coefficients of `p`
of degree at most `k` vanish. -/
theorem poly_coeff_eq_zero_of_isLittleO {p : Polynomial ℝ} {k : ℕ}
    (ho : (fun h ↦ p.eval h) =o[nhds (0 : ℝ)] fun h ↦ h ^ k) :
    ∀ j ≤ k, p.coeff j = 0 := by
  have hp_cd : ContDiffAt ℝ k (fun h ↦ p.eval h) 0 := contDiffAt_poly_eval p k 0
  have h_tay := TaylorJet.contDiffAt_taylor_isLittleO_univ hp_cd
  simp only [sub_zero] at h_tay
  have h_sub : (fun h ↦ taylorWithinEval (fun y ↦ p.eval y) k Set.univ 0 h) =o[nhds (0 : ℝ)]
      fun h ↦ (h - 0) ^ k := by
    have hdiff := ho.sub h_tay
    have heq : (fun h ↦ p.eval h - (p.eval h -
        taylorWithinEval (fun y ↦ p.eval y) k Set.univ 0 h)) =
        fun h ↦ taylorWithinEval (fun y ↦ p.eval y) k Set.univ 0 h := by
      ext h
      ring
    simpa only [sub_zero, heq] using hdiff
  have h_it := TaylorJet.taylorWithinEval_eq_zero_of_isLittleO h_sub
  intro j hjk
  have hj0 := h_it j hjk
  rw [Polynomial.iteratedDeriv_eval_zero] at hj0
  exact (mul_eq_zero.mp hj0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

/-- The degree-`n` Taylor polynomial of `g : ℝ → ℝ` at `x₀`, centered at `0`. -/
@[expose] noncomputable def taylorJetPoly (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * Polynomial.X ^ j

/-- Defining equation for `taylorJetPoly`. -/
theorem taylorJetPoly_def (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) :
    taylorJetPoly n g x₀ =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * Polynomial.X ^ j :=
  rfl

/-- Coefficient formula for `taylorJetPoly`. -/
@[simp]
theorem coeff_taylorJetPoly (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) :
    (taylorJetPoly n g x₀).coeff j =
      if j ≤ n then iteratedDeriv j g x₀ / (Nat.factorial j : ℝ) else 0 := by
  rw [taylorJetPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hjn
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp only [hbj.symm, ↓reduceIte]
    · intro hj_not
      exfalso
      exact hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  · apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := by
      have hb_lt : b ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      omega
    simp only [hbj, ↓reduceIte]

/-- Evaluation of `taylorJetPoly` matches `taylorWithinEval`. -/
@[simp]
theorem eval_taylorJetPoly (n : ℕ) (g : ℝ → ℝ) (x₀ h : ℝ) :
    (taylorJetPoly n g x₀).eval h = taylorWithinEval g n Set.univ x₀ (x₀ + h) := by
  rw [taylorJetPoly_def, ← Polynomial.coe_evalRingHom, map_sum, taylor_within_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, iteratedDerivWithin_univ, add_sub_cancel_left,
    smul_eq_mul]
  ring

/-- The shifted degree-`n` Taylor polynomial `taylorJetPoly n g x₀ - C (g x₀)`, whose constant term
vanishes. -/
@[expose] noncomputable def taylorShiftPoly (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Ico 1 (n + 1),
    Polynomial.C (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * Polynomial.X ^ j

/-- Defining equation for `taylorShiftPoly`. -/
theorem taylorShiftPoly_def (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) :
    taylorShiftPoly n g x₀ =
      ∑ j ∈ Finset.Ico 1 (n + 1),
        Polynomial.C (iteratedDeriv j g x₀ / (Nat.factorial j : ℝ)) * Polynomial.X ^ j :=
  rfl

/-- Coefficient formula for `taylorShiftPoly`. -/
@[simp]
theorem coeff_taylorShiftPoly (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) :
    (taylorShiftPoly n g x₀).coeff j =
      if 1 ≤ j ∧ j ≤ n then iteratedDeriv j g x₀ / (Nat.factorial j : ℝ) else 0 := by
  rw [taylorShiftPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hjn
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp only [hbj.symm, ↓reduceIte]
    · intro hj_not
      exfalso
      exact hj_not (Finset.mem_Ico.mpr ⟨hjn.1, Nat.lt_succ_of_le hjn.2⟩)
  · apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := by
      have hb_mem := Finset.mem_Ico.mp hb
      omega
    simp only [hbj, ↓reduceIte]

/-- Evaluation of `taylorShiftPoly` equals `taylorWithinEval g n Set.univ x₀ (x₀ + h) - g x₀`. -/
@[simp]
theorem eval_taylorShiftPoly (n : ℕ) (g : ℝ → ℝ) (x₀ h : ℝ) :
    (taylorShiftPoly n g x₀).eval h = taylorWithinEval g n Set.univ x₀ (x₀ + h) - g x₀ := by
  have hsum : taylorJetPoly n g x₀ =
      Polynomial.C (g x₀) + taylorShiftPoly n g x₀ := by
    rw [taylorJetPoly_def, taylorShiftPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    simp [iteratedDeriv_zero]
  have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval h) hsum
  simp only [eval_taylorJetPoly, Polynomial.eval_add, Polynomial.eval_C] at hev
  linarith

private lemma iteratedDeriv_shift_zero (g : ℝ → ℝ) (x₀ : ℝ) (j : ℕ) :
    iteratedDeriv j (fun h ↦ g (x₀ + h)) 0 = iteratedDeriv j g x₀ := by
  rw [iteratedDeriv_comp_const_add]
  simp

private lemma iteratedDeriv_eval_taylorJetPoly_zero (n : ℕ) (g : ℝ → ℝ) (x₀ : ℝ)
    {j : ℕ} (hjn : j ≤ n) :
    iteratedDeriv j (fun h ↦ (taylorJetPoly n g x₀).eval h) 0 = iteratedDeriv j g x₀ := by
  rw [Polynomial.iteratedDeriv_eval_zero, coeff_taylorJetPoly,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjn))]
  have hj_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj_ne]

private lemma contDiffAt_shift_zero {n : ℕ} {g : ℝ → ℝ} {x₀ : ℝ} (hg : ContDiffAt ℝ n g x₀) :
    ContDiffAt ℝ n (fun h ↦ g (x₀ + h)) 0 := by
  have hadd : ContDiffAt ℝ n (fun h : ℝ ↦ x₀ + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hg' : ContDiffAt ℝ n g (x₀ + 0) := by simpa only [add_zero] using hg
  exact hg'.comp 0 hadd

/-- For a double-angle formula `R` satisfying `R x₀ = x₀` and `2 * f(R(y)) = deriv R y * f(y)`
near `x₀`, the truncated Taylor polynomial identity `2 * P_f(P_R - x₀) - P_R' * P_f` has zero
coefficients in all degrees `k ≤ m`. -/
theorem doubleAngle_taylorPoly_coeff_eq_zero {R f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ (m + 1) R x₀) (hf : ContDiffAt ℝ m f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) {k : ℕ} (hk : k ≤ m) :
    (Polynomial.C 2 * (taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀) -
      Polynomial.derivative (taylorJetPoly (m + 1) R x₀) * taylorJetPoly m f x₀).coeff k = 0 := by
  have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hshift_eq : (fun h ↦ 2 * f (R (x₀ + h))) =ᶠ[nhds (0 : ℝ)]
      fun h ↦ deriv R (x₀ + h) * f (x₀ + h) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have ht0 : Filter.Tendsto (fun h : ℝ ↦ x₀ + h) (nhds 0) (nhds x₀) := by
      simpa only [add_zero] using hcont.tendsto
    exact ht0.eventually heq
  have h_it_eq : iteratedDeriv k (fun h ↦ 2 * f (R (x₀ + h))) 0 =
      iteratedDeriv k (fun h ↦ deriv R (x₀ + h) * f (x₀ + h)) 0 :=
    hshift_eq.iteratedDeriv_eq k
  have hR_shift_cd : ContDiffAt ℝ m (fun h ↦ R (x₀ + h)) 0 :=
    (contDiffAt_shift_zero hR).of_le (by exact_mod_cast Nat.le_succ m)
  have hPR_cd : ContDiffAt ℝ m (fun h ↦ (taylorJetPoly (m + 1) R x₀).eval h) 0 :=
    contDiffAt_poly_eval (taylorJetPoly (m + 1) R x₀) m 0
  have hjet_R : ∀ j ≤ m,
      iteratedDeriv j (fun h ↦ R (x₀ + h)) 0 =
        iteratedDeriv j (fun h ↦ (taylorJetPoly (m + 1) R x₀).eval h) 0 := by
    intro j hjm
    rw [iteratedDeriv_shift_zero,
      iteratedDeriv_eval_taylorJetPoly_zero (m + 1) R x₀ (Nat.le_succ_of_le hjm)]
  have hf_at_R0 : ContDiffAt ℝ m f (R (x₀ + 0)) := by
    simpa only [add_zero, hR₀] using hf
  have h_comp1 := TaylorJet.iteratedDeriv_comp_eq_of_eq_jet hR_shift_cd hPR_cd hjet_R hf_at_R0 k hk
  have hPR_eq_shift : (fun h ↦ f ((taylorJetPoly (m + 1) R x₀).eval h)) =
      (fun u ↦ f (x₀ + u)) ∘ (fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h) := by
    ext h
    have hev := eval_taylorShiftPoly (m + 1) R x₀ h
    have hev' := eval_taylorJetPoly (m + 1) R x₀ h
    simp only [Function.comp_apply]
    congr 1
    linarith
  have hf_shift_cd : ContDiffAt ℝ m (fun u ↦ f (x₀ + u)) 0 := contDiffAt_shift_zero hf
  have hPshift_cd : ContDiffAt ℝ m (fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h) 0 :=
    contDiffAt_poly_eval (taylorShiftPoly (m + 1) R x₀) m 0
  have hPshift0 : (taylorShiftPoly (m + 1) R x₀).eval 0 = 0 := by
    simp [taylorWithinEval_self]
  have hf_shift_at0 : ContDiffAt ℝ m (fun u ↦ f (x₀ + u))
      ((taylorShiftPoly (m + 1) R x₀).eval 0) := by
    simpa only [hPshift0] using hf_shift_cd
  have h_lhs_deriv : iteratedDeriv k (fun h ↦ 2 * f (R (x₀ + h))) 0 =
      2 * (Nat.factorial k : ℝ) *
        ((taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀)).coeff k := by
    have h2 : iteratedDeriv k (fun h ↦ 2 * f (R (x₀ + h))) 0 =
        2 * iteratedDeriv k (fun h ↦ f (R (x₀ + h))) 0 :=
      iteratedDeriv_const_mul_field (2 : ℝ) (fun h ↦ f (R (x₀ + h)))
    rw [h2]
    have hcomp_R : iteratedDeriv k (fun h ↦ f (R (x₀ + h))) 0 =
        iteratedDeriv k (fun h ↦ (taylorJetPoly m f x₀).eval
          ((taylorShiftPoly (m + 1) R x₀).eval h)) 0 := by
      calc iteratedDeriv k (fun h ↦ f (R (x₀ + h))) 0
        _ = iteratedDeriv k (f ∘ fun h ↦ R (x₀ + h)) 0 := rfl
        _ = iteratedDeriv k (f ∘ fun h ↦ (taylorJetPoly (m + 1) R x₀).eval h) 0 := h_comp1
        _ = iteratedDeriv k ((fun u ↦ f (x₀ + u)) ∘
              fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h) 0 := by
            rw [← hPR_eq_shift]
            rfl
        _ = iteratedDeriv k ((fun u ↦ (taylorJetPoly m f x₀).eval u) ∘
              fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h) 0 := by
            have hdiff_lo : (fun u ↦ f (x₀ + u) - (taylorJetPoly m f x₀).eval u) =o[nhds (0 : ℝ)]
                fun u ↦ (u - 0) ^ m := by
              have hlo := TaylorJet.contDiffAt_taylor_isLittleO_univ hf_shift_cd
              have hpol : ∀ u, taylorWithinEval (fun v ↦ f (x₀ + v)) m Set.univ 0 u =
                  (taylorJetPoly m f x₀).eval u := by
                intro u
                rw [eval_taylorJetPoly, taylor_within_apply, taylor_within_apply]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [iteratedDerivWithin_univ, iteratedDeriv_shift_zero, sub_zero,
                  add_sub_cancel_left]
              simpa only [hpol] using hlo
            have h_g_O : (fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h - 0) =O[nhds (0 : ℝ)]
                fun h ↦ h - 0 := by
              have hd :=
                ((taylorShiftPoly (m + 1) R x₀).differentiableAt (x := 0)).hasDerivAt.isBigO_sub
              simpa only [hPshift0] using hd
            have h_comp_lo :
                (fun h ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval h) -
                  (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval h))
                =o[nhds (0 : ℝ)] fun h ↦ (h - 0) ^ m := by
              have ht0 : Filter.Tendsto (fun h ↦ (taylorShiftPoly (m + 1) R x₀).eval h)
                  (nhds 0) (nhds 0) := by
                simpa only [hPshift0] using hPshift_cd.continuousAt.tendsto
              have h1 := hdiff_lo.comp_tendsto ht0
              have h2 : (fun h ↦ ((taylorShiftPoly (m + 1) R x₀).eval h - 0) ^ m) =O[nhds (0 : ℝ)]
                  fun h ↦ (h - 0) ^ m := h_g_O.pow m
              exact h1.trans_isBigO h2
            have h_cd1 : ContDiffAt ℝ m
                (fun s ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval s)) 0 :=
              ContDiffAt.comp (g := fun u ↦ f (x₀ + u))
                (f := fun s ↦ (taylorShiftPoly (m + 1) R x₀).eval s) 0 hf_shift_at0 hPshift_cd
            have h_cd2 : ContDiffAt ℝ m
                (fun h ↦ (taylorJetPoly m f x₀).eval
                  ((taylorShiftPoly (m + 1) R x₀).eval h)) 0 := by
              have hcomp_eq :
                  (fun h ↦ (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval h)) =
                    fun h ↦ ((taylorJetPoly m f x₀).comp
                      (taylorShiftPoly (m + 1) R x₀)).eval h := by
                ext h
                rw [Polynomial.eval_comp]
              rw [hcomp_eq]
              exact contDiffAt_poly_eval
                ((taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀)) m 0
            have h_tay_diff : (fun h ↦ taylorWithinEval
                (fun s ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval s) -
                  (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval s))
                m Set.univ 0 h) =o[nhds (0 : ℝ)] fun h ↦ (h - 0) ^ m := by
              have hlo := TaylorJet.contDiffAt_taylor_isLittleO_univ (h_cd1.sub h_cd2)
              have hsub1 := Asymptotics.IsLittleO.sub h_comp_lo hlo
              have heq2 : (fun h ↦ (f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval h) -
                  (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval h)) -
                  ((f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval h) -
                    (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval h)) -
                    taylorWithinEval
                      (fun s ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval s) -
                        (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval s))
                      m Set.univ 0 h)) =
                  fun h ↦ taylorWithinEval
                    (fun s ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval s) -
                      (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval s))
                    m Set.univ 0 h := by
                ext h
                ring
              simpa only [heq2] using hsub1
            have h_zero := TaylorJet.taylorWithinEval_eq_zero_of_isLittleO h_tay_diff k hk
            change iteratedDeriv k
              ((fun s ↦ f (x₀ + (taylorShiftPoly (m + 1) R x₀).eval s)) -
                fun s ↦ (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval s)) 0 = 0
              at h_zero
            rw [iteratedDeriv_sub (h_cd1.of_le (by exact_mod_cast hk))
              (h_cd2.of_le (by exact_mod_cast hk))] at h_zero
            exact sub_eq_zero.mp h_zero
    rw [hcomp_R]
    have hpoly_comp :
        (fun h ↦ (taylorJetPoly m f x₀).eval ((taylorShiftPoly (m + 1) R x₀).eval h)) =
          fun h ↦ ((taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀)).eval h := by
      ext h
      rw [Polynomial.eval_comp]
    rw [hpoly_comp, Polynomial.iteratedDeriv_eval_zero]
    ring
  have hdR_cd : ContDiffAt ℝ m (deriv R) x₀ := hR.derivWithin le_rfl
  have hdR_shift_cd : ContDiffAt ℝ m (fun h ↦ deriv R (x₀ + h)) 0 := contDiffAt_shift_zero hdR_cd
  have h_mul_jet := TaylorJet.taylorJet_mul hdR_shift_cd hf_shift_cd
  have h_rhs_deriv : iteratedDeriv k (fun h ↦ deriv R (x₀ + h) * f (x₀ + h)) 0 =
      (Nat.factorial k : ℝ) *
        (Polynomial.derivative (taylorJetPoly (m + 1) R x₀) * taylorJetPoly m f x₀).coeff k := by
    have h_coeff_k := congrArg (TruncatedPolynomial.coeff k) h_mul_jet
    rw [TaylorJet.coeff_taylorJet_of_le hk,
      TruncatedPolynomial.coeff_mul_eq_sum_range hk] at h_coeff_k
    have h_deriv_coeff : ∀ i ≤ m,
        TruncatedPolynomial.coeff i (TaylorJet.taylorJet m (fun h ↦ deriv R (x₀ + h)) 0) =
          (Polynomial.derivative (taylorJetPoly (m + 1) R x₀)).coeff i := by
      intro i him
      rw [TaylorJet.coeff_taylorJet_of_le him, iteratedDeriv_shift_zero, ← iteratedDeriv_succ',
        Polynomial.coeff_derivative, coeff_taylorJetPoly,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.succ_le_succ him))),
        Nat.factorial_succ]
      push_cast
      have hi_ne : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hi_ne, hi1_ne]
    have h_f_coeff : ∀ j ≤ m,
        TruncatedPolynomial.coeff j (TaylorJet.taylorJet m (fun h ↦ f (x₀ + h)) 0) =
          (taylorJetPoly m f x₀).coeff j := by
      intro j hjm
      rw [TaylorJet.coeff_taylorJet_of_le hjm, iteratedDeriv_shift_zero, coeff_taylorJetPoly,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjm))]
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (Polynomial.derivative (taylorJetPoly (m + 1) R x₀)).coeff i *
          (taylorJetPoly m f x₀).coeff j)]
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
        TruncatedPolynomial.coeff j (TaylorJet.taylorJet m (fun h ↦ deriv R (x₀ + h)) 0) *
          TruncatedPolynomial.coeff (k - j) (TaylorJet.taylorJet m (fun h ↦ f (x₀ + h)) 0) =
        ∑ j ∈ Finset.range (k + 1),
          (Polynomial.derivative (taylorJetPoly (m + 1) R x₀)).coeff j *
            (taylorJetPoly m f x₀).coeff (k - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [h_deriv_coeff j (hjk.trans hk), h_f_coeff (k - j) ((Nat.sub_le k j).trans hk)]
    rw [hsum_eq] at h_coeff_k
    have hmul_k := (div_eq_iff hk_ne).mp h_coeff_k
    linarith [mul_comm (Nat.factorial k : ℝ)
      (∑ j ∈ Finset.range (k + 1),
        (Polynomial.derivative (taylorJetPoly (m + 1) R x₀)).coeff j *
          (taylorJetPoly m f x₀).coeff (k - j))]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have h_final : 2 * ((taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀)).coeff k =
      (Polynomial.derivative (taylorJetPoly (m + 1) R x₀) * taylorJetPoly m f x₀).coeff k := by
    have h_mul_eq : (Nat.factorial k : ℝ) * (2 * ((taylorJetPoly m f x₀).comp
        (taylorShiftPoly (m + 1) R x₀)).coeff k) =
        (Nat.factorial k : ℝ) * (Polynomial.derivative (taylorJetPoly (m + 1) R x₀) *
          taylorJetPoly m f x₀).coeff k := by
      linarith [h_it_eq, h_lhs_deriv, h_rhs_deriv]
    exact mul_left_cancel₀ hk_ne h_mul_eq
  linarith

/-! ### Explicit Derivative Formulas up to Order 10 -/

private def mulCoeff (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

private def powCoeff (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | j + 1, k => mulCoeff (powCoeff b j) b k

private def compCoeff (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), a j * powCoeff b j m

private lemma powCoeff_eq_poly_pow_coeff {p : Polynomial ℝ} {b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ i ≤ N, p.coeff i = b i) (j : ℕ) {k : ℕ} (hk : k ≤ N) :
    (p ^ j).coeff k = powCoeff b j k := by
  induction j generalizing k with
  | zero =>
    simp [powCoeff, Polynomial.coeff_one]
  | succ j ih =>
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ (p ^ j).coeff i * p.coeff l)]
    simp only [powCoeff, mulCoeff]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [ih (hik.trans hk), hb (k - i) ((Nat.sub_le k i).trans hk)]

private lemma doubleAngle_recurrence_eq {R f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ (m + 1) R x₀) (hf : ContDiffAt ℝ m f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    2 * compCoeff (fun j ↦ iteratedDeriv j f x₀ / (Nat.factorial j : ℝ))
        (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) m =
      ∑ i ∈ Finset.range (m + 1),
        (iteratedDeriv (i + 1) R x₀ / (Nat.factorial i : ℝ)) *
          (iteratedDeriv (m - i) f x₀ / (Nat.factorial (m - i) : ℝ)) := by
  have hcoeff := doubleAngle_taylorPoly_coeff_eq_zero hR₀ hR hf heq (le_refl m)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hcoeff
  have hcomp : ((taylorJetPoly m f x₀).comp (taylorShiftPoly (m + 1) R x₀)).coeff m =
      compCoeff (fun j ↦ iteratedDeriv j f x₀ / (Nat.factorial j : ℝ))
        (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) m := by
    rw [taylorJetPoly_def, Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.coeff_C_mul, compCoeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine powCoeff_eq_poly_pow_coeff (N := m) (fun i him ↦ ?_) j (le_refl m)
    rw [coeff_taylorShiftPoly]
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      simp [hi0, hi1, Nat.le_succ_of_le him]
  have hprod : (Polynomial.derivative (taylorJetPoly (m + 1) R x₀) * taylorJetPoly m f x₀).coeff m =
      ∑ i ∈ Finset.range (m + 1),
        (iteratedDeriv (i + 1) R x₀ / (Nat.factorial i : ℝ)) *
          (iteratedDeriv (m - i) f x₀ / (Nat.factorial (m - i) : ℝ)) := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (Polynomial.derivative (taylorJetPoly (m + 1) R x₀)).coeff i *
          (taylorJetPoly m f x₀).coeff j)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_derivative, coeff_taylorJetPoly,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.succ_le_succ him))),
      coeff_taylorJetPoly,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((Nat.sub_le m i).trans (le_refl m)))),
      Nat.factorial_succ]
    push_cast
    have hi_ne : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    field_simp [hi_ne, hi1_ne]
  rw [hcomp, hprod] at hcoeff
  linarith

/-- Zeroth derivative of a double-angle formula at `x₀`: `R(x₀) = x₀`. -/
theorem doubleAngle_iteratedDeriv_zero {R : ℝ → ℝ} {x₀ : ℝ} (hR₀ : R x₀ = x₀) :
    iteratedDeriv 0 R x₀ = x₀ := by
  simpa only [iteratedDeriv_zero] using hR₀

/-- First derivative of a double-angle formula at `x₀`: `R'(x₀) = 2`. -/
theorem doubleAngle_iteratedDeriv_one {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 1 R x₀) (hf : ContDiffAt ℝ 0 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 1 R x₀ = 2 := by
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, powCoeff, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
    div_one, ↓reduceIte, mul_one, iteratedDeriv_zero, zero_add, Nat.sub_zero] at hrec
  exact mul_right_cancel₀ hf₀ (by linarith)

/-- Second derivative of a double-angle formula at `x₀`: `R''(x₀) = 2 * f'(x₀) / f(x₀)`. -/
theorem doubleAngle_iteratedDeriv_two {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 2 R x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 2 R x₀ = 2 * iteratedDeriv 1 f x₀ / f x₀ := by
  have hr1 := doubleAngle_iteratedDeriv_one hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, powCoeff, mulCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDeriv_zero, iteratedDeriv_one, hr1] at hrec
  norm_num [Nat.factorial] at hrec
  rw [iteratedDeriv_one, eq_div_iff hf₀]
  linarith

/-- Third derivative of a double-angle formula at `x₀`: `R'''(x₀) = 6 * f''(x₀) / f(x₀)`. -/
theorem doubleAngle_iteratedDeriv_three {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 3 R x₀) (hf : ContDiffAt ℝ 2 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 3 R x₀ = 6 * iteratedDeriv 2 f x₀ / f x₀ := by
  have hr1 := doubleAngle_iteratedDeriv_one hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr2 := doubleAngle_iteratedDeriv_two hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, powCoeff, mulCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2] at hrec
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [eq_div_iff hf₀]
  have hmul : f x₀ * (iteratedDeriv 3 R x₀ * f x₀) = f x₀ * (6 * iteratedDeriv 2 f x₀) := by
    linarith
  exact mul_left_cancel₀ hf₀ hmul

/-- Third-order Taylor polynomial of the double-angle formula `R` at `x₀`. -/
theorem doubleAngle_taylorWithinEval_three {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 3 R x₀) (hf : ContDiffAt ℝ 2 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) (x : ℝ) :
    taylorWithinEval R 3 Set.univ x₀ x =
      x₀ + 2 * (x - x₀) + (iteratedDeriv 1 f x₀ / f x₀) * (x - x₀) ^ 2 +
        (iteratedDeriv 2 f x₀ / f x₀) * (x - x₀) ^ 3 := by
  have hr1 := doubleAngle_iteratedDeriv_one hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr2 := doubleAngle_iteratedDeriv_two hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr3 := doubleAngle_iteratedDeriv_three hf₀ hR₀ hR hf heq
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDerivWithin_univ,
    iteratedDeriv_zero, hR₀, hr1, hr2, hr3, smul_eq_mul]
  norm_num [Nat.factorial]
  ring

private lemma powCoeff_eq_zero_of_lt {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    ∀ {j k : ℕ}, k < j → powCoeff b j k = 0
  | 0, _, hjk => by omega
  | j + 1, k, hjk => by
    simp only [powCoeff, mulCoeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases hik_eq : i = k
    · subst hik_eq
      simp [hb0]
    · have hi_lt_j : i < j := by omega
      rw [powCoeff_eq_zero_of_lt hb0 hi_lt_j, zero_mul]

private lemma powCoeff_succ_eq_sum_Ico {b : ℕ → ℝ} (hb0 : b 0 = 0) (j k : ℕ) :
    powCoeff b (j + 1) k =
      ∑ i ∈ Finset.Ico j k, powCoeff b j i * b (k - i) := by
  simp only [powCoeff, mulCoeff]
  rw [← Finset.sum_subset (s₁ := Finset.Ico j k) (s₂ := Finset.range (k + 1))]
  · intro i hi
    have hi_ico := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi hi_not
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hnot := Finset.mem_Ico.not.mp hi_not
    by_cases hij : j ≤ i
    · have hik_eq : i = k := by omega
      subst hik_eq
      simp [hb0]
    · have hi_lt_j : i < j := by omega
      rw [powCoeff_eq_zero_of_lt hb0 hi_lt_j, zero_mul]

private lemma rJetPow_0 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 0 k =
      if k = 0 then 1 else 0 := rfl

private lemma rJetPow_1 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 1 k =
      if k = 0 then 0 else iteratedDeriv k R x₀ / (Nat.factorial k : ℝ) := by
  rw [powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 0 k]
  cases k with
  | zero => simp
  | succ k => simp [rJetPow_0, Finset.sum_range_succ']

private lemma rJetPow_2 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 2 k =
      ∑ i ∈ Finset.Ico 1 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 1 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 1 k

private lemma rJetPow_3 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 3 k =
      ∑ i ∈ Finset.Ico 2 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 2 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 2 k

private lemma rJetPow_4 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 4 k =
      ∑ i ∈ Finset.Ico 3 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 3 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 3 k

private lemma rJetPow_5 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 5 k =
      ∑ i ∈ Finset.Ico 4 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 4 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 4 k

private lemma rJetPow_6 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 6 k =
      ∑ i ∈ Finset.Ico 5 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 5 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 5 k

private lemma rJetPow_7 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 7 k =
      ∑ i ∈ Finset.Ico 6 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 6 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 6 k

private lemma rJetPow_8 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 8 k =
      ∑ i ∈ Finset.Ico 7 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 7 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 7 k

private lemma rJetPow_9 (R : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    powCoeff (fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) 9 k =
      ∑ i ∈ Finset.Ico 8 k,
        powCoeff (fun j ↦ if j = 0 then 0 else iteratedDeriv j R x₀ / (Nat.factorial j : ℝ)) 8 i *
          (if k - i = 0 then 0 else iteratedDeriv (k - i) R x₀ / (Nat.factorial (k - i) : ℝ)) :=
  powCoeff_succ_eq_sum_Ico
    (b := fun i ↦ if i = 0 then 0 else iteratedDeriv i R x₀ / (Nat.factorial i : ℝ)) rfl 8 k

private lemma doubleAngle_iteratedDeriv_one_to_three {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 3 R x₀) (hf : ContDiffAt ℝ 2 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 1 R x₀ = 2 ∧
      iteratedDeriv 2 R x₀ = 2 * iteratedDeriv 1 f x₀ / f x₀ ∧
      iteratedDeriv 3 R x₀ = 6 * iteratedDeriv 2 f x₀ / f x₀ :=
  ⟨doubleAngle_iteratedDeriv_one hf₀ hR₀ (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq,
    doubleAngle_iteratedDeriv_two hf₀ hR₀ (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq,
    doubleAngle_iteratedDeriv_three hf₀ hR₀ (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq⟩

/-- Fourth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_four {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 4 R x₀) (hf : ContDiffAt ℝ 3 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 4 R x₀ =
      2 / f x₀ ^ 2 * (7 * iteratedDeriv 3 f x₀ * f x₀ +
        6 * iteratedDeriv 1 f x₀ * iteratedDeriv 2 f x₀) := by
  obtain ⟨hr1, hr2, hr3⟩ := doubleAngle_iteratedDeriv_one_to_three hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3] at hrec
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hf₀)]
  have hmul : f x₀ * (iteratedDeriv 4 R x₀ * f x₀) =
      iteratedDeriv 4 R x₀ * f x₀ ^ 2 := by ring
  linarith [hmul]

/-- Fifth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_five {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 5 R x₀) (hf : ContDiffAt ℝ 4 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 5 R x₀ =
      30 * (f x₀ * iteratedDeriv 4 f x₀ + 2 * iteratedDeriv 2 f x₀ ^ 2 +
        2 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀) / f x₀ ^ 2 := by
  obtain ⟨hr1, hr2, hr3⟩ := doubleAngle_iteratedDeriv_one_to_three hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hr4 := doubleAngle_iteratedDeriv_four hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4] at hrec
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, eq_div_iff (pow_ne_zero 2 hf₀)]
  have hmul : f x₀ * (iteratedDeriv 5 R x₀ * f x₀ ^ 2) =
      f x₀ * (30 * (f x₀ * iteratedDeriv 4 f x₀ + 2 * iteratedDeriv 2 f x₀ ^ 2 +
        2 * iteratedDeriv 3 f x₀ * deriv f x₀)) := by
    linarith
  exact mul_left_cancel₀ hf₀ hmul

/-- Sixth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_six {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 6 R x₀) (hf : ContDiffAt ℝ 5 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 6 R x₀ =
      1 / f x₀ ^ 3 * (62 * iteratedDeriv 5 f x₀ * f x₀ ^ 2 +
        20 * (28 * f x₀ * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀ +
          3 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀ ^ 2 +
          iteratedDeriv 1 f x₀ *
            (11 * f x₀ * iteratedDeriv 4 f x₀ + 9 * iteratedDeriv 2 f x₀ ^ 2))) := by
  obtain ⟨hr1, hr2, hr3⟩ := doubleAngle_iteratedDeriv_one_to_three hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hr4 := doubleAngle_iteratedDeriv_four hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr5 := doubleAngle_iteratedDeriv_five hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4, rJetPow_5,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4, hr5] at hrec
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, div_mul_eq_mul_div, one_mul, eq_div_iff (pow_ne_zero 3 hf₀)]
  linarith

private lemma doubleAngle_iteratedDeriv_one_to_six {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 6 R x₀) (hf : ContDiffAt ℝ 5 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 1 R x₀ = 2 ∧
      iteratedDeriv 2 R x₀ = 2 * iteratedDeriv 1 f x₀ / f x₀ ∧
      iteratedDeriv 3 R x₀ = 6 * iteratedDeriv 2 f x₀ / f x₀ ∧
      iteratedDeriv 4 R x₀ =
        2 / f x₀ ^ 2 * (7 * iteratedDeriv 3 f x₀ * f x₀ +
          6 * iteratedDeriv 1 f x₀ * iteratedDeriv 2 f x₀) ∧
      iteratedDeriv 5 R x₀ =
        30 * (f x₀ * iteratedDeriv 4 f x₀ + 2 * iteratedDeriv 2 f x₀ ^ 2 +
          2 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀) / f x₀ ^ 2 ∧
      iteratedDeriv 6 R x₀ =
        1 / f x₀ ^ 3 * (62 * iteratedDeriv 5 f x₀ * f x₀ ^ 2 +
          20 * (28 * f x₀ * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀ +
            3 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀ ^ 2 +
            iteratedDeriv 1 f x₀ *
              (11 * f x₀ * iteratedDeriv 4 f x₀ + 9 * iteratedDeriv 2 f x₀ ^ 2))) := by
  obtain ⟨hr1, hr2, hr3⟩ := doubleAngle_iteratedDeriv_one_to_three hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  exact ⟨hr1, hr2, hr3,
    doubleAngle_iteratedDeriv_four hf₀ hR₀ (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq,
    doubleAngle_iteratedDeriv_five hf₀ hR₀ (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq,
    doubleAngle_iteratedDeriv_six hf₀ hR₀ hR hf heq⟩

/-- Seventh derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_seven {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 7 R x₀) (hf : ContDiffAt ℝ 6 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 7 R x₀ =
      14 / f x₀ ^ 3 * (9 * iteratedDeriv 6 f x₀ * f x₀ ^ 2 +
        10 * (9 * iteratedDeriv 2 f x₀ ^ 3 + 4 * iteratedDeriv 4 f x₀ * iteratedDeriv 1 f x₀ ^ 2 +
          5 * f x₀ * (2 * iteratedDeriv 3 f x₀ ^ 2 + iteratedDeriv 5 f x₀ * iteratedDeriv 1 f x₀) +
          (15 * f x₀ * iteratedDeriv 4 f x₀ + 23 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀) *
            iteratedDeriv 2 f x₀)) := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := doubleAngle_iteratedDeriv_one_to_six hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4,
    rJetPow_5, rJetPow_6,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4, hr5, hr6] at hrec
  clear hr1 hr2 hr3 hr4 hr5 hr6
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hf₀)]
  have hmul : f x₀ * (iteratedDeriv 7 R x₀ * f x₀ ^ 3) =
      f x₀ * (14 * (9 * iteratedDeriv 6 f x₀ * f x₀ ^ 2 +
        10 * (9 * iteratedDeriv 2 f x₀ ^ 3 + 4 * iteratedDeriv 4 f x₀ * deriv f x₀ ^ 2 +
          5 * f x₀ * (2 * iteratedDeriv 3 f x₀ ^ 2 + iteratedDeriv 5 f x₀ * deriv f x₀) +
          (15 * f x₀ * iteratedDeriv 4 f x₀ + 23 * iteratedDeriv 3 f x₀ * deriv f x₀) *
            iteratedDeriv 2 f x₀))) := by
    linarith
  exact mul_left_cancel₀ hf₀ hmul

/-- Eighth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_eight {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 8 R x₀) (hf : ContDiffAt ℝ 7 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 8 R x₀ =
      1 / f x₀ ^ 4 * (254 * iteratedDeriv 7 f x₀ * f x₀ ^ 3 +
        28 * (20 * iteratedDeriv 4 f x₀ * iteratedDeriv 1 f x₀ ^ 3 +
          f x₀ * (251 * f x₀ * iteratedDeriv 5 f x₀ * iteratedDeriv 2 f x₀ +
            5 * iteratedDeriv 3 f x₀ *
              (81 * f x₀ * iteratedDeriv 4 f x₀ + 199 * iteratedDeriv 2 f x₀ ^ 2)) +
          5 * iteratedDeriv 1 f x₀ ^ 2 *
            (23 * f x₀ * iteratedDeriv 5 f x₀ + 32 * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀) +
          iteratedDeriv 1 f x₀ * (180 * iteratedDeriv 2 f x₀ ^ 3 +
            f x₀ * (73 * f x₀ * iteratedDeriv 6 f x₀ + 455 * iteratedDeriv 3 f x₀ ^ 2) +
            715 * f x₀ * iteratedDeriv 4 f x₀ * iteratedDeriv 2 f x₀))) := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := doubleAngle_iteratedDeriv_one_to_six hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hr7 := doubleAngle_iteratedDeriv_seven hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4,
    rJetPow_5, rJetPow_6, rJetPow_7,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hrec
  clear hr1 hr2 hr3 hr4 hr5 hr6 hr7
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, div_mul_eq_mul_div, one_mul, eq_div_iff (pow_ne_zero 4 hf₀)]
  linarith

/-- Ninth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_nine {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 9 R x₀) (hf : ContDiffAt ℝ 8 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 9 R x₀ =
      1 / f x₀ ^ 4 * (510 * iteratedDeriv 8 f x₀ * f x₀ ^ 3 +
        84 * (540 * iteratedDeriv 2 f x₀ ^ 4 +
          90 * iteratedDeriv 5 f x₀ * iteratedDeriv 1 f x₀ ^ 3 +
          6 * (29 * f x₀ * iteratedDeriv 6 f x₀ + 75 * iteratedDeriv 3 f x₀ ^ 2) *
            iteratedDeriv 1 f x₀ ^ 2 +
          f x₀ ^ 2 *
            (295 * iteratedDeriv 4 f x₀ ^ 2 + 488 * iteratedDeriv 3 f x₀ * iteratedDeriv 5 f x₀) +
          f x₀ *
            (67 * f x₀ * iteratedDeriv 7 f x₀ +
              1820 * iteratedDeriv 3 f x₀ * iteratedDeriv 4 f x₀) *
            iteratedDeriv 1 f x₀ +
          270 *
            (7 * f x₀ * iteratedDeriv 4 f x₀ + 9 * iteratedDeriv 3 f x₀ * iteratedDeriv 1 f x₀) *
            iteratedDeriv 2 f x₀ ^ 2 +
          2 * (405 * iteratedDeriv 4 f x₀ * iteratedDeriv 1 f x₀ ^ 2 +
            f x₀ * (130 * f x₀ * iteratedDeriv 6 f x₀ + 1235 * iteratedDeriv 3 f x₀ ^ 2 +
              603 * iteratedDeriv 5 f x₀ * iteratedDeriv 1 f x₀)) * iteratedDeriv 2 f x₀)) := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := doubleAngle_iteratedDeriv_one_to_six hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hr7 := doubleAngle_iteratedDeriv_seven hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr8 := doubleAngle_iteratedDeriv_eight hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4,
    rJetPow_5, rJetPow_6, rJetPow_7, rJetPow_8,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8] at hrec
  clear hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  rw [iteratedDeriv_one, div_mul_eq_mul_div, one_mul, eq_div_iff (pow_ne_zero 4 hf₀)]
  have hmul : f x₀ * (iteratedDeriv 9 R x₀ * f x₀ ^ 4) =
      f x₀ * (510 * iteratedDeriv 8 f x₀ * f x₀ ^ 3 +
        84 * (540 * iteratedDeriv 2 f x₀ ^ 4 + 90 * iteratedDeriv 5 f x₀ * deriv f x₀ ^ 3 +
          6 * (29 * f x₀ * iteratedDeriv 6 f x₀ + 75 * iteratedDeriv 3 f x₀ ^ 2) *
            deriv f x₀ ^ 2 +
          f x₀ ^ 2 *
            (295 * iteratedDeriv 4 f x₀ ^ 2 + 488 * iteratedDeriv 3 f x₀ * iteratedDeriv 5 f x₀) +
          f x₀ *
            (67 * f x₀ * iteratedDeriv 7 f x₀ +
              1820 * iteratedDeriv 3 f x₀ * iteratedDeriv 4 f x₀) *
            deriv f x₀ +
          270 *
            (7 * f x₀ * iteratedDeriv 4 f x₀ + 9 * iteratedDeriv 3 f x₀ * deriv f x₀) *
            iteratedDeriv 2 f x₀ ^ 2 +
          2 * (405 * iteratedDeriv 4 f x₀ * deriv f x₀ ^ 2 +
            f x₀ * (130 * f x₀ * iteratedDeriv 6 f x₀ + 1235 * iteratedDeriv 3 f x₀ ^ 2 +
              603 * iteratedDeriv 5 f x₀ * deriv f x₀)) * iteratedDeriv 2 f x₀)) := by
    linarith
  exact mul_left_cancel₀ hf₀ hmul

/-- Tenth derivative of a double-angle formula at `x₀`. -/
theorem doubleAngle_iteratedDeriv_ten {R f : ℝ → ℝ} {x₀ : ℝ}
    (hf₀ : f x₀ ≠ 0) (hR₀ : R x₀ = x₀) (hR : ContDiffAt ℝ 10 R x₀) (hf : ContDiffAt ℝ 9 f x₀)
    (heq : ∀ᶠ y in nhds x₀, 2 * f (R y) = deriv R y * f y) :
    iteratedDeriv 10 R x₀ =
      2 / f x₀ ^ 5 * (511 * iteratedDeriv 9 f x₀ * f x₀ ^ 4 +
        3780 * iteratedDeriv 5 f x₀ * iteratedDeriv 1 f x₀ ^ 4 +
        252 * iteratedDeriv 1 f x₀ ^ 3 *
          (117 * f x₀ * iteratedDeriv 6 f x₀ + 75 * iteratedDeriv 3 f x₀ ^ 2 +
            175 * iteratedDeriv 4 f x₀ * iteratedDeriv 2 f x₀) +
        12 * f x₀ * (78330 * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀ ^ 3 +
          7 * f x₀ * (3170 * iteratedDeriv 3 f x₀ ^ 3 +
            4647 * iteratedDeriv 5 f x₀ * iteratedDeriv 2 f x₀ ^ 2 +
            14440 * iteratedDeriv 4 f x₀ * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀) +
          f x₀ ^ 2 * (2679 * iteratedDeriv 7 f x₀ * iteratedDeriv 2 f x₀ +
            5726 * iteratedDeriv 3 f x₀ * iteratedDeriv 6 f x₀ +
            8029 * iteratedDeriv 4 f x₀ * iteratedDeriv 5 f x₀)) +
        42 * iteratedDeriv 1 f x₀ ^ 2 *
          (7158 * f x₀ * iteratedDeriv 5 f x₀ * iteratedDeriv 2 f x₀ +
            4350 * iteratedDeriv 3 f x₀ * iteratedDeriv 2 f x₀ ^ 2 +
            f x₀ * (683 * f x₀ * iteratedDeriv 7 f x₀ +
              9530 * iteratedDeriv 3 f x₀ * iteratedDeriv 4 f x₀)) +
        6 * iteratedDeriv 1 f x₀ * (18900 * iteratedDeriv 2 f x₀ ^ 4 +
          158340 * f x₀ * iteratedDeriv 4 f x₀ * iteratedDeriv 2 f x₀ ^ 2 +
          14 * f x₀ * (2648 * f x₀ * iteratedDeriv 6 f x₀ + 13805 * iteratedDeriv 3 f x₀ ^ 2) *
            iteratedDeriv 2 f x₀ +
          f x₀ ^ 2 * (1237 * f x₀ * iteratedDeriv 8 f x₀ + 38115 * iteratedDeriv 4 f x₀ ^ 2 +
            64974 * iteratedDeriv 3 f x₀ * iteratedDeriv 5 f x₀))) := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := doubleAngle_iteratedDeriv_one_to_six hf₀ hR₀
    (hR.of_le (by norm_num)) (hf.of_le (by norm_num)) heq
  have hr7 := doubleAngle_iteratedDeriv_seven hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr8 := doubleAngle_iteratedDeriv_eight hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hr9 := doubleAngle_iteratedDeriv_nine hf₀ hR₀ (hR.of_le (by norm_num))
    (hf.of_le (by norm_num)) heq
  have hrec := doubleAngle_recurrence_eq hR₀ hR hf heq
  simp only [compCoeff, rJetPow_0, rJetPow_1, rJetPow_2, rJetPow_3, rJetPow_4,
    rJetPow_5, rJetPow_6, rJetPow_7, rJetPow_8, rJetPow_9,
    Finset.sum_Ico_eq_sum_range, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero] at hrec
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
    at hrec
  clear hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  rw [iteratedDeriv_one, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 5 hf₀)]
  set f0 := f x₀
  set f1 := deriv f x₀
  set f2 := iteratedDeriv 2 f x₀
  set f3 := iteratedDeriv 3 f x₀
  set f4 := iteratedDeriv 4 f x₀
  set f5 := iteratedDeriv 5 f x₀
  set f6 := iteratedDeriv 6 f x₀
  set f7 := iteratedDeriv 7 f x₀
  set f8 := iteratedDeriv 8 f x₀
  set f9 := iteratedDeriv 9 f x₀
  set r10 := iteratedDeriv 10 R x₀
  norm_num [Nat.factorial] at hrec
  field_simp [hf₀] at hrec
  refine mul_left_cancel₀
    (by norm_num : (2 * 6 * 24 ^ 2 * 120 ^ 2 * 720 * 5040 * 40320 : ℝ) ≠ 0) ?_
  linear_combination -hrec

/-! ### Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness instantiating `doubleAngleFunctionalEq_near`,
`doubleAngle_taylorPoly_coeff_eq_zero`, `doubleAngle_iteratedDeriv_two`, and
`doubleAngle_iteratedDeriv_three` on the autonomous ODE `x'(t) = x(t)^2` with `x(0) = 1`, solved
by `x(t) = 1 / (1 - t)` with double-angle formula `R(y) = y / (2 - y)`. -/
theorem toy_doubleAngle_taylor_witness :
    let x : ℝ → ℝ := fun t ↦ 1 / (1 - t)
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    let R : ℝ → ℝ := fun y ↦ y / (2 - y)
    x 0 = 1 ∧
      (∀ᶠ t in nhds (0 : ℝ), HasDerivAt x (f (x t)) t) ∧
      (∀ᶠ t in nhds (0 : ℝ), x (2 * t) = R (x t)) ∧
      R 1 = 1 ∧
      (∀ᶠ y in nhds (1 : ℝ), 2 * f (R y) = deriv R y * f y) ∧
      (∀ k ≤ 3,
        (Polynomial.C 2 * (taylorJetPoly 3 f 1).comp (taylorShiftPoly 4 R 1) -
          Polynomial.derivative (taylorJetPoly 4 R 1) * taylorJetPoly 3 f 1).coeff k = 0) ∧
      iteratedDeriv 2 R 1 = 4 ∧
      iteratedDeriv 3 R 1 = 12 := by
  intro x f R
  have hf₀ : f 1 ≠ 0 := by simp [f]
  have hx₀ : x 0 = 1 := by simp [x]
  have hx_ode : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt x (f (x t)) t := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    simp only [Set.mem_Iio] at ht
    have ht1 : 1 - t ≠ 0 := by linarith
    have hd0 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_sub 1).inv ht1
    have hd : HasDerivAt x (-(-1) / (1 - t) ^ 2) t :=
      hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ one_div (1 - s))
    convert hd using 1
    dsimp only [x, f]
    rw [one_div, inv_pow, neg_neg, one_div]
  have hx_double : ∀ᶠ t in nhds (0 : ℝ), x (2 * t) = R (x t) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    simp only [Set.mem_Iio] at ht
    have ht1 : 1 - t ≠ 0 := by linarith
    have hden : 2 - 1 / (1 - t) = (1 - 2 * t) / (1 - t) := by
      field_simp [ht1]
      ring
    simp only [x, R]
    rw [hden, div_div_div_cancel_right₀ ht1]
  have hR_cd : ContDiffAt ℝ 4 R 1 :=
    contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by norm_num)
  have hf_cd : ContDiffAt ℝ 3 f 1 := contDiffAt_id.pow 2
  obtain ⟨hR₁, heq⟩ := doubleAngleFunctionalEq_near hf₀ hx₀ hx_ode hx_double
    (hR_cd.of_le (by norm_num)) hf_cd.continuousAt
  have hcoeff : ∀ k ≤ 3,
      (Polynomial.C 2 * (taylorJetPoly 3 f 1).comp (taylorShiftPoly 4 R 1) -
        Polynomial.derivative (taylorJetPoly 4 R 1) * taylorJetPoly 3 f 1).coeff k = 0 :=
    fun k hk ↦ doubleAngle_taylorPoly_coeff_eq_zero hR₁ hR_cd hf_cd heq hk
  have hderiv_f : deriv f = fun y : ℝ ↦ 2 * y := by
    ext y
    have hd : HasDerivAt f (2 * y ^ (2 - 1) * 1) y := (hasDerivAt_id y).pow 2
    rw [hd.deriv]
    ring
  have hf1 : iteratedDeriv 1 f 1 = 2 := by
    rw [iteratedDeriv_one, hderiv_f]
    norm_num
  have hf2 : iteratedDeriv 2 f 1 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_f]
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) 1 := (hasDerivAt_id (1 : ℝ)).const_mul 2
    rw [hd.deriv, mul_one]
  have hr2 : iteratedDeriv 2 R 1 = 4 := by
    rw [doubleAngle_iteratedDeriv_two hf₀ hR₁ (hR_cd.of_le (by norm_num))
      (hf_cd.of_le (by norm_num)) heq, hf1]
    simp only [f]
    norm_num
  have hr3 : iteratedDeriv 3 R 1 = 12 := by
    rw [doubleAngle_iteratedDeriv_three hf₀ hR₁ (hR_cd.of_le (by norm_num))
      (hf_cd.of_le (by norm_num)) heq, hf2]
    simp only [f]
    norm_num
  exact ⟨hx₀, hx_ode, hx_double, hR₁, heq, hcoeff, hr2, hr3⟩

end Papers.arxiv_2012_04168

end
