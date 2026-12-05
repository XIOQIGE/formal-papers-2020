module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07960.WeightedSpace
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2009_07960.Defs
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linearised Voltage Mapping Operator

This module formalizes the linearised voltage mapping operator `L` around an `m`-spike travelling
wave `TW_m` (Lemma D.1 and Appendix D, `da-jd-kw-SIREV.tex:2171-2364`, of Avitabile, Davis, and
Wedgwood, `arXiv:2009.07960v2`) on `ExpWeightedMap η (Fin m → ℂ)` and
`ExpWeightedMap η (Fin m → ℝ)`. All results are proved under standard Lean axioms.

## Main declarations

- `psiKernel`, `psiKernel_eq_ibp`, `continuousOn_psiKernel`, `exp_neg_div_mul_abs_psiKernel_le`:
  integral kernel `ψ_{ij}(y)`, integration by parts, continuity, and exponential growth bounds.
- `linearVMFun`, `linearVMOp`, `linearVMOp_complex_smul`, `linearVMFunReal`,
  `realToComplexExpWeighted`, `printedLinearVMFun`: repaired bounded `ℂ`-linear operator `L`
  retaining `exp(T_j - T_i)` inside `∑_j`, its real-valued form, and the printed formula for
  counterexamples.
- `synapticResponse`, `synapticOp_eq_integral_synapticResponse`: causal filtered synaptic response
  and Fubini reformulation of `S`.
- `hasDerivAt_voltageMapping_perturb`, `linearVM_eq_zero_of_perturbed_solutions`,
  `voltageMapping_perturb_isBigO_sq_of_bounded`: Gateaux derivative of `V_m` along `τ + ε φ`,
  vanishing of `L φ` for perturbed `m`-spike families, and `O(ε^2)` bound for bounded `φ`.
-/

public section

namespace Papers.arxiv_2009_07960

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Kernel `ψ_{ij}`, integration by parts, continuity, and bounds -/

private lemma intervalIntegrable_exp_mul_p {w p : ℝ → ℝ} {η a : ℝ} (h : CouplingHyp w p η)
    (ha : 0 ≤ a) : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * p s) volume 0 a := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ha]
  exact Real.continuous_exp.continuousOn.mul (h.p_diff.continuousOn.mono fun _ hs ↦ hs.1)

private lemma intervalIntegrable_exp_mul_deriv_p {w p : ℝ → ℝ} {η a : ℝ} (h : CouplingHyp w p η)
    (ha : 0 ≤ a) : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * deriv p s) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', _, hKp'⟩
  refine (integrableOn_const (C := Real.exp a * Kp') (by simp)).mono'
    (Real.continuous_exp.measurable.mul (measurable_deriv p)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
  exact mul_le_mul (Real.exp_le_exp.mpr hs.2) (hKp' s hs.1) (abs_nonneg _) (Real.exp_pos a).le

private lemma intervalIntegral_exp_mul_le {f : ℝ → ℝ} {K a : ℝ} (ha : 0 ≤ a) (hK0 : 0 ≤ K)
    (h1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp s * f s) volume 0 a)
    (hK : ∀ s ∈ Set.Ioc 0 a, |f s| ≤ K) :
    |∫ s in (0 : ℝ)..a, Real.exp s * f s| ≤ K * Real.exp a := by
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s : ℝ ↦ Real.exp s * f s) (μ := volume) ha
  have hmono : ∫ s in (0 : ℝ)..a, ‖Real.exp s * f s‖ ≤ ∫ s in (0 : ℝ)..a, Real.exp s * K := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp h1.norm)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
        ((Real.continuous_exp.mul continuous_const).intervalIntegrable 0 a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
    exact mul_le_mul_of_nonneg_left (hK s hs) (Real.exp_pos s).le
  have heval : ∫ s in (0 : ℝ)..a, Real.exp s * K = K * (Real.exp a - 1) := by
    rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero, mul_comm]
  rw [Real.norm_eq_abs] at hnorm; linarith [hnorm.trans hmono]

private lemma exp_mul_p_sub_integral_eq {w p : ℝ → ℝ} {η a : ℝ} (h : CouplingHyp w p η)
    (ha : 0 ≤ a) : p 0 + ∫ s in (0 : ℝ)..a, Real.exp s * deriv p s =
      Real.exp a * p a - ∫ s in (0 : ℝ)..a, Real.exp s * p s := by
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp s * p s) (Set.Icc 0 a) :=
    Real.continuous_exp.continuousOn.mul (h.p_diff.continuousOn.mono fun _ hs ↦ hs.1)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      HasDerivAt (fun t : ℝ ↦ Real.exp t * p t) (Real.exp s * p s + Real.exp s * deriv p s) s :=
    fun s hs ↦ (Real.hasDerivAt_exp s).mul
      ((h.p_diff s hs.1.le).differentiableAt (Ici_mem_nhds hs.1)).hasDerivAt
  have h1 := intervalIntegrable_exp_mul_p h ha; have h2 := intervalIntegrable_exp_mul_deriv_p h ha
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcont hderiv (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, Real.exp_zero, one_mul] at hftc; linarith

private lemma continuous_pExt {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Continuous (fun s : ℝ ↦ p (max s 0)) :=
  h.p_diff.continuousOn.comp_continuous (continuous_id.max continuous_const)
    fun s ↦ Set.mem_Ici.mpr (le_max_right s 0)

/-- Linearised synaptic kernel `ψ_{ij}(y) = p(0) + ∫_0^{y/c - (T_j - T_i)} e^s p'(s) ds`. -/
noncomputable def psiKernel {m : ℕ} (p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (i j : Fin m) (y : ℝ) :
    ℝ := p 0 + ∫ s in (0 : ℝ)..(y / c - (T j - T i)), Real.exp s * deriv p s

lemma psiKernel_def {m : ℕ} (p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (i j : Fin m) (y : ℝ) :
    psiKernel p c T i j y = p 0 + ∫ s in (0 : ℝ)..(y / c - (T j - T i)), Real.exp s * deriv p s :=
  by unfold psiKernel; rfl

/-- Integration-by-parts identity for `ψ_{ij}(y)` on `y ≥ c (T_j - T_i)`. -/
lemma psiKernel_eq_ibp {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) (i j : Fin m) {y : ℝ} (hy : c * (T j - T i) ≤ y) :
    psiKernel p c T i j y = Real.exp (y / c - (T j - T i)) * p (y / c - (T j - T i)) -
      ∫ s in (0 : ℝ)..(y / c - (T j - T i)), Real.exp s * p s := by
  rw [psiKernel_def]
  exact exp_mul_p_sub_integral_eq h (by rw [sub_nonneg, le_div_iff₀ hc]; linarith)

/-- Continuity of `ψ_{ij}` on `[c (T_j - T_i), ∞)`. -/
lemma continuousOn_psiKernel {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) (i j : Fin m) :
    ContinuousOn (psiKernel p c T i j) (Set.Ici (c * (T j - T i))) := by
  have hp := continuous_pExt h
  have hg : Continuous (fun a : ℝ ↦
      Real.exp a * p (max a 0) - ∫ s in (0 : ℝ)..a, Real.exp s * p (max s 0)) :=
    (Real.continuous_exp.mul hp).sub (intervalIntegral.continuous_primitive
      (fun a b ↦ (Real.continuous_exp.mul hp).intervalIntegrable a b) 0)
  have hcomp : Continuous (fun y : ℝ ↦ Real.exp (y / c - (T j - T i)) *
      p (max (y / c - (T j - T i)) 0) -
        ∫ s in (0 : ℝ)..(y / c - (T j - T i)), Real.exp s * p (max s 0)) :=
    hg.comp ((continuous_id.div_const c).sub continuous_const)
  refine hcomp.continuousOn.congr fun y hy ↦ ?_
  have ha : 0 ≤ y / c - (T j - T i) := by
    rw [sub_nonneg, le_div_iff₀ hc]; linarith [Set.mem_Ici.mp hy]
  rw [psiKernel_eq_ibp h hc T i j hy]; dsimp only; rw [max_eq_left ha]
  congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ha] at hs; rw [max_eq_left hs.1]

/-- Exponential growth estimate (eq. (D.2)):
`e^{-y/c} |ψ_{ij}(y)| ≤ (K_p + K_{p'}) e^{-(T_j - T_i)}` for `y ≥ c (T_j - T_i)`. -/
lemma exp_neg_div_mul_abs_psiKernel_le {m : ℕ} {w p : ℝ → ℝ} {η Kp Kp' c : ℝ}
    (h : CouplingHyp w p η) (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) (hKp'0 : 0 ≤ Kp')
    (hKp' : ∀ t > 0, |deriv p t| ≤ Kp') (hc : 0 < c) (T : Fin m → ℝ) (i j : Fin m) {y : ℝ}
    (hy : c * (T j - T i) ≤ y) :
    Real.exp (-(y / c)) * |psiKernel p c T i j y| ≤ (Kp + Kp') * Real.exp (-(T j - T i)) := by
  set a : ℝ := y / c - (T j - T i); have ha : 0 ≤ a := by rw [sub_nonneg, le_div_iff₀ hc]; linarith
  have habs : |psiKernel p c T i j y| ≤ Kp + Kp' * Real.exp a := by
    rw [psiKernel_def]
    linarith [abs_add_le (p 0) (∫ s in (0 : ℝ)..a, Real.exp s * deriv p s), hKp 0 le_rfl,
      intervalIntegral_exp_mul_le ha hKp'0 (intervalIntegrable_exp_mul_deriv_p h ha)
        fun s hs ↦ hKp' s hs.1]
  have hsp : Real.exp (-(y / c)) = Real.exp (-a) * Real.exp (-(T j - T i)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  have hle1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcan : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep := mul_le_mul_of_nonneg_left habs (Real.exp_pos (-(y / c))).le
  rw [hsp, show Real.exp (-a) * Real.exp (-(T j - T i)) * (Kp + Kp' * Real.exp a) =
      (Kp * Real.exp (-a) + Kp') * Real.exp (-(T j - T i)) by
    linear_combination Kp' * Real.exp (-(T j - T i)) * hcan, ← hsp] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)

/-- Factor-cancelled kernel bound `e^{T_j - T_i} e^{-y/c} |ψ_{ij}(y)| ≤ K_p + K_{p'}`. -/
lemma exp_sub_mul_exp_neg_div_mul_abs_psiKernel_le {m : ℕ} {w p : ℝ → ℝ} {η Kp Kp' c : ℝ}
    (h : CouplingHyp w p η) (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) (hKp'0 : 0 ≤ Kp')
    (hKp' : ∀ t > 0, |deriv p t| ≤ Kp') (hc : 0 < c) (T : Fin m → ℝ) (i j : Fin m) {y : ℝ}
    (hy : c * (T j - T i) ≤ y) :
    Real.exp (T j - T i) * Real.exp (-(y / c)) * |psiKernel p c T i j y| ≤ Kp + Kp' := by
  have h1 := mul_le_mul_of_nonneg_left
    (exp_neg_div_mul_abs_psiKernel_le h hKp0 hKp hKp'0 hKp' hc T i j hy)
    (Real.exp_pos (T j - T i)).le
  have hcan : Real.exp (T j - T i) * Real.exp (-(T j - T i)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [show Real.exp (T j - T i) * ((Kp + Kp') * Real.exp (-(T j - T i))) = Kp + Kp' by
    linear_combination (Kp + Kp') * hcan]

/-- Uniform bound on `e^{-y/c} |ψ_{ij}(y)|` over all `(i, j, y)` with `y ≥ c (T_j - T_i)`. -/
lemma exists_psiKernel_uniform_bound {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η)
    (hc : 0 < c) (T : Fin m → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j : Fin m, ∀ y : ℝ, c * (T j - T i) ≤ y →
      Real.exp (-(y / c)) * |psiKernel p c T i j y| ≤ K := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', hKp'0, hKp'⟩
  let M : ℝ := ∑ i' : Fin m, ∑ j' : Fin m, Real.exp (-(T j' - T i'))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  refine ⟨2 * max Kp Kp' * M, by positivity, fun i j y hy ↦ ?_⟩
  have hle_M : Real.exp (-(T j - T i)) ≤ M :=
    (Finset.single_le_sum (f := fun j' ↦ Real.exp (-(T j' - T i)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, Real.exp (-(T j' - T i')))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
  exact (exp_neg_div_mul_abs_psiKernel_le h hKp0 hKp hKp'0 hKp' hc T i j hy).trans
    (mul_le_mul (by linarith [le_max_left Kp Kp', le_max_right Kp Kp']) hle_M
      (Real.exp_pos _).le (by positivity))

/-! ### Repaired linearised voltage mapping operator `L` (Lemma D.1 Part 1) -/

/-- Repaired pointwise formula for the linearised voltage mapping operator `L`, retaining the
factor `exp(T_j - T_i)` inside `∑_j`. -/
noncomputable def linearVMFun {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℂ) (x : ℝ) (i : Fin m) : ℂ :=
  ∑ j : Fin m, (Real.exp (T j - T i) : ℂ) * ((if j < i then φ x i - φ x j else 0) +
    ∫ y in Set.Ioi (c * (T j - T i)),
      ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j))

lemma linearVMFun_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℂ) (x : ℝ) (i : Fin m) :
    linearVMFun w p c T φ x i = ∑ j : Fin m, (Real.exp (T j - T i) : ℂ) *
      ((if j < i then φ x i - φ x j else 0) + ∫ y in Set.Ioi (c * (T j - T i)),
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
          (φ x i - φ (x - y) j)) := by unfold linearVMFun; rfl

/-- Printed formula for `L` from Lemma D.1 (omitting `exp(T_j - T_i)` inside `∑_j`),
retained for statement-discrepancy counterexamples. -/
noncomputable def printedLinearVMFun {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℂ) (x : ℝ) (i : Fin m) : ℂ :=
  ∑ j : Fin m, ((if j < i then φ x i - φ x j else 0) + ∫ y in Set.Ioi (c * (T j - T i)),
    ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j))

lemma printedLinearVMFun_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℂ) (x : ℝ) (i : Fin m) :
    printedLinearVMFun w p c T φ x i = ∑ j : Fin m, ((if j < i then φ x i - φ x j else 0) +
      ∫ y in Set.Ioi (c * (T j - T i)),
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
          (φ x i - φ (x - y) j)) := by unfold printedLinearVMFun; rfl

/-- Real-valued form of the repaired linearised voltage mapping operator `L`. -/
noncomputable def linearVMFunReal {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, Real.exp (T j - T i) * ((if j < i then φ x i - φ x j else 0) +
    ∫ y in Set.Ioi (c * (T j - T i)),
      Real.exp (-(y / c)) * w y * psiKernel p c T i j y * (φ x i - φ (x - y) j))

lemma linearVMFunReal_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i : Fin m) :
    linearVMFunReal w p c T φ x i = ∑ j : Fin m, Real.exp (T j - T i) *
      ((if j < i then φ x i - φ x j else 0) + ∫ y in Set.Ioi (c * (T j - T i)),
        Real.exp (-(y / c)) * w y * psiKernel p c T i j y * (φ x i - φ (x - y) j)) := by
  unfold linearVMFunReal; rfl

/-- Compatibility between `linearVMFun` and `linearVMFunReal` on real-valued perturbations. -/
lemma linearVMFun_ofReal {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i : Fin m) :
    linearVMFun w p c T (fun y j ↦ (φ y j : ℂ)) x i = (linearVMFunReal w p c T φ x i : ℂ) := by
  rw [linearVMFun_def, linearVMFunReal_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_add]; congr 1; congr 1
  · split_ifs <;> simp
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      show ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
          ((φ x i : ℂ) - (φ (x - y) j : ℂ)) =
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y *
          (φ x i - φ (x - y) j) : ℝ) : ℂ) by simp)]; exact integral_ofReal

/-- Canonical isometric embedding `C_η(ℝ, ℝ^m) → C_η(ℝ, ℂ^m)` by coordinatewise coercion. -/
noncomputable def realToComplexExpWeighted {m : ℕ} {η : ℝ}
    (φ : ExpWeightedMap η (Fin m → ℝ)) : ExpWeightedMap η (Fin m → ℂ) :=
  ExpWeightedMap.mkOfBound (fun x j ↦ (φ x j : ℂ))
    (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (map_continuous φ))) ‖φ‖
    (fun x ↦ (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg (φ x))).mpr
      fun j ↦ by simpa [Complex.norm_real] using norm_le_pi_norm (φ x) j)
      (Real.exp_pos _).le).trans (φ.exp_neg_mul_norm_apply_le x))

@[simp]
lemma realToComplexExpWeighted_apply {m : ℕ} {η : ℝ}
    (φ : ExpWeightedMap η (Fin m → ℝ)) (x : ℝ) (j : Fin m) :
    realToComplexExpWeighted φ x j = (φ x j : ℂ) := by
  unfold realToComplexExpWeighted; rw [ExpWeightedMap.mkOfBound_apply]

lemma norm_realToComplexExpWeighted {m : ℕ} {η : ℝ}
    (φ : ExpWeightedMap η (Fin m → ℝ)) : ‖realToComplexExpWeighted φ‖ = ‖φ‖ := by
  refine le_antisymm (ExpWeightedMap.norm_le.mpr fun x ↦ ?_)
    (ExpWeightedMap.norm_le.mpr fun x ↦ ?_)
  · exact (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [realToComplexExpWeighted_apply, Complex.norm_real] using norm_le_pi_norm (φ x) j)
      (Real.exp_pos _).le).trans (φ.exp_neg_mul_norm_apply_le x)
  · exact (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [realToComplexExpWeighted_apply, Complex.norm_real] using
        norm_le_pi_norm (realToComplexExpWeighted φ x) j)
      (Real.exp_pos _).le).trans ((realToComplexExpWeighted φ).exp_neg_mul_norm_apply_le x)

private lemma linearVM_integrand_norm_le {m : ℕ} {w p : ℝ → ℝ} {η Kp Kp' c : ℝ}
    (h : CouplingHyp w p η) (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) (hKp'0 : 0 ≤ Kp')
    (hKp' : ∀ t > 0, |deriv p t| ≤ Kp') (hc : 0 < c) (T : Fin m → ℝ)
    (φ : ExpWeightedMap η (Fin m → ℂ)) {x y : ℝ} (i j : Fin m)
    (hy : c * (T j - T i) ≤ y) :
    ‖((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j)‖ ≤
      ((Kp + Kp') * Real.exp (-(T j - T i)) * Real.exp (η * |x|) * ‖φ‖) *
        (|w y| + Real.exp (η * |y|) * |w y|) := by
  have hpsi := exp_neg_div_mul_abs_psiKernel_le h hKp0 hKp hKp'0 hKp' hc T i j hy
  have h1 := (norm_le_pi_norm (φ x) i).trans (φ.norm_apply_le_exp_mul_norm x)
  have hexp : Real.exp (η * |x - y|) ≤ Real.exp (η * |x|) * Real.exp (η * |y|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [abs_sub x y, h.eta_pos])
  have h2 := ((norm_le_pi_norm (φ (x - y)) j).trans
    (φ.norm_apply_le_exp_mul_norm (x - y))).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg φ))
  have hφ : ‖φ x i - φ (x - y) j‖ ≤ Real.exp (η * |x|) * ‖φ‖ * (1 + Real.exp (η * |y|)) := by
    linarith [norm_sub_le (φ x i) (φ (x - y) j)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right hpsi (abs_nonneg (w y))) hφ
    (norm_nonneg _) (by positivity)
  linarith [show Real.exp (-(y / c)) * |w y| * |psiKernel p c T i j y| * ‖φ x i - φ (x - y) j‖ =
      (Real.exp (-(y / c)) * |psiKernel p c T i j y|) * |w y| * ‖φ x i - φ (x - y) j‖ by ring,
    show ((Kp + Kp') * Real.exp (-(T j - T i))) * |w y| *
        (Real.exp (η * |x|) * ‖φ‖ * (1 + Real.exp (η * |y|))) =
      ((Kp + Kp') * Real.exp (-(T j - T i)) * Real.exp (η * |x|) * ‖φ‖) *
        (|w y| + Real.exp (η * |y|) * |w y|) by ring]

/-- Integrability of each integral summand in `linearVMFun` for `φ ∈ C_η(ℝ, ℂ^m)`. -/
lemma integrableOn_linearVM_integrand {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η)
    (hc : 0 < c) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ))
    (x : ℝ) (i j : Fin m) :
    IntegrableOn (fun y : ℝ ↦ ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
      (φ x i - φ (x - y) j)) (Set.Ioi (c * (T j - T i))) volume := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', hKp'0, hKp'⟩
  set C : ℝ := (Kp + Kp') * Real.exp (-(T j - T i)) * Real.exp (η * |x|) * ‖φ‖
  refine ((h.w_abs_integrable.add h.exp_abs_mul_abs_w_integrable).const_mul C).integrableOn.mono'
    ?_ ?_
  · have hreal : ContinuousOn (fun y : ℝ ↦ Real.exp (-(y / c)) * w y * psiKernel p c T i j y)
        (Set.Ioi (c * (T j - T i))) :=
      (((continuous_id.div_const c).neg.rexp).mul h.w_cont).continuousOn.mul
        ((continuousOn_psiKernel h hc T i j).mono Set.Ioi_subset_Ici_self)
    exact ((Complex.continuous_ofReal.comp_continuousOn hreal).mul
      (continuous_const.sub (((continuous_apply j).comp (map_continuous φ)).comp
        (continuous_const.sub continuous_id))).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact linearVM_integrand_norm_le h hKp0 hKp hKp'0 hKp' hc T φ i j (Set.mem_Ioi.mp hy).le

private lemma continuous_sum_fin {m : ℕ} {F : Fin m → ℝ → ℂ} (hF : ∀ j, Continuous (F j)) :
    Continuous (fun x : ℝ ↦ ∑ j : Fin m, F j x) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simpa using continuous_const)
    fun j s hjs hs ↦ ?_
  rw [show (fun x : ℝ ↦ ∑ k ∈ insert j s, F k x) = F j + fun x ↦ ∑ k ∈ s, F k x from
    funext fun x ↦ Finset.sum_insert hjs]; exact (hF j).add hs

/-- Continuity of `x ↦ linearVMFun w p c T φ x` for `φ ∈ C_η(ℝ, ℂ^m)`. -/
lemma continuous_linearVMFun {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) :
    Continuous (linearVMFun w p c T φ) := by
  refine continuous_pi fun i ↦ ?_
  rw [show (fun x : ℝ ↦ linearVMFun w p c T φ x i) = fun x : ℝ ↦ ∑ j : Fin m,
      (Real.exp (T j - T i) : ℂ) * ((if j < i then φ x i - φ x j else 0) +
        ∫ y in Set.Ioi (c * (T j - T i)),
          ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j))
    from funext fun x ↦ linearVMFun_def w p c T φ x i]
  refine continuous_sum_fin fun j ↦ continuous_const.mul (Continuous.add ?_ ?_)
  · by_cases hji : j < i
    · simp only [hji, ↓reduceIte]; exact ((continuous_apply i).comp (map_continuous φ)).sub
        ((continuous_apply j).comp (map_continuous φ))
    · simp only [hji, ↓reduceIte]; exact continuous_const
  · rw [continuous_iff_continuousAt]; intro x₀
    rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
    rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', hKp'0, hKp'⟩
    set C : ℝ := (Kp + Kp') * Real.exp (-(T j - T i)) * Real.exp (η * (|x₀| + 1)) * ‖φ‖
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun y : ℝ ↦ C * (|w y| + Real.exp (η * |y|) * |w y|))
      (Filter.Eventually.of_forall fun x ↦
        (integrableOn_linearVM_integrand h hc T φ x i j).aestronglyMeasurable) ?_
      ((h.w_abs_integrable.add h.exp_abs_mul_abs_w_integrable).const_mul C).integrableOn
      (Filter.Eventually.of_forall fun y ↦ (continuous_const.mul
        (((continuous_apply i).comp (map_continuous φ)).sub
          (((continuous_apply j).comp (map_continuous φ)).comp
            (continuous_id.sub continuous_const)))).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hx_le : |x| ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x x₀]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hexp : Real.exp (η * |x|) ≤ Real.exp (η * (|x₀| + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [h.eta_pos])
    exact (linearVM_integrand_norm_le h hKp0 hKp hKp'0 hKp' hc T φ (x := x) i j
      (Set.mem_Ioi.mp hy).le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
        (norm_nonneg φ)) (by positivity))

/-- Weighted operator bound (Lemma D.1 Part 1): there exists `κ > 0` such that
`e^{-η |x|} ‖(L φ)(x)‖ ≤ κ ‖φ‖` for all `φ ∈ C_η(ℝ, ℂ^m)` and `x ∈ ℝ`. -/
lemma exists_linearVMFun_bound {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ φ : ExpWeightedMap η (Fin m → ℂ), ∀ x : ℝ,
      Real.exp (-η * |x|) * ‖linearVMFun w p c T φ x‖ ≤ κ * ‖φ‖ := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', hKp'0, hKp'⟩
  let E : ℝ := ∑ i' : Fin m, ∑ j' : Fin m, Real.exp (T j' - T i')
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  set κ : ℝ := 1 + 2 * E + 3 * (m : ℝ) * (Kp + Kp') * weightedL1Norm η w
  have hw0 := weightedL1Norm_nonneg η w; refine ⟨κ, by positivity, fun φ x ↦ ?_⟩
  have hpi : ‖linearVMFun w p c T φ x‖ ≤ Real.exp (η * |x|) * (κ * ‖φ‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_; rw [linearVMFun_def]
    have hsum_i : (∑ j : Fin m, Real.exp (T j - T i)) ≤ E :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, Real.exp (T j' - T i'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    have hw3 : ∫ y : ℝ, (|w y| + Real.exp (η * |y|) * |w y|) ≤ 3 * weightedL1Norm η w := by
      rw [integral_add h.w_abs_integrable h.exp_abs_mul_abs_w_integrable]
      linarith [h.integral_abs_w_le_weightedL1Norm, h.integral_exp_abs_mul_abs_w_le]
    have hterm : ∀ j : Fin m, ‖(Real.exp (T j - T i) : ℂ) * ((if j < i then φ x i - φ x j else 0) +
        ∫ y in Set.Ioi (c * (T j - T i)),
          ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j))‖ ≤
        Real.exp (η * |x|) * ‖φ‖ *
          (2 * Real.exp (T j - T i) + 3 * (Kp + Kp') * weightedL1Norm η w) := fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hfirst : ‖if j < i then φ x i - φ x j else 0‖ ≤ 2 * Real.exp (η * |x|) * ‖φ‖ := by
        split_ifs
        · linarith [norm_sub_le (φ x i) (φ x j),
            (norm_le_pi_norm (φ x) i).trans (φ.norm_apply_le_exp_mul_norm x),
            (norm_le_pi_norm (φ x) j).trans (φ.norm_apply_le_exp_mul_norm x)]
        · simp only [norm_zero]; positivity
      set D : ℝ := (Kp + Kp') * Real.exp (-(T j - T i)) * Real.exp (η * |x|) * ‖φ‖
      have hdom : Integrable (fun y : ℝ ↦ D * (|w y| + Real.exp (η * |y|) * |w y|)) volume :=
        (h.w_abs_integrable.add h.exp_abs_mul_abs_w_integrable).const_mul D
      have hint_le : ‖∫ y in Set.Ioi (c * (T j - T i)),
          ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j)‖ ≤
          D * (3 * weightedL1Norm η w) := by
        have h1 := ((norm_integral_le_integral_norm _).trans (integral_mono_ae
          (integrableOn_linearVM_integrand h hc T φ x i j).norm hdom.integrableOn
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
              exact linearVM_integrand_norm_le h hKp0 hKp hKp'0 hKp' hc T φ i j
                (Set.mem_Ioi.mp hy).le))).trans
          (setIntegral_le_integral hdom (Filter.Eventually.of_forall fun _ ↦ by positivity))
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hw3 (by positivity))
      have hcan : Real.exp (T j - T i) * Real.exp (-(T j - T i)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (T j - T i)).le
      have hrw : Real.exp (T j - T i) * (D * (3 * weightedL1Norm η w)) =
          3 * (Kp + Kp') * weightedL1Norm η w * Real.exp (η * |x|) * ‖φ‖ := by
        dsimp only [D]
        linear_combination (3 * (Kp + Kp') * weightedL1Norm η w * Real.exp (η * |x|) * ‖φ‖) * hcan
      linarith [mul_le_mul_of_nonneg_left (norm_add_le (if j < i then φ x i - φ x j else 0)
        (∫ y in Set.Ioi (c * (T j - T i)),
          ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j)))
        (Real.exp_pos (T j - T i)).le,
        mul_le_mul_of_nonneg_left hfirst (Real.exp_pos (T j - T i)).le]
    have hsum_le := (norm_sum_le (Finset.univ : Finset (Fin m)) _).trans
      (Finset.sum_le_sum fun j _ ↦ hterm j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith [mul_le_mul_of_nonneg_left (show 2 * (∑ j : Fin m, Real.exp (T j - T i)) +
      (m : ℝ) * (3 * (Kp + Kp') * weightedL1Norm η w) ≤ κ by dsimp only [κ]; linarith)
      (by positivity : 0 ≤ Real.exp (η * |x|) * ‖φ‖)]
  have hcan : Real.exp (-η * |x|) * Real.exp (η * |x|) = 1 := by
    rw [← Real.exp_add, show -η * |x| + η * |x| = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hpi (Real.exp_pos (-η * |x|)).le
  linarith [show Real.exp (-η * |x|) * (Real.exp (η * |x|) * (κ * ‖φ‖)) = κ * ‖φ‖ by
    linear_combination (κ * ‖φ‖) * hcan]

/-- Complex homogeneity of `linearVMFun`. -/
lemma linearVMOp_complex_smul {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (a : ℂ) (φ : ℝ → Fin m → ℂ) (x : ℝ) (i : Fin m) :
    linearVMFun w p c T (fun y ↦ a • φ y) x i = a * linearVMFun w p c T φ x i := by
  rw [linearVMFun_def, linearVMFun_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (if j < i then (a • φ x) i - (a • φ x) j else 0) =
      a * (if j < i then φ x i - φ x j else 0) := by
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, mul_sub]
  have h2 : (∫ y in Set.Ioi (c * (T j - T i)),
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
          ((a • φ x) i - (a • φ (x - y)) j)) =
      a * ∫ y in Set.Ioi (c * (T j - T i)),
        ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [h1, h2]; ring

/-- Bounded `ℂ`-linear operator `L : C_η(ℝ, ℂ^m) →L[ℂ] C_η(ℝ, ℂ^m)` (Lemma D.1 Part 1). -/
noncomputable def linearVMOp {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) :
    ExpWeightedMap η (Fin m → ℂ) →L[ℂ] ExpWeightedMap η (Fin m → ℂ) :=
  let hbdd := exists_linearVMFun_bound h hc T
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ExpWeightedMap.mkOfBound (linearVMFun w p c T φ)
        (continuous_linearVMFun h hc T φ) (hbdd.choose * ‖φ‖) (hbdd.choose_spec.2 φ)
      map_add' := fun φ ψ ↦ by
        ext x i; rw [ExpWeightedMap.add_apply, Pi.add_apply,
          ExpWeightedMap.mkOfBound_apply, ExpWeightedMap.mkOfBound_apply,
          ExpWeightedMap.mkOfBound_apply, linearVMFun_def, linearVMFun_def,
          linearVMFun_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hint : (∫ y in Set.Ioi (c * (T j - T i)),
            ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
              ((φ + ψ) x i - (φ + ψ) (x - y) j)) =
          (∫ y in Set.Ioi (c * (T j - T i)),
            ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) * (φ x i - φ (x - y) j)) +
          ∫ y in Set.Ioi (c * (T j - T i)),
            ((Real.exp (-(y / c)) * w y * psiKernel p c T i j y : ℝ) : ℂ) *
              (ψ x i - ψ (x - y) j) := by
          rw [← integral_add (integrableOn_linearVM_integrand h hc T φ x i j)
            (integrableOn_linearVM_integrand h hc T ψ x i j)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; simp only [ExpWeightedMap.add_apply, Pi.add_apply]; ring)
        rw [hint]; split_ifs
        · simp only [ExpWeightedMap.add_apply, Pi.add_apply]; ring
        · ring
      map_smul' := fun r φ ↦ by
        ext x i
        simp only [RingHom.id_apply, ExpWeightedMap.smul_apply, Pi.smul_apply,
          ExpWeightedMap.mkOfBound_apply, smul_eq_mul]
        exact linearVMOp_complex_smul w p c T r φ x i }
    hbdd.choose (fun φ ↦ by
      simpa using ExpWeightedMap.norm_mkOfBound_le (linearVMFun w p c T φ)
        (continuous_linearVMFun h hc T φ) (hbdd.choose * ‖φ‖) (hbdd.choose_spec.2 φ))

@[simp]
lemma linearVMOp_apply {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℂ)) (x : ℝ) (i : Fin m) :
    linearVMOp h hc T φ x i = linearVMFun w p c T φ x i := by
  unfold linearVMOp; simp [LinearMap.mkContinuous_apply, ExpWeightedMap.mkOfBound_apply]

/-! ### Causal synaptic response and linearisation of `V_m` (Lemma D.1 Part 2) -/

/-- Causal exponentially filtered synaptic response `g(a) = ∫_{-∞}^0 e^z α(z + a) dz`. -/
noncomputable def synapticResponse (p : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ z in Set.Iic (0 : ℝ), Real.exp z * alpha p (z + a)

lemma synapticResponse_def (p : ℝ → ℝ) (a : ℝ) :
    synapticResponse p a = ∫ z in Set.Iic (0 : ℝ), Real.exp z * alpha p (z + a) := by
  unfold synapticResponse; rfl

lemma synapticResponse_of_nonpos (p : ℝ → ℝ) {a : ℝ} (ha : a ≤ 0) : synapticResponse p a = 0 := by
  rw [synapticResponse_def, setIntegral_congr_fun measurableSet_Iic fun z hz ↦
    show Real.exp z * alpha p (z + a) = (0 : ℝ) by
      rw [alpha_of_nonpos p (by linarith [Set.mem_Iic.mp hz]), mul_zero], integral_zero]

lemma synapticResponse_of_nonneg (p : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    synapticResponse p a = Real.exp (-a) * ∫ s in (0 : ℝ)..a, Real.exp s * p s := by
  rw [synapticResponse_def, ← integral_indicator measurableSet_Iic]
  have hind : Set.indicator (Set.Iic (0 : ℝ)) (fun z : ℝ ↦ Real.exp z * alpha p (z + a)) =
      Set.indicator (Set.Ioc (-a) (0 : ℝ)) (fun z : ℝ ↦ Real.exp z * p (z + a)) := by
    ext z; by_cases hz0 : z ≤ 0 <;> by_cases hza : -a < z
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hz0),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hza, hz0⟩), alpha_of_pos p (by linarith)]
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hz0),
        Set.indicator_of_notMem (fun hm ↦ hza (Set.mem_Ioc.mp hm).1),
        alpha_of_nonpos p (by linarith), mul_zero]
    · rw [Set.indicator_of_notMem (fun hm ↦ hz0 (Set.mem_Iic.mp hm)),
        Set.indicator_of_notMem (fun hm ↦ hz0 (Set.mem_Ioc.mp hm).2)]
    · rw [Set.indicator_of_notMem (fun hm ↦ hz0 (Set.mem_Iic.mp hm)),
        Set.indicator_of_notMem (fun hm ↦ hz0 (Set.mem_Ioc.mp hm).2)]
  rw [hind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_congr (g := fun z ↦ Real.exp (-a) * (Real.exp (z + a) * p (z + a)))
      (fun z _ ↦ by dsimp only; rw [← mul_assoc, ← Real.exp_add]; ring_nf),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ Real.exp s * p s) a]; simp

lemma synapticResponse_of_pos (p : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    synapticResponse p a = Real.exp (-a) * ∫ s in (0 : ℝ)..a, Real.exp s * p s :=
  synapticResponse_of_nonneg p ha.le

lemma abs_synapticResponse_le {w p : ℝ → ℝ} {η Kp : ℝ} (h : CouplingHyp w p η)
    (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) (a : ℝ) : |synapticResponse p a| ≤ Kp := by
  by_cases ha : 0 ≤ a
  · rw [synapticResponse_of_nonneg p ha, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle := intervalIntegral_exp_mul_le ha hKp0 (intervalIntegrable_exp_mul_p h ha)
      fun s hs ↦ hKp s hs.1.le
    have hcan : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-a)).le
    linarith [show Real.exp (-a) * (Kp * Real.exp a) = Kp by linear_combination Kp * hcan]
  · rw [synapticResponse_of_nonpos p (le_of_not_ge ha), abs_zero]; exact hKp0

lemma continuous_synapticResponse {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Continuous (synapticResponse p) := by
  have hp := continuous_pExt h
  let G : ℝ → ℝ := fun a ↦ Real.exp (-a) * ∫ s in (0 : ℝ)..a, Real.exp s * p (max s 0)
  have hG : Continuous G := (continuous_neg.rexp).mul (intervalIntegral.continuous_primitive
    (fun a b ↦ (Real.continuous_exp.mul hp).intervalIntegrable a b) 0)
  rw [show synapticResponse p = fun a : ℝ ↦ if a ≤ 0 then 0 else G a by
    ext a; split_ifs with ha
    · exact synapticResponse_of_nonpos p ha
    · have ha0 := (not_le.mp ha).le; rw [synapticResponse_of_nonneg p ha0]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ha0] at hs; simp [max_eq_left hs.1]]
  exact Continuous.if_le continuous_const hG continuous_id continuous_const fun a ha ↦ by
    dsimp only [G]; simp [ha]

lemma hasDerivAt_synapticResponse_of_neg (p : ℝ → ℝ) {a : ℝ} (ha : a < 0) :
    HasDerivAt (synapticResponse p) 0 a :=
  (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds ha] with t ht
    exact synapticResponse_of_nonpos p (Set.mem_Iio.mp ht).le

lemma hasDerivAt_synapticResponse_of_pos_eq_sub {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {a : ℝ} (ha : 0 < a) : HasDerivAt (synapticResponse p) (p a - synapticResponse p a) a := by
  have hp := continuous_pExt h
  have hG := intervalIntegral.integral_hasDerivAt_right
    ((Real.continuous_exp.mul hp).intervalIntegrable 0 a)
    ((Real.continuous_exp.mul hp).stronglyMeasurable.stronglyMeasurableAtFilter)
    (Real.continuous_exp.mul hp).continuousAt
  have hprod := (by simpa using (hasDerivAt_neg a).exp :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-a)) a).mul hG
  have hev : synapticResponse p =ᶠ[𝓝 a]
      fun t : ℝ ↦ Real.exp (-t) * ∫ s in (0 : ℝ)..t, Real.exp s * p (max s 0) := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    have ht0 := (Set.mem_Ioi.mp ht).le; rw [synapticResponse_of_nonneg p ht0]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht0] at hs; simp [max_eq_left hs.1]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hint_eq : ∫ s in (0 : ℝ)..a, Real.exp s * p (max s 0) =
      ∫ s in (0 : ℝ)..a, Real.exp s * p s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ha.le] at hs; simp [max_eq_left hs.1]
  have hcan : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [Pi.mul_apply]; rw [synapticResponse_of_pos p ha, hint_eq, max_eq_left ha.le]
  linear_combination p a * hcan

lemma hasDerivAt_synapticResponse_of_pos {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {a : ℝ} (ha : 0 < a) : HasDerivAt (synapticResponse p)
      (Real.exp (-a) * (p 0 + ∫ s in (0 : ℝ)..a, Real.exp s * deriv p s)) a := by
  refine (hasDerivAt_synapticResponse_of_pos_eq_sub h ha).congr_deriv ?_
  rw [exp_mul_p_sub_integral_eq h ha.le, synapticResponse_of_pos p ha]
  have hcan : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -p a * hcan

/-- Global `2 K_p`-Lipschitz bound on `synapticResponse p`. -/
lemma lipschitzWith_synapticResponse {w p : ℝ → ℝ} {η Kp : ℝ} (h : CouplingHyp w p η)
    (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) :
    LipschitzWith (Real.toNNReal (2 * Kp)) (synapticResponse p) := by
  have hle_pos : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |synapticResponse p b - synapticResponse p a| ≤ 2 * Kp * (b - a) := fun {a b} ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · simp
    rcases exists_hasDerivAt_eq_slope (synapticResponse p) (fun t ↦ p t - synapticResponse p t)
      hlt (continuous_synapticResponse h).continuousOn
      (fun t ht ↦ hasDerivAt_synapticResponse_of_pos_eq_sub h (lt_of_le_of_lt ha ht.1))
      with ⟨ξ, hξ, hslope⟩
    rw [show synapticResponse p b - synapticResponse p a =
        (p ξ - synapticResponse p ξ) * (b - a) by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
      abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hlt).le
    linarith [abs_sub (p ξ) (synapticResponse p ξ), hKp ξ (lt_of_le_of_lt ha hξ.1).le,
      abs_synapticResponse_le h hKp0 hKp ξ]
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  suffices hord : ∀ u v : ℝ, u ≤ v →
      |synapticResponse p v - synapticResponse p u| ≤ 2 * Kp * (v - u) by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm (synapticResponse p a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hord a b hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hord b a hba
  intro u v huv; by_cases hv : v ≤ 0
  · rw [synapticResponse_of_nonpos p hv, synapticResponse_of_nonpos p (huv.trans hv)]; simp
    nlinarith
  · push Not at hv; by_cases hu : 0 ≤ u
    · exact hle_pos hu huv
    · push Not at hu
      rw [synapticResponse_of_nonpos p hu.le, ← synapticResponse_of_nonpos p (le_rfl : (0 : ℝ) ≤ 0)]
      nlinarith [hle_pos le_rfl hv.le]

/-- On `(0, ∞)`, `deriv (synapticResponse p)` is `(K_{p'} + 2 K_p)`-Lipschitz. -/
lemma lipschitzOnWith_deriv_synapticResponse {w p : ℝ → ℝ} {η Kp Kp' : ℝ}
    (h : CouplingHyp w p η) (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp)
    (hKp'0 : 0 ≤ Kp') (hKp' : ∀ t > 0, |deriv p t| ≤ Kp') :
    LipschitzOnWith (Real.toNNReal (Kp' + 2 * Kp))
      (deriv (synapticResponse p)) (Set.Ioi (0 : ℝ)) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_synapticResponse_of_pos_eq_sub h ha).deriv,
    (hasDerivAt_synapticResponse_of_pos_eq_sub h hb).deriv]
  have hp_lip : |p a - p b| ≤ Kp' * |a - b| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := p) (f' := deriv p) (C := Kp')
      (fun t ht ↦ ((h.p_diff t (Set.mem_Ioi.mp ht).le).differentiableAt
        (Ici_mem_nhds (Set.mem_Ioi.mp ht))).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hKp' t ht) (convex_Ioi (0 : ℝ)) hb ha
  have hglip := (lipschitzWith_synapticResponse h hKp0 hKp).dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hglip
  linarith [show |(p a - synapticResponse p a) - (p b - synapticResponse p b)| ≤
      |p a - p b| + |synapticResponse p a - synapticResponse p b| by
    simpa [sub_sub_sub_comm] using
      abs_sub (p a - p b) (synapticResponse p a - synapticResponse p b)]

/-- Fubini reformulation of `(S u)(x, t) = ∫ y, w(x - y) g(t - u(y)) dy`. -/
lemma synapticOp_eq_integral_synapticResponse {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) (x t : ℝ) :
    synapticOp w p u (x, t) = ∫ y : ℝ, w (x - y) * synapticResponse p (t - u y) := by
  rw [synapticOp_def]
  have hshift : (∫ z in Set.Iic t, ∫ y : ℝ, Real.exp (z - t) * w (x - y) * alpha p (z - u y)) =
      ∫ z in Set.Iic (0 : ℝ), ∫ y : ℝ, Real.exp z * w (x - y) * alpha p (z + (t - u y)) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_add_right_eq_self _ t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
    by_cases hz : z ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith : z + t ≤ t)),
        Set.indicator_of_mem (Set.mem_Iic.mpr hz)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [show z + t - t = z by ring, show z + t - u y = z + (t - u y) by ring])
    · rw [Set.indicator_of_notMem (fun hm ↦ hz (by linarith [Set.mem_Iic.mp hm])),
        Set.indicator_of_notMem (fun hm ↦ hz (Set.mem_Iic.mp hm))]
  rw [hshift]; rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  have hz_int : Integrable (fun z : ℝ ↦ Kp * Real.exp z) (volume.restrict (Set.Iic (0 : ℝ))) := by
    simpa using (integrableOn_exp_mul_Iic zero_lt_one 0).const_mul Kp
  have hprod_int : Integrable
      (Function.uncurry fun z y : ℝ ↦ Real.exp z * w (x - y) * alpha p (z + (t - u y)))
      ((volume.restrict (Set.Iic (0 : ℝ))).prod volume) := by
    refine (hz_int.mul_prod (h.w_abs_integrable.comp_sub_left x)).mono'
      ((((Real.continuous_exp.comp continuous_fst).mul
        (h.w_cont.comp (continuous_const.sub continuous_snd))).measurable.mul
        (h.measurable_alpha.comp (continuous_fst.add
          (continuous_const.sub (hu.comp continuous_snd))).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos q.1)]
    nlinarith [abs_alpha_le hKp0 hKp (q.1 + (t - u q.2)),
      mul_nonneg (Real.exp_pos q.1).le (abs_nonneg (w (x - q.2)))]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [synapticResponse_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun z _ ↦ by ring

private lemma synapticOp_twPerturb_eq {m : ℕ} {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (c : ℝ) (T : Fin m → ℝ) (φ : ExpWeightedMap η (Fin m → ℝ)) (x : ℝ) (i j : Fin m)
    (ε : ℝ) :
    synapticOp w p (fun y ↦ twFiringFun c T y j + ε * φ y j) (x, twFiringFun c T x i + ε * φ x i) =
      ∫ y : ℝ, w (x - y) *
        synapticResponse p (((x - y) / c - (T j - T i)) + ε * (φ x i - φ y j)) := by
  have hu : Continuous (fun y : ℝ ↦ twFiringFun c T y j + ε * φ y j) :=
    ((continuous_apply j).comp (continuous_twFiringFun c T)).add
      (continuous_const.mul ((continuous_apply j).comp (map_continuous φ)))
  rw [synapticOp_eq_integral_synapticResponse h hu]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; congr 2; rw [twFiringFun_def, twFiringFun_def]; ring)

private lemma integrable_w_mul_synapticResponse_twPerturb {m : ℕ} {w p : ℝ → ℝ} {η : ℝ}
    (h : CouplingHyp w p η) (c : ℝ) (T : Fin m → ℝ)
    (φ : ExpWeightedMap η (Fin m → ℝ)) (x : ℝ) (i j : Fin m) (ε : ℝ) :
    Integrable (fun y : ℝ ↦ w (x - y) *
      synapticResponse p (((x - y) / c - (T j - T i)) + ε * (φ x i - φ y j))) volume := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  refine ((h.w_abs_integrable.comp_sub_left x).const_mul Kp).mono'
    (((h.w_cont.comp (continuous_const.sub continuous_id)).mul
      ((continuous_synapticResponse h).comp
        ((((continuous_const.sub continuous_id).div_const c).sub continuous_const).add
          (continuous_const.mul
            (continuous_const.sub ((continuous_apply j).comp
              (map_continuous φ))))))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_synapticResponse_le h hKp0 hKp
    (((x - y) / c - (T j - T i)) + ε * (φ x i - φ y j)), abs_nonneg (w (x - y))]

private lemma synaptic_deriv_integral_eq {m : ℕ} {w p : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (T : Fin m → ℝ) (φ : ℝ → Fin m → ℝ) (x : ℝ) (i j : Fin m) :
    (∫ y : ℝ, if 0 < (x - y) / c - (T j - T i) then
        w (x - y) * (φ x i - φ y j) * (Real.exp (-((x - y) / c - (T j - T i))) *
          (p 0 + ∫ s in (0 : ℝ)..((x - y) / c - (T j - T i)), Real.exp s * deriv p s)) else 0) =
    Real.exp (T j - T i) * ∫ y' in Set.Ioi (c * (T j - T i)),
      Real.exp (-(y' / c)) * w y' * psiKernel p c T i j y' * (φ x i - φ (x - y') j) := by
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y' : ℝ ↦ if 0 < y' / c - (T j - T i) then
      w y' * (φ x i - φ (x - y') j) * (Real.exp (-(y' / c - (T j - T i))) *
        (p 0 + ∫ s in (0 : ℝ)..(y' / c - (T j - T i)), Real.exp s * deriv p s)) else 0) volume x
  rw [show (∫ y : ℝ, if 0 < (x - y) / c - (T j - T i) then
        w (x - y) * (φ x i - φ y j) * (Real.exp (-((x - y) / c - (T j - T i))) *
          (p 0 + ∫ s in (0 : ℝ)..((x - y) / c - (T j - T i)), Real.exp s * deriv p s)) else 0) =
      ∫ y' : ℝ, if 0 < y' / c - (T j - T i) then
        w y' * (φ x i - φ (x - y') j) * (Real.exp (-(y' / c - (T j - T i))) *
          (p 0 + ∫ s in (0 : ℝ)..(y' / c - (T j - T i)), Real.exp s * deriv p s)) else 0 by
    rw [← hsub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [sub_sub_cancel]),
    ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_); dsimp only
  have hcond : 0 < y' / c - (T j - T i) ↔ y' ∈ Set.Ioi (c * (T j - T i)) := by
    rw [Set.mem_Ioi, sub_pos, lt_div_iff₀ hc]; constructor <;> intro hh <;> linarith
  by_cases hy : y' ∈ Set.Ioi (c * (T j - T i))
  · simp only [hcond.mpr hy, ↓reduceIte, Set.indicator_of_mem hy, psiKernel_def]
    rw [show Real.exp (-(y' / c - (T j - T i))) =
      Real.exp (T j - T i) * Real.exp (-(y' / c)) by rw [← Real.exp_add]; congr 1; ring]; ring
  · simp only [mt hcond.mp hy, ↓reduceIte, Set.indicator_of_notMem hy]

private lemma hasDerivAt_synapticOp_perturb {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ}
    (h : CouplingHyp w p η) (hc : 0 < c) (T : Fin m → ℝ)
    (φ : ExpWeightedMap η (Fin m → ℝ)) (x : ℝ) (i j : Fin m) :
    HasDerivAt (fun ε : ℝ ↦ synapticOp w p (fun y ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i))
      (Real.exp (T j - T i) * ∫ y' in Set.Ioi (c * (T j - T i)),
        Real.exp (-(y' / c)) * w y' * psiKernel p c T i j y' * (φ x i - φ (x - y') j)) 0 := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  set a : ℝ → ℝ := fun y ↦ (x - y) / c - (T j - T i); set b : ℝ → ℝ := fun y ↦ φ x i - φ y j
  set D : ℝ → ℝ := fun y ↦ if 0 < a y then w (x - y) * b y *
    (Real.exp (-a y) * (p 0 + ∫ s in (0 : ℝ)..a y, Real.exp s * deriv p s)) else 0
  have hS_int := integrable_w_mul_synapticResponse_twPerturb h c T φ x i j
  rw [← synaptic_deriv_integral_eq hc T φ x i j, hasDerivAt_iff_tendsto_slope,
    show slope (fun t : ℝ ↦ synapticOp w p (fun y ↦ twFiringFun c T y j + t * φ y j)
        (x, twFiringFun c T x i + t * φ x i)) 0 =
      fun ε : ℝ ↦ ∫ y : ℝ, ε⁻¹ * (w (x - y) * synapticResponse p (a y + ε * b y) -
        w (x - y) * synapticResponse p (a y)) from funext fun ε ↦ by
      rw [slope_def_field, sub_zero, div_eq_inv_mul, synapticOp_twPerturb_eq h c T φ x i j ε,
        synapticOp_twPerturb_eq h c T φ x i j 0]
      simp only [zero_mul, add_zero]
      rw [← integral_sub (hS_int ε) (by simpa using hS_int 0), ← integral_const_mul]]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun y : ℝ ↦ 2 * Kp * Real.exp (η * |x|) * ‖φ‖ *
      (|w (x - y)| + Real.exp (η * |x - y|) * |w (x - y)|))
    (Filter.Eventually.of_forall fun ε ↦
      (((hS_int ε).sub (by simpa using hS_int 0)).const_mul ε⁻¹).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (((h.w_abs_integrable.add h.exp_abs_mul_abs_w_integrable).comp_sub_left x).const_mul _) ?_
  · by_cases hε : ε = 0
    · simp only [hε, inv_zero, zero_mul, norm_zero]; positivity
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_inv, abs_mul]
      have hlip := (lipschitzWith_synapticResponse h hKp0 hKp).dist_le_mul (a y + ε * b y) (a y)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
        add_sub_cancel_left, abs_mul] at hlip
      have hb_le : |b y| ≤ Real.exp (η * |x|) * ‖φ‖ * (1 + Real.exp (η * |x - y|)) := by
        have h1 : |φ x i| ≤ Real.exp (η * |x|) * ‖φ‖ := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (φ x) i).trans (φ.norm_apply_le_exp_mul_norm x)
        have ha1 : |φ y j| ≤ Real.exp (η * |y|) * ‖φ‖ := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (φ y) j).trans (φ.norm_apply_le_exp_mul_norm y)
        have habs : |y| ≤ |x| + |x - y| := by simpa [sub_sub_cancel] using abs_sub x (x - y)
        have hexp : Real.exp (η * |y|) ≤ Real.exp (η * |x|) * Real.exp (η * |x - y|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [h.eta_pos])
        linarith [abs_sub (φ x i) (φ y j),
          ha1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg φ))]
      have hε_pos : 0 < |ε| := abs_pos.mpr hε
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlip (abs_nonneg (w (x - y)))) (inv_nonneg.mpr hε_pos.le)
      have hm2 := mul_le_mul_of_nonneg_left hb_le (by positivity : 0 ≤ 2 * Kp * |w (x - y)|)
      have hfs : |ε|⁻¹ * (|w (x - y)| * (2 * Kp * (|ε| * |b y|))) =
          2 * Kp * |w (x - y)| * |b y| := by field_simp [hε_pos.ne']
      linarith [show 2 * Kp * |w (x - y)| * (Real.exp (η * |x|) * ‖φ‖ *
          (1 + Real.exp (η * |x - y|))) =
        2 * Kp * Real.exp (η * |x|) * ‖φ‖ * (|w (x - y)| + Real.exp (η * |x - y|) * |w (x - y)|)
        by ring]
  · filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ x - c * (T j - T i) by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton _] with y hy
    have ha_ne : a y ≠ 0 := fun ha0 ↦ hy <| by
      have h1 := sub_eq_zero.mp ha0; rw [div_eq_iff hc.ne'] at h1; linarith
    have hpt : HasDerivAt (fun ε : ℝ ↦ w (x - y) * synapticResponse p (a y + ε * b y)) (D y) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ a y + ε * b y) (b y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b y)).const_add (a y)
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · refine (((hasDerivAt_synapticResponse_of_neg p (by simpa using hneg)).comp 0 hlin).const_mul
          (w (x - y))).congr_deriv ?_; dsimp only [D]; simp only [not_lt.mpr hneg.le, ↓reduceIte]
        ring
      · refine (((hasDerivAt_synapticResponse_of_pos h (by simpa using hpos)).comp 0 hlin).const_mul
          (w (x - y))).congr_deriv ?_; dsimp only [D]
        simp only [hpos, ↓reduceIte, zero_mul, add_zero]; ring
    exact (hasDerivAt_iff_tendsto_slope.mp hpt).congr fun ε ↦ by
      simp [slope_def_field, div_eq_inv_mul]

private lemma resetOp_twPerturb_eq {m : ℕ} (c : ℝ) (T : Fin m → ℝ)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i j : Fin m) (ε : ℝ) :
    resetOp (fun y ↦ twFiringFun c T y j + ε * φ y j) (x, twFiringFun c T x i + ε * φ x i) =
      -Real.exp ((T j - T i) + ε * (φ x j - φ x i)) *
        heaviside ((T i - T j) + ε * (φ x i - φ x j)) := by
  rw [resetOp_def, twFiringFun_def, twFiringFun_def,
    show x / c + T j + ε * φ x j - (x / c + T i + ε * φ x i) =
      (T j - T i) + ε * (φ x j - φ x i) by ring,
    show x / c + T i + ε * φ x i - (x / c + T j + ε * φ x j) =
      (T i - T j) + ε * (φ x i - φ x j) by ring]

private lemma abs_exp_sub_one_sub_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1 - t| ≤ Real.exp 1 * t ^ 2 := by
  have hlip : ∀ {s : ℝ}, |s| ≤ 1 → |Real.exp s - 1| ≤ Real.exp 1 * |s| := fun {s} hs ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (C := Real.exp 1) (x := (0 : ℝ)) (y := s)
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hu.2)
      (convex_Icc (-1 : ℝ) 1) ⟨by norm_num, by norm_num⟩ (abs_le.mp hs)
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Real.exp s - 1 - s) (f' := fun s : ℝ ↦ Real.exp s - 1)
    (C := Real.exp 1 * |t|) (x := (0 : ℝ)) (y := t)
    (fun u _ ↦ (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact (hlip ((abs_le.mpr hu).trans ht)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (Real.exp_pos 1).le))
    (convex_Icc (-|t|) |t|) ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
    ⟨neg_abs_le t, le_abs_self t⟩
  simpa [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using h2

private lemma resetOp_perturb_isBigO_sq {m : ℕ} {c : ℝ} {T : Fin m → ℝ} (hT : StrictMono T)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i j : Fin m) :
    (fun ε : ℝ ↦
      resetOp (fun y ↦ twFiringFun c T y j + ε * φ y j) (x, twFiringFun c T x i + ε * φ x i) -
      resetOp (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) -
      ε * (Real.exp (T j - T i) * (if j < i then φ x i - φ x j else 0)))
    =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have h0 : resetOp (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) =
      -Real.exp (T j - T i) * heaviside (T i - T j) := by
    simpa using resetOp_twPerturb_eq c T φ x i j 0
  have hcont1 : Continuous (fun ε : ℝ ↦ (T i - T j) + ε * (φ x i - φ x j)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · set d : ℝ := φ x j - φ x i; have hTpos : 0 < T i - T j := sub_pos.mpr (hT hlt)
    have hcont2 : Continuous (fun ε : ℝ ↦ |ε * d|) := (continuous_id.mul continuous_const).abs
    refine IsBigO.of_bound (Real.exp (T j - T i) * Real.exp 1 * d ^ 2) ?_
    filter_upwards [hcont1.continuousAt.eventually (Ioi_mem_nhds
        (show (0 : ℝ) < (T i - T j) + 0 * (φ x i - φ x j) by
          simp only [zero_mul, add_zero]; exact hTpos)),
      hcont2.continuousAt.eventually (Iio_mem_nhds (show |(0 : ℝ) * d| < 1 by simp))]
      with ε hε1 hε2
    rw [resetOp_twPerturb_eq c T φ x i j ε, h0, heaviside_of_pos hε1, heaviside_of_pos hTpos]
    simp only [hlt, ↓reduceIte, mul_one]
    rw [show -Real.exp ((T j - T i) + ε * d) - -Real.exp (T j - T i) -
        ε * (Real.exp (T j - T i) * (φ x i - φ x j)) =
      -Real.exp (T j - T i) * (Real.exp (ε * d) - 1 - ε * d) by rw [Real.exp_add]; dsimp [d]; ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le hε2.le) (Real.exp_pos _).le).trans_eq
      (by ring)
  · refine IsBigO.of_bound 0 (Filter.Eventually.of_forall fun ε ↦ ?_)
    rw [resetOp_twPerturb_eq c T φ x j j ε, h0]; simp
  · have hTneg : T i - T j < 0 := sub_neg.mpr (hT hgt); refine IsBigO.of_bound 0 ?_
    filter_upwards [hcont1.continuousAt.eventually (Iio_mem_nhds
      (show (T i - T j) + 0 * (φ x i - φ x j) < (0 : ℝ) by
        simp only [zero_mul, add_zero]; exact hTneg))] with ε hε
    rw [resetOp_twPerturb_eq c T φ x i j ε, h0, heaviside_of_nonpos hε.le,
      heaviside_of_nonpos hTneg.le]; simp [not_lt.mpr hgt.le]

private lemma hasDerivAt_resetOp_perturb {m : ℕ} {c : ℝ} {T : Fin m → ℝ} (hT : StrictMono T)
    (φ : ℝ → Fin m → ℝ) (x : ℝ) (i j : Fin m) :
    HasDerivAt (fun ε : ℝ ↦ resetOp (fun y ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i))
      (Real.exp (T j - T i) * (if j < i then φ x i - φ x j else 0)) 0 := by
  simp_rw [resetOp_twPerturb_eq c T φ x i j]
  have hcont : Continuous (fun ε : ℝ ↦ (T i - T j) + ε * (φ x i - φ x j)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have h1 : HasDerivAt (fun ε : ℝ ↦ (T j - T i) + ε * (φ x j - φ x i)) (φ x j - φ x i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ x j - φ x i)).const_add (T j - T i)
    have hneg : HasDerivAt (fun ε : ℝ ↦ -Real.exp ((T j - T i) + ε * (φ x j - φ x i)))
        (Real.exp (T j - T i) * (φ x i - φ x j)) 0 :=
      (h1.exp.neg).congr_deriv (by simp only [zero_mul, add_zero]; ring)
    refine hneg.congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds
      (show (0 : ℝ) < (T i - T j) + 0 * (φ x i - φ x j) by
        simp only [zero_mul, add_zero]; exact sub_pos.mpr (hT hlt)))] with ε hε
    rw [heaviside_of_pos hε, mul_one]
  · simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero, heaviside_zero]
    exact hasDerivAt_const 0 0
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, mul_zero]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds
      (show (T i - T j) + 0 * (φ x i - φ x j) < (0 : ℝ) by
        simp only [zero_mul, add_zero]; exact sub_neg.mpr (hT hgt)))] with ε hε
    rw [heaviside_of_nonpos hε.le, mul_zero]

/-- Exact Gateaux derivative of the voltage mapping along `τ + ε φ` for every
`φ ∈ C_η(ℝ, ℝ^m)` (Lemma D.1 Part 2). -/
theorem hasDerivAt_voltageMapping_perturb {m : ℕ} {w p : ℝ → ℝ} {η I c : ℝ}
    {T : Fin m → ℝ} (h : CouplingHyp w p η) (hc : 0 < c) (hT : StrictMono T)
    (φ : ExpWeightedMap η (Fin m → ℝ)) (x : ℝ) (i : Fin m) :
    HasDerivAt (fun ε : ℝ ↦ voltageMapping w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i))
      (linearVMFunReal w p c T φ x i) 0 := by
  rw [show (fun ε : ℝ ↦ voltageMapping w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j)
      (x, twFiringFun c T x i + ε * φ x i)) = fun ε : ℝ ↦ I + ∑ j : Fin m,
        (synapticOp w p (fun y ↦ twFiringFun c T y j + ε * φ y j)
            (x, twFiringFun c T x i + ε * φ x i) +
          resetOp (fun y ↦ twFiringFun c T y j + ε * φ y j)
            (x, twFiringFun c T x i + ε * φ x i)) from funext fun _ ↦ voltageMapping_def w p I _ _,
    linearVMFunReal_def]
  exact ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun j _ ↦
    (hasDerivAt_synapticOp_perturb h hc T φ x i j).add
      (hasDerivAt_resetOp_perturb (c := c) hT φ x i j)).const_add I).congr_deriv
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Vanishing of `L φ` for a perturbation `φ ∈ C_η(ℝ, ℝ^m)` generating a family of `m`-spike
CIFM solutions `τ + ε φ` for small `ε > 0` (Lemma D.1 Part 2). -/
theorem linearVM_eq_zero_of_perturbed_solutions {m : ℕ} {w p : ℝ → ℝ} {η I c : ℝ}
    {T : Fin m → ℝ} {v : ℝ × ℝ → ℝ} (h : CouplingHyp w p η) (htw : IsTravellingWave w p I c T v)
    (φ : ExpWeightedMap η (Fin m → ℝ))
    (hpert : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ vε : ℝ × ℝ → ℝ,
      IsMSpikeSolutionWithFiring w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j) vε)
    (x : ℝ) (i : Fin m) : linearVMFunReal w p c T φ x i = 0 := by
  rcases (isTravellingWave_iff w p I c T v).mp htw with ⟨hc, hT, hsol⟩
  rcases (isMSpikeSolutionWithFiring_iff w p I (twFiringFun c T) v).mp hsol with
    ⟨_, _, hv_eq, hv_fire, _⟩
  let F : ℝ → ℝ := fun ε ↦ voltageMapping w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j)
    (x, twFiringFun c T x i + ε * φ x i)
  have hF0 : F 0 = 1 := by
    have hv1 := hv_fire (x, twFiringFun c T x i) ((mem_firingSet_iff _ _).mpr ⟨i, rfl⟩)
    dsimp only [F]; simpa using (hv_eq _).symm.trans hv1
  have hF_ev : F =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hpert] with ε ⟨vε, hsolε⟩
    rcases (isMSpikeSolutionWithFiring_iff w p I _ vε).mp hsolε with ⟨_, _, hvε_eq, hvε_fire, _⟩
    exact (hvε_eq _).symm.trans (hvε_fire _ ((mem_firingSet_iff _ _).mpr ⟨i, rfl⟩))
  exact ((hasDerivAt_voltageMapping_perturb (I := I) h hc hT φ x i).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
    (((hasDerivWithinAt_const (0 : ℝ) (Set.Ioi 0) (1 : ℝ)).congr_of_eventuallyEq hF_ev
      hF0).derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))

private lemma synapticResponse_taylor_bound {w p : ℝ → ℝ} {η Kp Kp' a δ : ℝ}
    (h : CouplingHyp w p η) (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp)
    (hKp'0 : 0 ≤ Kp') (hKp' : ∀ t > 0, |deriv p t| ≤ Kp') (ha : 0 < a) (hpos : 0 < a + δ) :
    |synapticResponse p (a + δ) - synapticResponse p a - δ * deriv (synapticResponse p) a| ≤
      (Kp' + 2 * Kp) * δ ^ 2 := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ synapticResponse p t - synapticResponse p a -
      (t - a) * deriv (synapticResponse p) a)
    (f' := fun t : ℝ ↦ deriv (synapticResponse p) t - deriv (synapticResponse p) a)
    (s := Set.Icc (min a (a + δ)) (max a (a + δ)))
    (C := (Kp' + 2 * Kp) * |δ|) (x := a) (y := a + δ)
    (fun t ht ↦ by
      have hd := hasDerivAt_synapticResponse_of_pos h ((lt_min ha hpos).trans_le ht.1)
      have hder : HasDerivAt (synapticResponse p) (deriv (synapticResponse p) t) t := by
        rwa [← hd.deriv] at hd
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u - a) * deriv (synapticResponse p) a)
          (deriv (synapticResponse p) a) t := by
        simpa using ((hasDerivAt_id t).sub_const a).mul_const (deriv (synapticResponse p) a)
      exact ((hder.sub_const _).sub hd2).hasDerivWithinAt)
    (fun t ⟨ht1, ht2⟩ ↦ by
      have hl := (lipschitzOnWith_deriv_synapticResponse h hKp0 hKp hKp'0 hKp').dist_le_mul
        t ((lt_min ha hpos).trans_le ht1) a ha
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hl
      have hta : |t - a| ≤ |δ| := by
        rw [abs_le]; rcases le_total 0 δ with hnn | hnp
        · rw [min_eq_left (by linarith)] at ht1; rw [max_eq_right (by linarith)] at ht2
          rw [abs_of_nonneg hnn]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right (by linarith)] at ht1; rw [max_eq_left (by linarith)] at ht2
          rw [abs_of_nonpos hnp]; exact ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs]; exact hl.trans (mul_le_mul_of_nonneg_left hta (by positivity)))
    (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  exact (by simpa [Real.norm_eq_abs] using hmv :
    |synapticResponse p (a + δ) - synapticResponse p a - δ * deriv (synapticResponse p) a| ≤
      (Kp' + 2 * Kp) * |δ| * |δ|).trans_eq (by rw [mul_assoc, ← sq, sq_abs])

private lemma synapticOp_perturb_isBigO_sq_of_bounded {m : ℕ} {w p : ℝ → ℝ} {η c : ℝ}
    {T : Fin m → ℝ} (h : CouplingHyp w p η) (hc : 0 < c)
    (φ : ExpWeightedMap η (Fin m → ℝ)) {M : ℝ} (hM : ∀ y : ℝ, ‖φ y‖ ≤ M)
    (x : ℝ) (i j : Fin m) :
    (fun ε : ℝ ↦
      synapticOp w p (fun y ↦ twFiringFun c T y j + ε * φ y j)
          (x, twFiringFun c T x i + ε * φ x i) -
        synapticOp w p (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) -
        ε * (Real.exp (T j - T i) * ∫ y' in Set.Ioi (c * (T j - T i)),
          Real.exp (-(y' / c)) * w y' * psiKernel p c T i j y' * (φ x i - φ (x - y') j)))
    =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rcases h.exists_nonneg_deriv_p_bound with ⟨Kp', hKp'0, hKp'⟩
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  set B : ℝ := 2 * M; have hB0 : 0 ≤ B := by positivity
  set y₀ : ℝ := x - c * (T j - T i); set a : ℝ → ℝ := fun y ↦ (x - y) / c - (T j - T i)
  set b : ℝ → ℝ := fun y ↦ φ x i - φ y j
  set D : ℝ → ℝ := fun y ↦ if 0 < a y then w (x - y) * b y *
    (Real.exp (-a y) * (p 0 + ∫ s in (0 : ℝ)..a y, Real.exp s * deriv p s)) else 0
  have hb_le : ∀ y : ℝ, |b y| ≤ B := fun y ↦ (abs_sub _ _).trans <| by
    have h1 : |φ x i| ≤ M := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (φ x) i).trans (hM x)
    have h2 : |φ y j| ≤ M := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (φ y) j).trans (hM y)
    linarith
  have hdg_le : ∀ {t : ℝ}, 0 < t →
      |Real.exp (-t) * (p 0 + ∫ s in (0 : ℝ)..t, Real.exp s * deriv p s)| ≤ 2 * Kp :=
    fun {t} ht ↦ by
      rw [← (hasDerivAt_synapticResponse_of_pos h ht).deriv,
        (hasDerivAt_synapticResponse_of_pos_eq_sub h ht).deriv]
      linarith [abs_sub (p t) (synapticResponse p t), hKp t ht.le,
        abs_synapticResponse_le h hKp0 hKp t]
  obtain ⟨W, hW0, hW⟩ : ∃ W : ℝ, 0 ≤ W ∧
      ∀ y ∈ Set.Icc (y₀ - c * B) (y₀ + c * B), |w (x - y)| ≤ W := by
    rcases isCompact_Icc.exists_bound_of_continuousOn
      ((h.w_cont.comp (continuous_const.sub continuous_id)).abs.continuousOn :
        ContinuousOn _ (Set.Icc (y₀ - c * B) (y₀ + c * B))) with ⟨W, hW⟩
    exact ⟨max W 0, le_max_right _ _, fun y hy ↦ by
      simpa [Real.norm_eq_abs, abs_abs] using (hW y hy).trans (le_max_left W 0)⟩
  have hS_int := integrable_w_mul_synapticResponse_twPerturb h c T φ x i j
  have hD_int : Integrable D volume := by
    refine ((h.w_abs_integrable.comp_sub_left x).const_mul (2 * Kp * B)).mono' ?_
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · have ha_c : Continuous a :=
        ((continuous_const.sub continuous_id).div_const c).sub continuous_const
      have hb_c : Continuous b :=
        continuous_const.sub ((continuous_apply j).comp (map_continuous φ))
      have hwm : Measurable (fun y : ℝ ↦ w (x - y)) :=
        (h.w_cont.comp (continuous_const.sub continuous_id)).measurable
      rw [show D = Set.indicator {y : ℝ | 0 < a y}
          (fun y ↦ w (x - y) * b y * deriv (synapticResponse p) (a y)) by
        ext y; by_cases hy : 0 < a y <;> simp [D, hy, Set.indicator,
          fun h0 : 0 < a y ↦ (hasDerivAt_synapticResponse_of_pos h h0).deriv]]
      exact (((hwm.mul hb_c.measurable).mul
        ((measurable_deriv (synapticResponse p)).comp ha_c.measurable)).indicator
        (isOpen_lt continuous_const ha_c).measurableSet).aestronglyMeasurable
    · dsimp only [D]; split_ifs with hy
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        linarith [mul_le_mul (mul_le_mul_of_nonneg_left (hb_le y) (abs_nonneg (w (x - y))))
          (hdg_le hy) (abs_nonneg _) (by positivity)]
      · simp only [norm_zero]; positivity
  set C₁ : ℝ := (Kp' + 2 * Kp) * B ^ 2; set C₂ : ℝ := 4 * Kp * B * W
  set C_tot : ℝ := C₁ * (∫ y : ℝ, |w (x - y)|) + C₂ * (2 * c * B)
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hS0 : synapticOp w p (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) =
      ∫ y : ℝ, w (x - y) * synapticResponse p (a y) := by
    simpa using synapticOp_twPerturb_eq h c T φ x i j 0
  rw [synapticOp_twPerturb_eq h c T φ x i j ε, hS0,
    ← synaptic_deriv_integral_eq hc T φ x i j, ← integral_const_mul]
  change ‖(∫ y : ℝ, w (x - y) * synapticResponse p (a y + ε * b y)) -
      (∫ y : ℝ, w (x - y) * synapticResponse p (a y)) - ∫ y : ℝ, ε * D y‖ ≤ C_tot * ‖ε ^ 2‖
  have hdiff_int : Integrable (fun y : ℝ ↦
      w (x - y) * synapticResponse p (a y + ε * b y) -
        w (x - y) * synapticResponse p (a y)) volume :=
    (hS_int ε).sub (by simpa using hS_int 0)
  rw [← integral_sub (hS_int ε) (by simpa using hS_int 0),
    ← integral_sub hdiff_int (hD_int.const_mul ε)]
  set Sε : Set ℝ := Set.Icc (y₀ - c * B * |ε|) (y₀ + c * B * |ε|)
  have hIcc_le : y₀ - c * B * |ε| ≤ y₀ + c * B * |ε| := by
    linarith [show 0 ≤ c * B * |ε| by positivity]
  have hdom1 : Integrable (fun y : ℝ ↦ (C₁ * ε ^ 2) * |w (x - y)|) volume :=
    (h.w_abs_integrable.comp_sub_left x).const_mul _
  have hdom2 : Integrable (Sε.indicator fun _ : ℝ ↦ C₂ * |ε|) volume :=
    (integrableOn_const (by simp [Sε])).integrable_indicator measurableSet_Icc
  have hpt : ∀ y : ℝ, ‖w (x - y) * synapticResponse p (a y + ε * b y) -
        w (x - y) * synapticResponse p (a y) - ε * D y‖ ≤
      (C₁ * ε ^ 2) * |w (x - y)| + Sε.indicator (fun _ : ℝ ↦ C₂ * |ε|) y := fun y ↦ by
    by_cases hyS : y ∈ Sε
    · have hw_le : |w (x - y)| ≤ W := hW y ⟨by nlinarith [hyS.1, mul_nonneg hc.le hB0],
        by nlinarith [hyS.2, mul_nonneg hc.le hB0]⟩
      have hl := (lipschitzWith_synapticResponse h hKp0 hKp).dist_le_mul (a y + ε * b y) (a y)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
        add_sub_cancel_left, abs_mul] at hl
      have ht1 : |w (x - y) * synapticResponse p (a y + ε * b y) -
          w (x - y) * synapticResponse p (a y)| ≤ 2 * Kp * B * W * |ε| := by
        rw [← mul_sub, abs_mul]
        linarith [mul_le_mul hw_le (hl.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb_le y) (abs_nonneg ε)) (by positivity)))
          (abs_nonneg _) hW0]
      have ht2 : |ε * D y| ≤ 2 * Kp * B * W * |ε| := by
        rw [abs_mul]; dsimp only [D]; split_ifs with hay
        · rw [abs_mul, abs_mul]
          nlinarith [mul_le_mul (mul_le_mul hw_le (hb_le y) (abs_nonneg _) hW0)
            (hdg_le hay) (abs_nonneg _) (mul_nonneg hW0 hB0), abs_nonneg ε]
        · rw [abs_zero, mul_zero]; positivity
      rw [Set.indicator_of_mem hyS, Real.norm_eq_abs]
      linarith [show 0 ≤ (C₁ * ε ^ 2) * |w (x - y)| by positivity,
        abs_sub (w (x - y) * synapticResponse p (a y + ε * b y) -
          w (x - y) * synapticResponse p (a y)) (ε * D y)]
    · rw [Set.indicator_of_notMem hyS, add_zero, Real.norm_eq_abs]
      have heb_lt : |ε * b y| < |a y| := by
        have hnot : y < y₀ - c * B * |ε| ∨ y₀ + c * B * |ε| < y := by
          by_contra hc'; push Not at hc'; exact hyS hc'
        have hay_gt : B * |ε| < |a y| := by
          rw [show a y = (y₀ - y) / c by dsimp only [a, y₀]; field_simp [hc.ne']; ring,
            abs_div, abs_of_pos hc, lt_div_iff₀ hc]
          have hcomm : B * |ε| * c = c * B * |ε| := by ring
          rcases hnot with hlt | hgt
          · rw [abs_of_pos (sub_pos.mpr (lt_of_lt_of_le hlt (by linarith [hIcc_le])))]; linarith
          · rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_lt (by linarith [hIcc_le]) hgt))]; linarith
        rw [abs_mul]; exact lt_of_le_of_lt (by nlinarith [hb_le y, abs_nonneg ε]) hay_gt
      by_cases hay : 0 < a y
      · have hpos2 : 0 < a y + ε * b y := by
          rw [abs_of_pos hay] at heb_lt; linarith [neg_abs_le (ε * b y)]
        have hD_eq : D y = w (x - y) * b y * deriv (synapticResponse p) (a y) := by
          dsimp only [D]
          simp only [hay, ↓reduceIte, (hasDerivAt_synapticResponse_of_pos h hay).deriv]
        rw [hD_eq, show w (x - y) * synapticResponse p (a y + ε * b y) -
            w (x - y) * synapticResponse p (a y) -
            ε * (w (x - y) * b y * deriv (synapticResponse p) (a y)) =
          w (x - y) * (synapticResponse p (a y + ε * b y) - synapticResponse p (a y) -
            (ε * b y) * deriv (synapticResponse p) (a y)) by ring, abs_mul]
        have hsq : (ε * b y) ^ 2 ≤ B ^ 2 * ε ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (b y)]) (hb_le y)
          rw [sq_abs] at this; nlinarith [sq_nonneg ε]
        exact (mul_le_mul_of_nonneg_left
          ((synapticResponse_taylor_bound h hKp0 hKp hKp'0 hKp' hay hpos2).trans
            (mul_le_mul_of_nonneg_left hsq (by positivity))) (abs_nonneg _)).trans_eq
          (by dsimp only [C₁]; ring)
      · have hay_neg : a y < 0 := lt_of_le_of_ne (not_lt.mp hay) fun h0 ↦ by
          rw [h0, abs_zero] at heb_lt; linarith [abs_nonneg (ε * b y)]
        have hneg2 : a y + ε * b y < 0 := by
          rw [abs_of_neg hay_neg] at heb_lt; linarith [le_abs_self (ε * b y)]
        rw [synapticResponse_of_nonpos p hneg2.le, synapticResponse_of_nonpos p hay_neg.le]
        dsimp only [D]; simp only [hay, ↓reduceIte, mul_zero, sub_self, abs_zero]; positivity
  have hint_le : ‖∫ y : ℝ, (w (x - y) * synapticResponse p (a y + ε * b y) -
        w (x - y) * synapticResponse p (a y) - ε * D y)‖ ≤
      ∫ y : ℝ, ((C₁ * ε ^ 2) * |w (x - y)| + Sε.indicator (fun _ : ℝ ↦ C₂ * |ε|) y) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (hdiff_int.sub (hD_int.const_mul ε)).norm (hdom1.add hdom2) hpt)
  have hrhs_eq : (∫ y : ℝ, ((C₁ * ε ^ 2) * |w (x - y)| + Sε.indicator (fun _ : ℝ ↦ C₂ * |ε|) y)) =
      C₁ * ε ^ 2 * (∫ y : ℝ, |w (x - y)|) + 2 * c * B * |ε| * (C₂ * |ε|) := by
    rw [integral_add hdom1 hdom2, integral_const_mul, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hIcc_le]; ring
  rw [hrhs_eq] at hint_le
  rw [show ‖ε ^ 2‖ = ε ^ 2 by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]]
  have hsq_abs : |ε| * |ε| = ε ^ 2 := by rw [← sq, sq_abs]
  linarith [hint_le, show C₁ * ε ^ 2 * (∫ y : ℝ, |w (x - y)|) + 2 * c * B * |ε| * (C₂ * |ε|) =
    C_tot * ε ^ 2 by dsimp only [C_tot]; linear_combination (C₂ * (2 * c * B)) * hsq_abs]

/-- Quantitative `O(ε^2)` linearisation remainder for bounded perturbations `φ ∈ C_η(ℝ, ℝ^m)`
(Lemma D.1 Part 2). -/
theorem voltageMapping_perturb_isBigO_sq_of_bounded {m : ℕ} {w p : ℝ → ℝ} {η I c : ℝ}
    {T : Fin m → ℝ} (h : CouplingHyp w p η) (hc : 0 < c) (hT : StrictMono T)
    (φ : ExpWeightedMap η (Fin m → ℝ)) (hbdd : ∃ M : ℝ, ∀ y : ℝ, ‖φ y‖ ≤ M)
    (x : ℝ) (i : Fin m) :
    (fun ε : ℝ ↦
      voltageMapping w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i) -
      voltageMapping w p I (twFiringFun c T) (x, twFiringFun c T x i) -
      ε * linearVMFunReal w p c T φ x i)
    =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  rcases hbdd with ⟨M, hM⟩
  let A : Fin m → ℝ → ℝ := fun j ε ↦
    (synapticOp w p (fun y ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i) -
      synapticOp w p (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) -
      ε * (Real.exp (T j - T i) * ∫ y' in Set.Ioi (c * (T j - T i)),
        Real.exp (-(y' / c)) * w y' * psiKernel p c T i j y' * (φ x i - φ (x - y') j))) +
    (resetOp (fun y ↦ twFiringFun c T y j + ε * φ y j) (x, twFiringFun c T x i + ε * φ x i) -
      resetOp (fun y ↦ twFiringFun c T y j) (x, twFiringFun c T x i) -
      ε * (Real.exp (T j - T i) * (if j < i then φ x i - φ x j else 0)))
  rw [show (fun ε : ℝ ↦
      voltageMapping w p I (fun y j ↦ twFiringFun c T y j + ε * φ y j)
        (x, twFiringFun c T x i + ε * φ x i) -
      voltageMapping w p I (twFiringFun c T) (x, twFiringFun c T x i) -
      ε * linearVMFunReal w p c T φ x i) = ∑ j : Fin m, A j by
    ext ε
    rw [Finset.sum_apply, voltageMapping_def, voltageMapping_def, linearVMFunReal_def,
      Finset.mul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [A]; ring]
  exact Asymptotics.IsBigO.sum fun j _ ↦
    (synapticOp_perturb_isBigO_sq_of_bounded h hc φ hM x i j).add
      (resetOp_perturb_isBigO_sq hT φ x i j)

end Papers.arxiv_2009_07960
