module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12761.Convergence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witness for Local IMEX Convergence

Explicit non-trivial intended-domain witness establishing that the regularity hypotheses
`IsRegularIMEXSolution` and the repaired `gridMaxNorm` convergence estimate
`imex_convergence_lt` of Lemma 2.3 (Section 2.5 of Avitabile, Coombes, and Lima,
`arXiv:2003.12761v1`) are jointly satisfiable on a non-zero spatiotemporal oscillatory solution
`V_*(x, ξ, t) = cos(π x) cos(π ξ) cos(t)` with `n_x = 2` and `n_ξ ≥ 2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2003_12761.witnessS`, `Papers.arxiv_2003_12761.witnessW`,
  `Papers.arxiv_2003_12761.witnessVStar`, `Papers.arxiv_2003_12761.witnessG`,
  `Papers.arxiv_2003_12761.witnessVStar_zero_ne_zero`: smooth `2`-periodic/Neumann
  axo-dendritic kernel, centered logistic firing rate, non-zero exact solution `V_*`, and
  manufactured bounded forcing `G`.
* `Papers.arxiv_2003_12761.isRegularIMEXSolution_witness`: proof that
  `IsRegularIMEXSolution` holds at `(γ, ν, L_x, L_ξ, T) = (2, 1, 1, 1, 1)`.
* `Papers.arxiv_2003_12761.witness_imex_convergence_lt`: non-vacuous specialization of
  `imex_convergence_lt` at `n_x = 2` (`ζ(2) = 1 < 2 = γ`) for every `n_ξ ≥ 2`.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`), Section 2.5:

* Lines 608–635 (Lemma 2.3, Eq. (2.12)):
  `isRegularIMEXSolution_witness`, `witness_imex_convergence_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open Filter MeasureTheory Set
open scoped BigOperators Interval Matrix Topology

section NonVacuityWitness

/-- Centered logistic firing-rate `S(v) = sigmoidalFiring 1 0 v - 1 / 2` with `S(0) = 0`. -/
noncomputable def witnessS (v : ℝ) : ℝ := sigmoidalFiring 1 0 v - 1 / 2

/-- Smooth `2 L_x`-periodic axo-dendritic kernel
`W(x, ξ, y, η) = cos(π |x - y| / L_x) δ₁(ξ) δ₁(η)`. -/
noncomputable def witnessW (L_x : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  axoDendriticKernel (fun z ↦ Real.cos (Real.pi * z / L_x)) (gaussianDelta 1) 0

/-- Non-trivial oscillatory standing-wave solution `V_*(x, ξ, t) = cos(π x) cos(π ξ) cos(t)`
satisfying `2`-periodicity in `x` and homogeneous Neumann boundary conditions at `ξ = ±1`. -/
noncomputable def witnessVStar (x ξ t : ℝ) : ℝ :=
  Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t

/-- Manufactured smooth globally bounded external input
`G(x, ξ, t) = -cos(π x) cos(π ξ) sin(t) + (2 + π^2) V_*(x, ξ, t) - K(V_*)(x, ξ, t)`
for `(γ, ν, L_x, L_ξ) = (2, 1, 1, 1)`. -/
noncomputable def witnessG (x ξ t : ℝ) : ℝ :=
  -(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t) +
    (2 + Real.pi ^ 2) * witnessVStar x ξ t -
    nonlocalOp (witnessW 1) witnessS 1 1 witnessVStar x ξ t

/-- `witnessVStar` is genuinely non-zero (`witnessVStar 0 0 0 = 1 ≠ 0`). -/
theorem witnessVStar_zero_ne_zero : witnessVStar 0 0 0 ≠ 0 := by
  simp [witnessVStar]

private lemma witnessW_one_eq (x ξ y η : ℝ) :
    witnessW 1 x ξ y η = Real.cos (Real.pi * (x - y)) * gaussianDelta 1 ξ * gaussianDelta 1 η := by
  simp only [witnessW, axoDendriticKernel_apply, div_one, sub_zero]; congr 2
  rw [show Real.pi * |x - y| = |Real.pi * (x - y)| by rw [abs_mul, abs_of_pos Real.pi_pos],
    Real.cos_abs]

private lemma continuous_gaussianDelta1 : Continuous (gaussianDelta 1) := by
  rw [show gaussianDelta 1 = fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) by
    ext z; simp]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_pow 2).neg)

private lemma abs_mul3_le {a b c A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA) hc (abs_nonneg _) (mul_nonneg hA hB)

private lemma iteratedDeriv1_of_forall_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) : iteratedDeriv 1 f = f' := by
  ext x; rw [iteratedDeriv_one]; exact (hf x).deriv

private lemma iteratedDeriv2_of_forall_hasDerivAt {f f1 f2 : ℝ → ℝ}
    (hf1 : ∀ x : ℝ, HasDerivAt f (f1 x) x)
    (hf2 : ∀ x : ℝ, HasDerivAt f1 (f2 x) x) : iteratedDeriv 2 f = f2 := by
  have h1 : iteratedDeriv 1 f = f1 := iteratedDeriv1_of_forall_hasDerivAt hf1
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h1, ← iteratedDeriv_one]
  exact iteratedDeriv1_of_forall_hasDerivAt hf2

private lemma gaussianDelta1_derivs (η : ℝ) :
    HasDerivAt (gaussianDelta 1) (-(2 * η) * gaussianDelta 1 η) η ∧
      HasDerivAt (fun z ↦ -(2 * z) * gaussianDelta 1 z) ((4 * η ^ 2 - 2) * gaussianDelta 1 η) η ∧
      |gaussianDelta 1 η| ≤ 1 ∧ |-(2 * η) * gaussianDelta 1 η| ≤ 1 ∧
      |(4 * η ^ 2 - 2) * gaussianDelta 1 η| ≤ 4 := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hg_eq : gaussianDelta 1 = fun z ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) := by
    ext z; simp
  have hexp1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) (Real.exp (-η ^ 2) * -(2 * η)) η :=
    (((hasDerivAt_pow 2 η).neg).congr_deriv (by ring)).exp
  have hg1 : HasDerivAt (gaussianDelta 1) (-(2 * η) * gaussianDelta 1 η) η := by
    rw [hg_eq]; exact (hexp1.const_mul _).congr_deriv (by ring)
  have hg2 : HasDerivAt (fun z ↦ -(2 * z) * gaussianDelta 1 z)
      ((4 * η ^ 2 - 2) * gaussianDelta 1 η) η :=
    ((by simpa using (hasDerivAt_id' η).const_mul (-2) :
      HasDerivAt (fun z : ℝ ↦ -(2 * z)) (-2) η).mul hg1).congr_deriv (by ring)
  have hexp_le : (1 + η ^ 2) * Real.exp (-η ^ 2) ≤ 1 := by
    calc (1 + η ^ 2) * Real.exp (-η ^ 2) = (η ^ 2 + 1) * Real.exp (-η ^ 2) := by ring
      _ ≤ Real.exp (η ^ 2) * Real.exp (-η ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv_le : (Real.sqrt Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  refine ⟨hg1, hg2, (abs_gaussianDelta_le zero_lt_one η).trans
    (by rw [one_mul, div_le_one hsqrt_pos]; exact hpi), ?_, ?_⟩
  · have hquad : 2 * |η| ≤ 1 + η ^ 2 := by nlinarith [sq_nonneg (|η| - 1), sq_abs η]
    have hb : 2 * |η| * Real.exp (-η ^ 2) ≤ 1 := by nlinarith [Real.exp_pos (-η ^ 2)]
    conv_lhs => rw [hg_eq]
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos two_pos,
      abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), abs_of_pos (Real.exp_pos _)]
    calc 2 * |η| * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-η ^ 2))
        = (Real.sqrt Real.pi)⁻¹ * (2 * |η| * Real.exp (-η ^ 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hinv_le hb (by positivity) zero_le_one
      _ = 1 := by ring
  · have hquad : |4 * η ^ 2 - 2| ≤ 4 * (1 + η ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg η]
    have hb : |4 * η ^ 2 - 2| * Real.exp (-η ^ 2) ≤ 4 := by nlinarith [Real.exp_pos (-η ^ 2)]
    conv_lhs => rw [hg_eq]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), abs_of_pos (Real.exp_pos _)]
    calc |4 * η ^ 2 - 2| * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-η ^ 2))
        = (Real.sqrt Real.pi)⁻¹ * (|4 * η ^ 2 - 2| * Real.exp (-η ^ 2)) := by ring
      _ ≤ 1 * 4 := mul_le_mul hinv_le hb (by positivity) zero_le_one
      _ = 4 := by ring

private lemma witnessW_bound (x ξ y η : ℝ) : |witnessW 1 x ξ y η| ≤ 1 / 2 := by
  rw [witnessW_one_eq]
  have hg : ∀ z : ℝ, |gaussianDelta 1 z| ≤ 1 / Real.sqrt Real.pi := fun z ↦ by
    simpa using abs_gaussianDelta_le zero_lt_one z
  have hprod : 1 * |gaussianDelta 1 ξ| * |gaussianDelta 1 η| ≤ 1 / 2 := by
    rw [one_mul]
    calc |gaussianDelta 1 ξ| * |gaussianDelta 1 η|
        ≤ (1 / Real.sqrt Real.pi) * (1 / Real.sqrt Real.pi) :=
          mul_le_mul (hg ξ) (hg η) (abs_nonneg _) (by positivity)
      _ = 1 / Real.pi := by rw [one_div_mul_one_div, ← sq, Real.sq_sqrt Real.pi_pos.le]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two Real.two_le_pi
  exact (abs_mul3_le zero_le_one (abs_nonneg _) (Real.abs_cos_le_one _) le_rfl le_rfl).trans hprod

private lemma witnessS_bound (v : ℝ) : |witnessS v| ≤ 1 := by
  have h1 := sigmoidalFiring_pos 1 0 v; have h2 := sigmoidalFiring_lt_one 1 0 v
  dsimp [witnessS] at *; rw [abs_le]; constructor <;> linarith

private lemma witnessS_derivs :
    ContDiff ℝ 2 witnessS ∧
      iteratedDeriv 1 witnessS =
        (fun u ↦ sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u)) ∧
      iteratedDeriv 2 witnessS =
        (fun u ↦ (1 - 2 * sigmoidalFiring 1 0 u) *
          (sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u))) ∧
      ∀ u : ℝ, |iteratedDeriv 1 witnessS u| ≤ 1 / 4 ∧ |iteratedDeriv 2 witnessS u| ≤ 1 / 4 := by
  have hd : ∀ v : ℝ, HasDerivAt witnessS
      (sigmoidalFiring 1 0 v * (1 - sigmoidalFiring 1 0 v)) v := fun v ↦ by
    have h0 : HasDerivAt (sigmoidalFiring 1 0)
        (sigmoidalFiring 1 0 v * (1 - sigmoidalFiring 1 0 v)) v := by
      simpa using hasDerivAt_sigmoidalFiring 1 0 v
    exact h0.sub_const (1 / 2)
  have h1_eq : iteratedDeriv 1 witnessS =
      fun u ↦ sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u) :=
    iteratedDeriv1_of_forall_hasDerivAt hd
  have hd2 : ∀ v : ℝ, HasDerivAt
      (fun u ↦ sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u))
      ((1 - 2 * sigmoidalFiring 1 0 v) *
        (sigmoidalFiring 1 0 v * (1 - sigmoidalFiring 1 0 v))) v := fun v ↦ by
    have h0 : HasDerivAt (sigmoidalFiring 1 0)
        (sigmoidalFiring 1 0 v * (1 - sigmoidalFiring 1 0 v)) v := by
      simpa using hasDerivAt_sigmoidalFiring 1 0 v
    exact (h0.mul (h0.const_sub (1 : ℝ))).congr_deriv (by ring)
  have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd hd2
  have hS_cont : Continuous (sigmoidalFiring 1 0) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_sigmoidalFiring 1 0 u).continuousAt
  have hcd : ContDiff ℝ 2 witnessS := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v ↦ (hd v).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv witnessS = iteratedDeriv 1 witnessS from (iteratedDeriv_one).symm, h1_eq,
      show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v ↦ (hd2 v).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiff_zero,
      show deriv (fun u ↦ sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u)) =
        fun u ↦ (1 - 2 * sigmoidalFiring 1 0 u) *
          (sigmoidalFiring 1 0 u * (1 - sigmoidalFiring 1 0 u)) from
        funext fun v ↦ (hd2 v).deriv]
    exact (continuous_const.sub (continuous_const.mul hS_cont)).mul
      (hS_cont.mul (continuous_const.sub hS_cont))
  refine ⟨hcd, h1_eq, h2_eq, fun u ↦ ?_⟩
  rw [h1_eq, h2_eq]
  set s := sigmoidalFiring 1 0 u
  have hs0 := sigmoidalFiring_pos 1 0 u; have hs1 := sigmoidalFiring_lt_one 1 0 u
  have hquad : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hprod_nn : 0 ≤ s * (1 - s) := by nlinarith
  refine ⟨by rwa [abs_of_nonneg hprod_nn], ?_⟩
  rw [abs_mul, abs_of_nonneg hprod_nn]
  have hlin : |1 - 2 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith

private lemma witnessVStar_t_derivs (x ξ : ℝ) :
    ContDiff ℝ 2 (fun s ↦ witnessVStar x ξ s) ∧
      iteratedDeriv 1 (fun s ↦ witnessVStar x ξ s) =
        (fun s ↦ -(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin s)) ∧
      iteratedDeriv 2 (fun s ↦ witnessVStar x ξ s) = (fun s ↦ -witnessVStar x ξ s) ∧
      ∀ t : ℝ,
        |witnessVStar x ξ t| ≤ 1 ∧
        |iteratedDeriv 1 (fun s ↦ witnessVStar x ξ s) t| ≤ 1 ∧
        |iteratedDeriv 2 (fun s ↦ witnessVStar x ξ s) t| ≤ 1 := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u ↦ witnessVStar x ξ u)
      (-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin s)) s := fun s ↦ by
    exact ((Real.hasDerivAt_cos s).const_mul
      (Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ))).congr_deriv (by ring)
  have h1_eq := iteratedDeriv1_of_forall_hasDerivAt hd1
  have hd2 : ∀ s : ℝ, HasDerivAt
      (fun u ↦ -(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin u))
      (-witnessVStar x ξ s) s := fun s ↦
    ((Real.hasDerivAt_sin s).const_mul
      (Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ))).neg
  have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd1 hd2
  have hcd : ContDiff ℝ 2 (fun s ↦ witnessVStar x ξ s) := by
    have hfun : (fun s ↦ witnessVStar x ξ s) =
        fun s ↦ (Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ)) * Real.cos s := by
      ext s; rfl
    rw [hfun]; exact contDiff_const.mul Real.contDiff_cos
  refine ⟨hcd, h1_eq, h2_eq, fun t ↦ ?_⟩
  rw [h1_eq, h2_eq, abs_neg, abs_neg]
  have hcos : |witnessVStar x ξ t| ≤ 1 := by
    dsimp [witnessVStar]
    exact (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring)
  have hsin : |Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t| ≤ 1 :=
    (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_sin_le_one _)).trans_eq (by ring)
  exact ⟨hcos, hsin, hcos⟩

private lemma witnessVStar_x_derivs (ξ t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ witnessVStar x ξ t) ∧
      iteratedDeriv 1 (fun z ↦ witnessVStar z ξ t) =
        (fun x ↦
          -(Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) ∧
      iteratedDeriv 2 (fun z ↦ witnessVStar z ξ t) =
        (fun x ↦
          -(Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) ∧
      ∀ x : ℝ,
        |iteratedDeriv 1 (fun z ↦ witnessVStar z ξ t) x| ≤ Real.pi ∧
        |iteratedDeriv 2 (fun z ↦ witnessVStar z ξ t) x| ≤ Real.pi ^ 2 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun z ↦ witnessVStar z ξ t)
      (-(Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) x := fun x ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact ((hlin.cos.mul_const (Real.cos (Real.pi * ξ))).mul_const (Real.cos t)).congr_deriv
      (by ring)
  have h1_eq := iteratedDeriv1_of_forall_hasDerivAt hd1
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun u ↦ -(Real.pi * Real.sin (Real.pi * u) * Real.cos (Real.pi * ξ) * Real.cos t))
      (-(Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (((hlin.sin.const_mul Real.pi).mul_const (Real.cos (Real.pi * ξ))).mul_const
        (Real.cos t)).neg.congr_deriv (by ring)
  have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd1 hd2
  have hcd : ContDiff ℝ 2 (fun x ↦ witnessVStar x ξ t) := by
    have hfun : (fun x ↦ witnessVStar x ξ t) =
        fun x ↦ Real.cos (Real.pi * x) * (Real.cos (Real.pi * ξ) * Real.cos t) := by
      ext x; dsimp [witnessVStar]; ring
    rw [hfun]; exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  refine ⟨hcd, h1_eq, h2_eq, fun x ↦ ?_⟩
  rw [h1_eq, h2_eq, abs_neg, abs_neg]
  have hsin : |Real.pi * Real.sin (Real.pi * x)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) Real.pi_pos.le).trans_eq (mul_one _)
  have hcos : |Real.pi ^ 2 * Real.cos (Real.pi * x)| ≤ Real.pi ^ 2 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)).trans_eq (mul_one _)
  exact ⟨(abs_mul3_le Real.pi_pos.le zero_le_one hsin (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring),
    (abs_mul3_le (sq_nonneg Real.pi) zero_le_one hcos (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring)⟩

private lemma witnessVStar_xi_derivs (x t : ℝ) :
    ContDiff ℝ 4 (fun η ↦ witnessVStar x η t) ∧
      iteratedDeriv 1 (fun η ↦ witnessVStar x η t) =
        (fun ξ ↦
          -(Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * ξ) * Real.cos t)) ∧
      iteratedDeriv 2 (fun η ↦ witnessVStar x η t) =
        (fun ξ ↦
          -(Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) ∧
      iteratedDeriv 3 (fun η ↦ witnessVStar x η t) =
        (fun ξ ↦ Real.pi ^ 3 * Real.cos (Real.pi * x) * Real.sin (Real.pi * ξ) * Real.cos t) ∧
      iteratedDeriv 4 (fun η ↦ witnessVStar x η t) =
        (fun ξ ↦ Real.pi ^ 4 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t) ∧
      ∀ ξ : ℝ,
        |iteratedDeriv 1 (fun η ↦ witnessVStar x η t) ξ| ≤ Real.pi ∧
        |iteratedDeriv 2 (fun η ↦ witnessVStar x η t) ξ| ≤ Real.pi ^ 2 ∧
        |iteratedDeriv 4 (fun η ↦ witnessVStar x η t) ξ| ≤ Real.pi ^ 4 := by
  have hd1 : ∀ ξ : ℝ, HasDerivAt (fun η ↦ witnessVStar x η t)
      (-(Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * ξ) * Real.cos t)) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun η : ℝ ↦ Real.pi * η) Real.pi ξ := by
      simpa using (hasDerivAt_id ξ).const_mul Real.pi
    exact ((hlin.cos.const_mul (Real.cos (Real.pi * x))).mul_const (Real.cos t)).congr_deriv
      (by ring)
  have h1_eq := iteratedDeriv1_of_forall_hasDerivAt hd1
  have hd2 : ∀ ξ : ℝ, HasDerivAt
      (fun u ↦ -(Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * u) * Real.cos t))
      (-(Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t)) ξ :=
    fun ξ ↦ by
      have hlin : HasDerivAt (fun η : ℝ ↦ Real.pi * η) Real.pi ξ := by
        simpa using (hasDerivAt_id ξ).const_mul Real.pi
      exact (((hlin.sin.const_mul (Real.pi * Real.cos (Real.pi * x))).mul_const
        (Real.cos t))).neg.congr_deriv (by ring)
  have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd1 hd2
  have hd3 : ∀ ξ : ℝ, HasDerivAt
      (fun u ↦ -(Real.pi ^ 2 * Real.cos (Real.pi * x) * Real.cos (Real.pi * u) * Real.cos t))
      (Real.pi ^ 3 * Real.cos (Real.pi * x) * Real.sin (Real.pi * ξ) * Real.cos t) ξ :=
    fun ξ ↦ by
      have hlin : HasDerivAt (fun η : ℝ ↦ Real.pi * η) Real.pi ξ := by
        simpa using (hasDerivAt_id ξ).const_mul Real.pi
      exact (((hlin.cos.const_mul (Real.pi ^ 2 * Real.cos (Real.pi * x))).mul_const
        (Real.cos t))).neg.congr_deriv (by ring)
  have h3_eq : iteratedDeriv 3 (fun η ↦ witnessVStar x η t) =
      fun ξ ↦ Real.pi ^ 3 * Real.cos (Real.pi * x) * Real.sin (Real.pi * ξ) * Real.cos t := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2_eq, ← iteratedDeriv_one]
    exact iteratedDeriv1_of_forall_hasDerivAt hd3
  have hd4 : ∀ ξ : ℝ, HasDerivAt
      (fun u ↦ Real.pi ^ 3 * Real.cos (Real.pi * x) * Real.sin (Real.pi * u) * Real.cos t)
      (Real.pi ^ 4 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t) ξ :=
    fun ξ ↦ by
      have hlin : HasDerivAt (fun η : ℝ ↦ Real.pi * η) Real.pi ξ := by
        simpa using (hasDerivAt_id ξ).const_mul Real.pi
      exact ((hlin.sin.const_mul (Real.pi ^ 3 * Real.cos (Real.pi * x))).mul_const
        (Real.cos t)).congr_deriv (by ring)
  have h4_eq : iteratedDeriv 4 (fun η ↦ witnessVStar x η t) =
      fun ξ ↦ Real.pi ^ 4 * Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.cos t := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h3_eq, ← iteratedDeriv_one]
    exact iteratedDeriv1_of_forall_hasDerivAt hd4
  have hcd : ContDiff ℝ 4 (fun η ↦ witnessVStar x η t) := by
    have hfun : (fun η ↦ witnessVStar x η t) =
        fun η ↦ (Real.cos (Real.pi * x) * Real.cos t) * Real.cos (Real.pi * η) := by
      ext η; dsimp [witnessVStar]; ring
    rw [hfun]; exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  refine ⟨hcd, h1_eq, h2_eq, h3_eq, h4_eq, fun ξ ↦ ?_⟩
  rw [h1_eq, h2_eq, h4_eq, abs_neg, abs_neg]
  have h1 : |Real.pi * Real.cos (Real.pi * x)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) Real.pi_pos.le).trans_eq (mul_one _)
  have h2 : |Real.pi ^ 2 * Real.cos (Real.pi * x)| ≤ Real.pi ^ 2 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)).trans_eq (mul_one _)
  have h4 : |Real.pi ^ 4 * Real.cos (Real.pi * x)| ≤ Real.pi ^ 4 := by
    rw [abs_mul, abs_of_pos (pow_pos Real.pi_pos 4)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg Real.pi_pos.le 4)).trans_eq
      (mul_one _)
  exact ⟨(abs_mul3_le Real.pi_pos.le zero_le_one h1 (Real.abs_sin_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring),
    (abs_mul3_le (sq_nonneg Real.pi) zero_le_one h2 (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring),
    (abs_mul3_le (pow_nonneg Real.pi_pos.le 4) zero_le_one h4 (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by ring)⟩

private lemma witness_nonlocalOp_bound (x ξ t : ℝ) :
    |nonlocalOp (witnessW 1) witnessS 1 1 witnessVStar x ξ t| ≤ 2 := by
  rw [nonlocalOp_def]
  have hinner : ∀ y : ℝ,
      |∫ η in (-1 : ℝ)..1, witnessW 1 x ξ y η * witnessS (witnessVStar y η t)| ≤ 1 := by
    intro y
    have hcont_i : Continuous (fun η : ℝ ↦ witnessW 1 x ξ y η * witnessS (witnessVStar y η t)) :=
      (continuous_const.mul continuous_gaussianDelta1).mul
        (witnessS_derivs.1.continuous.comp (witnessVStar_xi_derivs y t).1.continuous)
    calc |∫ η in (-1 : ℝ)..1, witnessW 1 x ξ y η * witnessS (witnessVStar y η t)|
        ≤ ∫ η in (-1 : ℝ)..1, |witnessW 1 x ξ y η * witnessS (witnessVStar y η t)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _η in (-1 : ℝ)..1, (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont_i.abs.intervalIntegrable (-1) 1)
            intervalIntegrable_const fun η _ ↦ by
              rw [abs_mul]
              exact (mul_le_mul (witnessW_bound x ξ y η) (witnessS_bound _) (abs_nonneg _)
                (by norm_num)).trans_eq (by ring)
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hcont_outer : Continuous (fun y ↦ ∫ η in (-1 : ℝ)..1,
      witnessW 1 x ξ y η * witnessS (witnessVStar y η t)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y η ↦ witnessW 1 x ξ y η * witnessS (witnessVStar y η t)) ?_ (-1) 1
    have hW_cont : Continuous (fun p : ℝ × ℝ ↦ witnessW 1 x ξ p.1 p.2) := by
      simp_rw [witnessW_one_eq]
      exact ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_fst))).mul continuous_const).mul
        (continuous_gaussianDelta1.comp continuous_snd)
    have hV_cont : Continuous (fun p : ℝ × ℝ ↦ witnessVStar p.1 p.2 t) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).mul continuous_const
    exact hW_cont.mul (witnessS_derivs.1.continuous.comp hV_cont)
  calc |∫ y in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
          witnessW 1 x ξ y η * witnessS (witnessVStar y η t)|
      ≤ ∫ y in (-1 : ℝ)..1, |∫ η in (-1 : ℝ)..1,
          witnessW 1 x ξ y η * witnessS (witnessVStar y η t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _y in (-1 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont_outer.abs.intervalIntegrable (-1) 1)
          intervalIntegrable_const fun y _ ↦ hinner y
    _ = 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

private lemma witness_nonlocalOp_hasDerivAt_t (x ξ t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ nonlocalOp (witnessW 1) witnessS 1 1 witnessVStar x ξ s) d t ∧
      |d| ≤ 1 / 2 := by
  let g : ℝ → ℝ → ℝ → ℝ := fun s y η ↦ witnessW 1 x ξ y η * witnessS (witnessVStar y η s)
  let g' : ℝ → ℝ → ℝ → ℝ := fun s y η ↦
    witnessW 1 x ξ y η * (iteratedDeriv 1 witnessS (witnessVStar y η s) *
      (-(Real.cos (Real.pi * y) * Real.cos (Real.pi * η) * Real.sin s)))
  have hg_cont : ∀ s y : ℝ, Continuous (fun η ↦ g s y η) := fun s y ↦
    (continuous_const.mul continuous_gaussianDelta1).mul
      (witnessS_derivs.1.continuous.comp (witnessVStar_xi_derivs y s).1.continuous)
  have hg'_cont : ∀ s y : ℝ, Continuous (fun η ↦ g' s y η) := fun s y ↦
    (continuous_const.mul continuous_gaussianDelta1).mul
      (((witnessS_derivs.1.continuous_iteratedDeriv 1 (by norm_num)).comp
        (witnessVStar_xi_derivs y s).1.continuous).mul
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).mul continuous_const).neg)
  have hhasDeriv_g : ∀ s y η : ℝ, HasDerivAt (fun u ↦ g u y η) (g' s y η) s := fun s y η ↦ by
    have hS1 : HasDerivAt witnessS (iteratedDeriv 1 witnessS (witnessVStar y η s))
        (witnessVStar y η s) := by
      rw [iteratedDeriv_one]; exact (witnessS_derivs.1.differentiable (by norm_num) _).hasDerivAt
    have hVt : HasDerivAt (fun u ↦ witnessVStar y η u)
        (-(Real.cos (Real.pi * y) * Real.cos (Real.pi * η) * Real.sin s)) s := by
      have h1 := ((witnessVStar_t_derivs y η).1.differentiable (by norm_num) s).hasDerivAt
      rwa [← iteratedDeriv_one, (witnessVStar_t_derivs y η).2.1] at h1
    exact (hS1.comp s hVt).const_mul (witnessW 1 x ξ y η)
  have hg'_bound : ∀ s y η : ℝ, |g' s y η| ≤ 1 / 8 := fun s y η ↦ by
    have hV_b : |-(Real.cos (Real.pi * y) * Real.cos (Real.pi * η) * Real.sin s)| ≤ 1 := by
      rw [abs_neg]
      exact (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (Real.abs_sin_le_one _)).trans_eq (by ring)
    have hinner_nn :
        0 ≤ |iteratedDeriv 1 witnessS (witnessVStar y η s)| *
          |-(Real.cos (Real.pi * y) * Real.cos (Real.pi * η) * Real.sin s)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [g']; rw [abs_mul, abs_mul]
    exact (mul_le_mul (witnessW_bound x ξ y η)
      (mul_le_mul ((witnessS_derivs.2.2.2 _).1) hV_b (abs_nonneg _) (by norm_num))
      hinner_nn (by norm_num)).trans_eq (by ring)
  have hinner_deriv : ∀ y s : ℝ,
      HasDerivAt (fun u ↦ ∫ η in (-1 : ℝ)..1, g u y η) (∫ η in (-1 : ℝ)..1, g' s y η) s := by
    intro y s
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun u η ↦ g u y η) (F' := fun u η ↦ g' u y η) (bound := fun _ ↦ (1 / 8 : ℝ))
      (a := -1) (b := 1) (x₀ := s) univ_mem
      (Eventually.of_forall fun u ↦ (hg_cont u y).aestronglyMeasurable)
      ((hg_cont s y).intervalIntegrable (-1) 1)
      (hg'_cont s y).aestronglyMeasurable
      (ae_of_all _ fun η _ u _ ↦ hg'_bound u y η)
      intervalIntegrable_const
      (ae_of_all _ fun η _ u _ ↦ hhasDeriv_g u y η)
    exact hmain.2
  have hinner_bound : ∀ s y : ℝ, |∫ η in (-1 : ℝ)..1, g' s y η| ≤ 1 / 4 := fun s y ↦ by
    calc |∫ η in (-1 : ℝ)..1, g' s y η|
        ≤ ∫ η in (-1 : ℝ)..1, |g' s y η| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _η in (-1 : ℝ)..1, (1 / 8 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hg'_cont s y).abs.intervalIntegrable (-1) 1)
            intervalIntegrable_const fun η _ ↦ hg'_bound s y η
      _ = 1 / 4 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have houter_cont : ∀ s : ℝ, Continuous (fun y ↦ ∫ η in (-1 : ℝ)..1, g s y η) := fun s ↦ by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y η ↦ g s y η) ?_ (-1) 1
    have hW_cont : Continuous (fun p : ℝ × ℝ ↦ witnessW 1 x ξ p.1 p.2) := by
      simp_rw [witnessW_one_eq]
      exact ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_fst))).mul continuous_const).mul
        (continuous_gaussianDelta1.comp continuous_snd)
    have hV_cont : Continuous (fun p : ℝ × ℝ ↦ witnessVStar p.1 p.2 s) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).mul continuous_const
    exact hW_cont.mul (witnessS_derivs.1.continuous.comp hV_cont)
  have houter_cont' : ∀ s : ℝ, Continuous (fun y ↦ ∫ η in (-1 : ℝ)..1, g' s y η) := fun s ↦ by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y η ↦ g' s y η) ?_ (-1) 1
    have hW_cont : Continuous (fun p : ℝ × ℝ ↦ witnessW 1 x ξ p.1 p.2) := by
      simp_rw [witnessW_one_eq]
      exact ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_fst))).mul continuous_const).mul
        (continuous_gaussianDelta1.comp continuous_snd)
    have hV_cont : Continuous (fun p : ℝ × ℝ ↦ witnessVStar p.1 p.2 s) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).mul continuous_const
    have hVt_cont : Continuous (fun p : ℝ × ℝ ↦
        -(Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.2) * Real.sin s)) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).mul
        continuous_const).neg
    exact hW_cont.mul
      (((witnessS_derivs.1.continuous_iteratedDeriv 1 (by norm_num)).comp hV_cont).mul
        hVt_cont)
  have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun u y ↦ ∫ η in (-1 : ℝ)..1, g u y η)
    (F' := fun u y ↦ ∫ η in (-1 : ℝ)..1, g' u y η)
    (bound := fun _ ↦ (1 / 4 : ℝ)) (a := -1) (b := 1) (x₀ := t) univ_mem
    (Eventually.of_forall fun u ↦ (houter_cont u).aestronglyMeasurable)
    ((houter_cont t).intervalIntegrable (-1) 1)
    (houter_cont' t).aestronglyMeasurable
    (ae_of_all _ fun y _ u _ ↦ hinner_bound u y)
    intervalIntegrable_const
    (ae_of_all _ fun y _ u _ ↦ hinner_deriv y u)
  refine ⟨∫ y in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, g' t y η, houter.2, ?_⟩
  calc |∫ y in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, g' t y η|
      ≤ ∫ y in (-1 : ℝ)..1, |∫ η in (-1 : ℝ)..1, g' t y η| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _y in (-1 : ℝ)..1, (1 / 4 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((houter_cont' t).abs.intervalIntegrable (-1) 1)
          intervalIntegrable_const fun y _ ↦ hinner_bound t y
    _ = 1 / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Explicit joint non-vacuity witness for `IsRegularIMEXSolution` at
`(γ, ν, L_x, L_ξ, T) = (2, 1, 1, 1, 1)` on the non-zero oscillatory solution
`V_*(x, ξ, t) = cos(π x) cos(π ξ) cos(t)` with manufactured globally bounded forcing `witnessG`. -/
theorem isRegularIMEXSolution_witness :
    IsRegularIMEXSolution 2 1 1 1 1 (witnessW 1) witnessS witnessG
      (fun x ξ ↦ witnessVStar x ξ 0) witnessVStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. IsNeuralFieldSolution
    refine ⟨fun x ξ t ↦ ?_, fun x t _ ↦ ?_, fun _ _ ↦ rfl, fun x ξ t _ ↦ ?_⟩
    · dsimp [witnessVStar]; congr 2
      rw [show Real.pi * (x + 2 * 1) = Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · have h1 := (witnessVStar_xi_derivs x t).2.1
      refine ⟨(witnessVStar_xi_derivs x t).1.differentiable (by norm_num) (-1),
        (witnessVStar_xi_derivs x t).1.differentiable (by norm_num) 1, ?_, ?_⟩
      · rw [← iteratedDeriv_one, h1]; simp
      · rw [← iteratedDeriv_one, h1]; simp
    · have hdt : DifferentiableAt ℝ (fun s ↦ witnessVStar x ξ s) t :=
        (witnessVStar_t_derivs x ξ).1.differentiable (by norm_num) t
      have hdxi1 : DifferentiableAt ℝ (fun η ↦ witnessVStar x η t) ξ :=
        (witnessVStar_xi_derivs x t).1.differentiable (by norm_num) ξ
      have hdxi2 : DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ witnessVStar x ζ t) η) ξ := by
        rw [← iteratedDeriv_one]
        exact ((witnessVStar_xi_derivs x t).1.differentiable_iteratedDeriv 1 (by norm_num)) ξ
      refine ⟨hdt, hdxi1, hdxi2, ?_⟩
      have hderiv_t : deriv (fun s ↦ witnessVStar x ξ s) t =
          -(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t) := by
        rw [← iteratedDeriv_one, (witnessVStar_t_derivs x ξ).2.1]
      have hderiv_xi2 : deriv (fun η ↦ deriv (fun ζ ↦ witnessVStar x ζ t) η) ξ =
          -(Real.pi ^ 2 * witnessVStar x ξ t) := by
        simp_rw [← iteratedDeriv_one]
        rw [iteratedDeriv_one, ← iteratedDeriv_succ, (witnessVStar_xi_derivs x t).2.2.1]
        dsimp [witnessVStar]; ring
      rw [hderiv_t, hderiv_xi2]; dsimp [witnessG, witnessVStar]; ring
  · -- 2. IsBoundedNeuralFieldData
    refine ⟨1 / 2, 1, 22, by norm_num, zero_lt_one, by norm_num,
      fun x _ ξ _ y _ η _ ↦ witnessW_bound x ξ y η,
      witnessS_bound,
      fun x _ ξ _ t ↦ ?_⟩
    dsimp [witnessG]
    have hV1 := ((witnessVStar_t_derivs x ξ).2.2.2 t).1
    have hsin : |-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t)| ≤ 1 := by
      rw [abs_neg]
      exact (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (Real.abs_sin_le_one _)).trans_eq (by ring)
    have hpi_sq : 2 + Real.pi ^ 2 ≤ 19 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hterm1 : |(2 + Real.pi ^ 2) * witnessVStar x ξ t| ≤ 19 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul hpi_sq hV1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hterm2 := witness_nonlocalOp_bound x ξ t
    exact (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hsin hterm1)) hterm2).trans (by norm_num))
  · -- 3. W_periodic_y
    intro x ξ y η; simp only [witnessW_one_eq]; congr 2
    rw [show Real.pi * (x - (y + 2 * 1)) = Real.pi * (x - y) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi]
  · -- 4. W derivatives & continuity
    refine ⟨Real.pi, Real.pi ^ 2, 1, 4, Real.pi_pos.le, by positivity, zero_le_one, by norm_num,
      ?_, ?_, ?_⟩
    · intro x _ ξ _ η _
      have hy_fun : (fun y ↦ witnessW 1 x ξ y η) =
          fun y ↦ Real.cos (Real.pi * (x - y)) * (gaussianDelta 1 ξ * gaussianDelta 1 η) := by
        ext y; rw [witnessW_one_eq]; ring
      have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ witnessW 1 x ξ z η)
          (Real.pi * Real.sin (Real.pi * (x - y)) * gaussianDelta 1 ξ * gaussianDelta 1 η) y :=
        fun y ↦ by
          rw [hy_fun]
          have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) y :=
            (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul Real.pi).congr_deriv (by ring)
          exact (hlin.cos.mul_const _).congr_deriv (by ring)
      have h1_eq := iteratedDeriv1_of_forall_hasDerivAt hd1
      have hd2 : ∀ y : ℝ, HasDerivAt
          (fun u ↦ Real.pi * Real.sin (Real.pi * (x - u)) * gaussianDelta 1 ξ * gaussianDelta 1 η)
          (-(Real.pi ^ 2) * Real.cos (Real.pi * (x - y)) *
            gaussianDelta 1 ξ * gaussianDelta 1 η) y :=
        fun y ↦ by
          have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) y :=
            (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul Real.pi).congr_deriv (by ring)
          exact (((hlin.sin.const_mul Real.pi).mul_const _).mul_const _).congr_deriv (by ring)
      have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd1 hd2
      refine ⟨?_, fun y ↦ ?_⟩
      · rw [hy_fun]
        exact (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
          contDiff_const
      · rw [h1_eq, h2_eq]
        have hd_g1 := (gaussianDelta1_derivs ξ).2.2.1; have hd_g2 := (gaussianDelta1_derivs η).2.2.1
        have h1 : |Real.pi * Real.sin (Real.pi * (x - y))| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) Real.pi_pos.le).trans_eq
            (mul_one _)
        have h2 : |-(Real.pi ^ 2) * Real.cos (Real.pi * (x - y))| ≤ Real.pi ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)).trans_eq
            (mul_one _)
        exact ⟨(abs_mul3_le Real.pi_pos.le zero_le_one h1 hd_g1 hd_g2).trans_eq (by ring),
          (abs_mul3_le (sq_nonneg Real.pi) zero_le_one h2 hd_g1 hd_g2).trans_eq (by ring)⟩
    · intro x _ ξ _ y _
      have heta_fun : (fun z ↦ witnessW 1 x ξ y z) =
          fun z ↦ (Real.cos (Real.pi * |x - y|) * gaussianDelta 1 ξ) * gaussianDelta 1 z := by
        ext z; simp [witnessW, axoDendriticKernel_apply, div_one, sub_zero]
      have hd1 : ∀ η : ℝ, HasDerivAt (fun z ↦ witnessW 1 x ξ y z)
          (Real.cos (Real.pi * |x - y|) * gaussianDelta 1 ξ * (-(2 * η) * gaussianDelta 1 η)) η :=
        fun η ↦ by
          rw [heta_fun]; exact ((gaussianDelta1_derivs η).1.const_mul _).congr_deriv (by ring)
      have h1_eq := iteratedDeriv1_of_forall_hasDerivAt hd1
      have hd2 : ∀ η : ℝ, HasDerivAt
          (fun u ↦ Real.cos (Real.pi * |x - y|) * gaussianDelta 1 ξ *
            (-(2 * u) * gaussianDelta 1 u))
          (Real.cos (Real.pi * |x - y|) * gaussianDelta 1 ξ *
            ((4 * η ^ 2 - 2) * gaussianDelta 1 η)) η := fun η ↦ by
        exact ((gaussianDelta1_derivs η).2.1.const_mul _).congr_deriv (by ring)
      have h2_eq := iteratedDeriv2_of_forall_hasDerivAt hd1 hd2
      refine ⟨fun k hk η _ ↦ ?_, ?_, fun η _ ↦ ?_⟩
      · interval_cases k
        · exact (hd1 η).differentiableAt
        · rw [h1_eq]; exact (hd2 η).differentiableAt
      · rw [h2_eq]
        exact (continuous_const.mul (((continuous_const.mul (continuous_pow 2)).sub
          continuous_const).mul continuous_gaussianDelta1)).continuousOn
      · rw [h1_eq, h2_eq]
        have hd0 := (gaussianDelta1_derivs ξ).2.2.1
        exact ⟨(abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) hd0
            (gaussianDelta1_derivs η).2.2.2.1).trans_eq (by ring),
          (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) hd0
            (gaussianDelta1_derivs η).2.2.2.2).trans_eq (by ring)⟩
    · intro x _ ξ _
      refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ ↦ ?_⟩
      · simp only [witnessW_one_eq]
        apply Continuous.continuousOn
        exact continuous_gaussianDelta1.const_mul _
      · have h1_fun : (fun η ↦ iteratedDeriv 1 (fun z ↦ witnessW 1 x ξ z η) y) =
            fun η ↦
              Real.pi * Real.sin (Real.pi * (x - y)) * gaussianDelta 1 ξ * gaussianDelta 1 η := by
          ext η; rw [iteratedDeriv_one]
          have hy_fun : (fun z ↦ witnessW 1 x ξ z η) =
              fun z ↦ Real.cos (Real.pi * (x - z)) * (gaussianDelta 1 ξ * gaussianDelta 1 η) := by
            ext z; rw [witnessW_one_eq]; ring
          rw [hy_fun]
          have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) y :=
            (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul Real.pi).congr_deriv (by ring)
          exact ((hlin.cos.mul_const _).congr_deriv (by ring)).deriv
        rw [h1_fun]
        apply Continuous.continuousOn
        exact continuous_gaussianDelta1.const_mul _
      · have h2_fun : (fun η ↦ iteratedDeriv 2 (fun z ↦ witnessW 1 x ξ z η) y) =
            fun η ↦ -(Real.pi ^ 2) * Real.cos (Real.pi * (x - y)) *
              gaussianDelta 1 ξ * gaussianDelta 1 η := by
          ext η
          have hd1 : ∀ u : ℝ, HasDerivAt (fun z ↦ witnessW 1 x ξ z η)
              (Real.pi * Real.sin (Real.pi * (x - u)) * gaussianDelta 1 ξ * gaussianDelta 1 η) u :=
            fun u ↦ by
              have hy_fun : (fun z ↦ witnessW 1 x ξ z η) =
                  fun z ↦
                    Real.cos (Real.pi * (x - z)) * (gaussianDelta 1 ξ * gaussianDelta 1 η) := by
                ext z; rw [witnessW_one_eq]; ring
              rw [hy_fun]
              have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) u :=
                (((hasDerivAt_const u x).sub (hasDerivAt_id u)).const_mul Real.pi).congr_deriv
                  (by ring)
              exact (hlin.cos.mul_const _).congr_deriv (by ring)
          have hd2 : ∀ u : ℝ, HasDerivAt
              (fun z ↦ Real.pi * Real.sin (Real.pi * (x - z)) *
                gaussianDelta 1 ξ * gaussianDelta 1 η)
              (-(Real.pi ^ 2) * Real.cos (Real.pi * (x - u)) *
                gaussianDelta 1 ξ * gaussianDelta 1 η) u :=
            fun u ↦ by
              have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) u :=
                (((hasDerivAt_const u x).sub (hasDerivAt_id u)).const_mul Real.pi).congr_deriv
                  (by ring)
              exact (((hlin.sin.const_mul Real.pi).mul_const _).mul_const _).congr_deriv (by ring)
          rw [iteratedDeriv2_of_forall_hasDerivAt hd1 hd2]
        rw [h2_fun]
        apply Continuous.continuousOn
        exact continuous_gaussianDelta1.const_mul _
  · -- 5. S derivatives
    exact ⟨1 / 4, 1 / 4, by norm_num, by norm_num, witnessS_derivs.1, witnessS_derivs.2.2.2⟩
  · -- 6. G time derivative
    refine ⟨21, by norm_num, fun x _ ξ _ t _ ↦ ?_⟩
    obtain ⟨dK, hdK, hdK_bound⟩ := witness_nonlocalOp_hasDerivAt_t x ξ t
    have hdSin : HasDerivAt
        (fun s ↦ -(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin s))
        (-witnessVStar x ξ t) t :=
      ((Real.hasDerivAt_sin t).const_mul
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ))).neg
    have hdV : HasDerivAt (fun s ↦ witnessVStar x ξ s)
        (-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t)) t := by
      have h1 := (witnessVStar_t_derivs x ξ).1.differentiable (by norm_num) t |>.hasDerivAt
      rwa [← iteratedDeriv_one, (witnessVStar_t_derivs x ξ).2.1] at h1
    have hdG : HasDerivAt (fun s ↦ witnessG x ξ s)
        (-witnessVStar x ξ t +
          (2 + Real.pi ^ 2) * (-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t)) -
          dK) t :=
      (hdSin.add (hdV.const_mul (2 + Real.pi ^ 2))).sub hdK
    refine ⟨hdG.differentiableAt, ?_⟩
    rw [iteratedDeriv_one, hdG.deriv]
    have hV1 := ((witnessVStar_t_derivs x ξ).2.2.2 t).1
    have hsin : |-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t)| ≤ 1 := by
      rw [abs_neg]
      exact (abs_mul3_le zero_le_one zero_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (Real.abs_sin_le_one _)).trans_eq (by ring)
    have hpi_sq : 2 + Real.pi ^ 2 ≤ 19 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hterm2 : |(2 + Real.pi ^ 2) *
        (-(Real.cos (Real.pi * x) * Real.cos (Real.pi * ξ) * Real.sin t))| ≤ 19 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul hpi_sq hsin (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hV_neg : |-witnessVStar x ξ t| ≤ 1 := by rwa [abs_neg]
    exact (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hV_neg hterm2)) hdK_bound).trans
        (by norm_num))
  · -- 7. V_* regularity and boundary conditions
    refine ⟨1, 1, Real.pi, Real.pi ^ 2, Real.pi, Real.pi ^ 2, Real.pi ^ 4,
      zero_le_one, zero_lt_one, Real.pi_pos.le, by positivity, Real.pi_pos.le, by positivity,
      by positivity, ?_, ?_, ?_, ?_⟩
    · intro x _ ξ _
      exact ⟨(witnessVStar_t_derivs x ξ).1.contDiffOn,
        fun t _ ↦ (witnessVStar_t_derivs x ξ).1.differentiable (by norm_num) t,
        fun t _ ↦ ⟨((witnessVStar_t_derivs x ξ).2.2.2 t).2.1,
          ((witnessVStar_t_derivs x ξ).2.2.2 t).2.2⟩⟩
    · intro ξ _ t _
      exact ⟨(witnessVStar_x_derivs ξ t).1, (witnessVStar_x_derivs ξ t).2.2.2⟩
    · intro t _
      refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · have hfun : (fun η ↦ iteratedDeriv 1 (fun z ↦ witnessVStar z η t) x) =
            fun η ↦
              -(Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * η) * Real.cos t) := by
          ext η; rw [(witnessVStar_x_derivs η t).2.1]
        rw [hfun]
        apply Continuous.continuousOn
        exact (((Real.continuous_cos.comp
          (continuous_id.const_mul Real.pi)).const_mul _).mul_const _).neg
      · have hfun : (fun η ↦ iteratedDeriv 2 (fun z ↦ witnessVStar z η t) x) =
            fun η ↦ -(Real.pi ^ 2 * Real.cos (Real.pi * x) *
              Real.cos (Real.pi * η) * Real.cos t) := by
          ext η; rw [(witnessVStar_x_derivs η t).2.2.1]
        rw [hfun]
        apply Continuous.continuousOn
        exact (((Real.continuous_cos.comp
          (continuous_id.const_mul Real.pi)).const_mul _).mul_const _).neg
    · intro x _ t _
      refine ⟨(witnessVStar_xi_derivs x t).1.contDiffOn,
        fun k hk ξ _ ↦ ?_,
        fun ξ _ ↦ (witnessVStar_xi_derivs x t).2.2.2.2.2 ξ, ?_, ?_⟩
      · interval_cases k
        · rw [iteratedDeriv_zero]
          exact (witnessVStar_xi_derivs x t).1.differentiable (by norm_num) ξ
        · exact ((witnessVStar_xi_derivs x t).1.differentiable_iteratedDeriv 1 (by norm_num)) ξ
        · exact ((witnessVStar_xi_derivs x t).1.differentiable_iteratedDeriv 2 (by norm_num)) ξ
      · rw [(witnessVStar_xi_derivs x t).2.2.2.1]; simp
      · rw [(witnessVStar_xi_derivs x t).2.2.2.1]; simp

/-- Non-vacuous instantiation of `imex_convergence_lt` at `n_x = 2` on the non-zero oscillatory
solution `witnessVStar` (`witnessVStar 0 0 0 = 1 ≠ 0`), where `ζ(2) = 1 < 2 = γ`. -/
theorem witness_imex_convergence_lt :
    ∃ C_tau C_h : ℝ, 0 < C_tau ∧ 0 ≤ C_h ∧
      ∀ {n_ξ n_t : ℕ}, 2 ≤ n_ξ →
        ∀ {V : ℕ → Matrix (Fin n_ξ) (Fin 2) ℝ},
          IsIMEXSequence 2 1 (stepT 1 n_t) 1 1 n_ξ 2 (witnessW 1) witnessS
            (gridInput 1 1 (stepT 1 n_t) n_ξ 2 witnessG)
            (exactGridMatrix 1 1 1 n_ξ 2 n_t witnessVStar 0) V →
          ∀ {n : ℕ}, n ≤ n_t →
            gridMaxNorm (V n - exactGridMatrix 1 1 1 n_ξ 2 n_t witnessVStar n) ≤
              C_tau * stepT 1 n_t + C_h * meshSize 1 1 n_ξ 2 ^ 2 := by
  have hS1 : ∀ u : ℝ, |iteratedDeriv 1 witnessS u| ≤ 1 / 4 :=
    fun u ↦ (witnessS_derivs.2.2.2 u).1
  obtain ⟨C_tau, C_h, hCtau, hCh, hconv⟩ := imex_convergence_lt isRegularIMEXSolution_witness
    zero_lt_two zero_le_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x _ ξ _ y _ η _ ↦ witnessW_bound x ξ y η) hS1
  have hzeta : imexLipschitzRate 1 1 (1 / 2) (1 / 4) 2 = 1 := by
    rw [imexLipschitzRate_def]; norm_num
  refine ⟨C_tau, C_h, hCtau, hCh, fun {n_ξ n_t} hnξ {V} hV {n} hnt ↦ ?_⟩
  have h := hconv (by omega : 1 ≤ 2) hnξ (by linarith : imexLipschitzRate 1 1 (1 / 2) (1 / 4) 2 < 2)
    hV hnt
  rwa [hzeta, show (1 : ℝ) / (2 - 1) = 1 by norm_num, one_mul] at h

end NonVacuityWitness

end Papers.arxiv_2003_12761
