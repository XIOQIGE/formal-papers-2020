module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziliang Lyu, Xiangru Xu, Yiguang Hong,
   "Small-Gain Theorem for Safety Verification of Interconnected Systems", arXiv:2011.09173
   (v1), https://arxiv.org/abs/2011.09173v1, DOI:
   https://doi.org/10.1016/j.automatica.2022.110178. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Analysis.ODE.GlobalRay
public import Papers.arxiv_2011_09173.SmallGain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section IV Example 1, Boundary Counterexamples, and Planar Non-Vacuity Witness

Formalization of Section IV Example 1 of *Small-Gain Theorem for Safety Verification of
Interconnected Systems* (`arXiv:2011.09173v1`), together with constructive counterexamples
demonstrating why the paper's `|hᵢ|` formulation in Eqs. `(10)–(11)` and Example 1 must be
repaired with `max 0 (-hᵢ)` (`IsInterconnectedISSfSubsystems`) and a non-vacuous planar witness
satisfying the repaired hypotheses and global forward robust invariance.

## Main declarations

- `example1Field₁`, `example1Field₂`, `example1Phi₁`, `example1Phi₂`, `example1Gamma₁`,
  `example1Gamma₂`, `example1Alpha` (with `example1Field₁_def`, `example1Field₂_def`,
  `example1Phi₁_def`, `example1Phi₂_def`, `example1Gamma₁_def`, `example1Gamma₂_def`,
  `example1Alpha_def`): vector fields, gain functions, and decay rate of Example 1.
- `example1_smallGain_condition`: class-$\mathcal{K}_\infty$ / class-$\mathcal{K}$ regularity and
  the small-gain inequality `example1Phi₁ (example1Phi₂ r) = 0.6144 r < r` for `r > 0`.
- `example1_abs_barrier_conditions`: verification of the paper's `|hᵢ|` barrier inequalities
  for Example 1.
- `example1_exit_counterexample`: proof that Example 1 admits a global unforced trajectory from
  `(0, 3π/2) ∈ safetySet (fun x ↦ min x.1 x.2) 0`, exits `safetySet` immediately on every
  `(0, T)`, and refutes `IsInvariantUnderInputOn`.
- `thm2_literal_abs_exit_counterexample`: planar linear system satisfying the literal `|hᵢ|`
  conditions `(10)–(11)` and small-gain condition `(13)` whose explicit global trajectory from
  `(0, 10)` exits `{x | min (φ x.1) x.2 ≥ 0}` immediately for every `StrictMono φ` with `φ 0 = 0`,
  refuting `IsInvariantUnderInputOn`.
- `repaired_smallGain_planar_witness`: concrete nonlinear planar interconnected system satisfying
  `IsInterconnectedISSfSubsystems`, the small-gain condition, global forward existence on
  `[0, ∞)`, and global forward robust invariance under `thm2_repaired_smallGain_invariant` with
  explicit composite barrier `h x = min (φ x.1) x.2`.

## Source correspondence (`arXiv:2011.09173v1`,
`main-source-arxiv.tex`)

- Section IV, Example 1: `example1Field₁`, `example1Field₂`, `example1_smallGain_condition`,
  `example1_abs_barrier_conditions`, `example1_exit_counterexample`.
- Theorem 2 (, Eqs. `(10)–(13)`, `(15)`) boundary repair & joint
  non-vacuity: `thm2_literal_abs_exit_counterexample`, `repaired_smallGain_planar_witness`.
-/

public section

open Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2011_09173

/-! ## Section IV, Example 1 -/

noncomputable section

/-- First subsystem vector field $\dot{x}_1 = -x_1 - 0.24 x_2 \sin(x_1 - x_2) - 0.5 u_1^3$ of
Example 1. -/
@[expose] def example1Field₁ (x₁ x₂ u₁ : ℝ) : ℝ :=
  -x₁ - (6 / 25 : ℝ) * x₂ * Real.sin (x₁ - x₂) - (1 / 2 : ℝ) * u₁ ^ 3

/-- Definitional equality for `example1Field₁`. -/
theorem example1Field₁_def (x₁ x₂ u₁ : ℝ) :
    example1Field₁ x₁ x₂ u₁ =
      -x₁ - (6 / 25 : ℝ) * x₂ * Real.sin (x₁ - x₂) - (1 / 2 : ℝ) * u₁ ^ 3 := rfl

/-- Second subsystem vector field $\dot{x}_2 = -x_2 - 0.16 x_1 \sin(x_2 - x_1) - 0.5 u_2$ of
Example 1. -/
@[expose] def example1Field₂ (x₁ x₂ u₂ : ℝ) : ℝ :=
  -x₂ - (4 / 25 : ℝ) * x₁ * Real.sin (x₂ - x₁) - (1 / 2 : ℝ) * u₂

/-- Definitional equality for `example1Field₂`. -/
theorem example1Field₂_def (x₁ x₂ u₂ : ℝ) :
    example1Field₂ x₁ x₂ u₂ =
      -x₂ - (4 / 25 : ℝ) * x₁ * Real.sin (x₂ - x₁) - (1 / 2 : ℝ) * u₂ := rfl

/-- Interconnection gain $\phi_1(r) = 0.96 r$ of Example 1. -/
@[expose] def example1Phi₁ (r : ℝ) : ℝ :=
  (24 / 25 : ℝ) * r

/-- Definitional equality for `example1Phi₁`. -/
theorem example1Phi₁_def (r : ℝ) : example1Phi₁ r = (24 / 25 : ℝ) * r := rfl

/-- Interconnection gain $\phi_2(r) = 0.64 r$ of Example 1. -/
@[expose] def example1Phi₂ (r : ℝ) : ℝ :=
  (16 / 25 : ℝ) * r

/-- Definitional equality for `example1Phi₂`. -/
theorem example1Phi₂_def (r : ℝ) : example1Phi₂ r = (16 / 25 : ℝ) * r := rfl

/-- Input gain $\gamma_1(r) = 2 r^3$ of Example 1. -/
@[expose] def example1Gamma₁ (r : ℝ) : ℝ :=
  2 * r ^ 3

/-- Definitional equality for `example1Gamma₁`. -/
theorem example1Gamma₁_def (r : ℝ) : example1Gamma₁ r = 2 * r ^ 3 := rfl

/-- Input gain $\gamma_2(r) = 2 r$ of Example 1. -/
@[expose] def example1Gamma₂ (r : ℝ) : ℝ :=
  2 * r

/-- Definitional equality for `example1Gamma₂`. -/
theorem example1Gamma₂_def (r : ℝ) : example1Gamma₂ r = 2 * r := rfl

/-- Linear decay rate $\alpha_1(s) = \alpha_2(s) = 0.5 s$ of Example 1. -/
@[expose] def example1Alpha (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s

/-- Definitional equality for `example1Alpha`. -/
theorem example1Alpha_def (s : ℝ) : example1Alpha s = (1 / 2 : ℝ) * s := rfl

end

private lemma isClassKInf_linear {c : ℝ} (hc : 0 < c) : ODE.IsClassKInf (fun r : ℝ ↦ c * r) := by
  refine ⟨⟨(continuous_const.mul continuous_id).continuousOn, by simp, ?_⟩, ?_⟩
  · intro a _ b _ hab
    exact mul_lt_mul_of_pos_left hab hc
  · exact tendsto_id.const_mul_atTop hc

private lemma isExtendedClassK_linear {c : ℝ} (hc : 0 < c) :
    IsExtendedClassK (fun s : ℝ ↦ c * s) :=
  ⟨continuous_const.mul continuous_id, by simp,
    fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc⟩

/-- **Example 1 (Gain Regularity & Small-Gain Condition)**: $\phi_1, \phi_2 \in \mathcal{K}_\infty$,
$\gamma_1, \gamma_2 \in \mathcal{K}$, and $\phi_1(\phi_2(r)) = 0.6144 r < r$ for all $r > 0$. -/
theorem example1_smallGain_condition :
    ODE.IsClassKInf example1Phi₁ ∧ ODE.IsClassKInf example1Phi₂ ∧
      ODE.IsClassK example1Gamma₁ ∧ ODE.IsClassK example1Gamma₂ ∧
      ∀ r > 0, example1Phi₁ (example1Phi₂ r) < r := by
  refine ⟨isClassKInf_linear (by norm_num), isClassKInf_linear (by norm_num), ?_,
    (isClassKInf_linear (by norm_num)).isClassK, fun r hr ↦ ?_⟩
  · refine ⟨(continuous_const.mul (continuous_id.pow 3)).continuousOn,
      by simp [example1Gamma₁], ?_⟩
    intro a ha _ _ hab
    dsimp [example1Gamma₁]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab (mem_Ici.mp ha) (by norm_num)) zero_lt_two
  · dsimp [example1Phi₁, example1Phi₂]
    linarith

/-- **Example 1 (Literal `|hᵢ|` Barrier Inequalities)**: along $h_1(x_1) = x_1$ and
$h_2(x_2) = x_2$, Example 1 satisfies the paper's absolute-value barrier conditions
$x_1 \le -\max\{0.96 |x_2|, 2 |u_1|^3\} \implies \dot{x}_1 \ge -0.5 x_1$ and
$x_2 \le -\max\{0.64 |x_1|, 2 |u_2|\} \implies \dot{x}_2 \ge -0.5 x_2$. -/
theorem example1_abs_barrier_conditions :
    (∀ x₁ x₂ u₁ : ℝ,
      x₁ ≤ -max (example1Phi₁ |x₂|) (example1Gamma₁ |u₁|) →
        -example1Alpha x₁ ≤ deriv id x₁ * example1Field₁ x₁ x₂ u₁) ∧
    (∀ x₁ x₂ u₂ : ℝ,
      x₂ ≤ -max (example1Phi₂ |x₁|) (example1Gamma₂ |u₂|) →
        -example1Alpha x₂ ≤ deriv id x₂ * example1Field₂ x₁ x₂ u₂) := by
  refine ⟨fun x₁ x₂ u₁ hle ↦ ?_, fun x₁ x₂ u₂ hle ↦ ?_⟩
  · rw [deriv_id, one_mul]
    have h1 : x₁ ≤ -(24 / 25 : ℝ) * |x₂| := by
      have hm : (24 / 25 : ℝ) * |x₂| ≤ max (example1Phi₁ |x₂|) (example1Gamma₁ |u₁|) :=
        le_max_left _ _
      linarith
    have h1' : (1 / 4 : ℝ) * x₁ ≤ -(6 / 25 : ℝ) * |x₂| := by linarith
    have h2 : x₁ ≤ -2 * |u₁| ^ 3 := by
      have hm : 2 * |u₁| ^ 3 ≤ max (example1Phi₁ |x₂|) (example1Gamma₁ |u₁|) := le_max_right _ _
      linarith
    have h2' : (1 / 4 : ℝ) * x₁ ≤ -(1 / 2 : ℝ) * |u₁| ^ 3 := by linarith
    have hsin : x₂ * Real.sin (x₁ - x₂) ≤ |x₂| := by
      have habs : |x₂ * Real.sin (x₁ - x₂)| ≤ |x₂| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x₂) (Real.abs_sin_le_one _)
      exact (le_abs_self _).trans habs
    have hsin_scaled : -(6 / 25 : ℝ) * |x₂| ≤ -(6 / 25 : ℝ) * x₂ * Real.sin (x₁ - x₂) := by
      have hmul := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 6 / 25)
      linarith
    have hu3 : u₁ ^ 3 ≤ |u₁| ^ 3 := by
      rw [show u₁ ^ 3 = u₁ * u₁ ^ 2 by ring, show |u₁| ^ 3 = |u₁| * |u₁| ^ 2 by ring, sq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self u₁) (sq_nonneg u₁)
    dsimp [example1Alpha, example1Field₁]
    linarith
  · rw [deriv_id, one_mul]
    have h1 : x₂ ≤ -(16 / 25 : ℝ) * |x₁| := by
      have hm : (16 / 25 : ℝ) * |x₁| ≤ max (example1Phi₂ |x₁|) (example1Gamma₂ |u₂|) :=
        le_max_left _ _
      linarith
    have h1' : (1 / 4 : ℝ) * x₂ ≤ -(4 / 25 : ℝ) * |x₁| := by linarith
    have h2 : x₂ ≤ -2 * |u₂| := by
      have hm : 2 * |u₂| ≤ max (example1Phi₂ |x₁|) (example1Gamma₂ |u₂|) := le_max_right _ _
      linarith
    have h2' : (1 / 4 : ℝ) * x₂ ≤ -(1 / 2 : ℝ) * |u₂| := by linarith
    have hsin : x₁ * Real.sin (x₂ - x₁) ≤ |x₁| := by
      have habs : |x₁ * Real.sin (x₂ - x₁)| ≤ |x₁| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x₁) (Real.abs_sin_le_one _)
      exact (le_abs_self _).trans habs
    have hsin_scaled : -(4 / 25 : ℝ) * |x₁| ≤ -(4 / 25 : ℝ) * x₁ * Real.sin (x₂ - x₁) := by
      have hmul := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 4 / 25)
      linarith
    have hu : u₂ ≤ |u₂| := le_abs_self u₂
    dsimp [example1Alpha, example1Field₂]
    linarith

private lemma exists_neg_first_coord_of_deriv_neg {f : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hx₀_fst : x₀.1 = 0)
    (hf_neg : (f x₀ (0, 0)).1 < 0)
    {x : ℝ → ℝ × ℝ} (hx : IsControlledODESolOn f (fun _ ↦ (0, 0)) 0 (Ico 0 T) x₀ x) :
    ∃ t ∈ Ioo 0 T, (x t).1 < 0 := by
  have hd : HasDerivWithinAt x (f x₀ (0, 0)) (Ico 0 T) 0 := by
    simpa only [hx.2.1] using hx.2.2 0 ⟨le_rfl, hT⟩
  have hd1 : HasDerivWithinAt (fun s ↦ (x s).1) (f x₀ (0, 0)).1 (Ico 0 T) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have hmono : HasDerivWithinAt (fun s ↦ (x s).1) (f x₀ (0, 0)).1 (Ioo 0 T) 0 :=
    hd1.mono fun _ hs ↦ ⟨hs.1.le, hs.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at hmono
  have hsl : Tendsto (slope (fun s ↦ (x s).1) 0) (𝓝[Ioo 0 T] 0) (𝓝 (f x₀ (0, 0)).1) :=
    hmono.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs, hs.1.ne'⟩)
  have hne : (𝓝[Ioo 0 T] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hT]
    infer_instance
  obtain ⟨t, ht_slope, ht_mem⟩ :=
    ((hsl.eventually (Iio_mem_nhds hf_neg)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht_mem.1, zero_mul, hx.2.1, hx₀_fst, sub_zero]
    at ht_slope
  exact ⟨t, ht_mem, ht_slope⟩

private lemma exists_global_example1_zeroInput (x₀ : ℝ × ℝ) (hx₀ : ‖x₀‖ ≤ 6) :
    ∃ x : ℝ → ℝ × ℝ,
      IsControlledODESolOn (interconnectedField example1Field₁ example1Field₂)
        (fun _ ↦ (0, 0)) 0 (Ici 0) x₀ x := by
  let v : ℝ × ℝ → ℝ × ℝ := fun z ↦ interconnectedField example1Field₁ example1Field₂ z (0, 0)
  have hv_cd : ContDiff ℝ 1 v := by
    have hsin1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.sin (z.1 - z.2)) :=
      Real.contDiff_sin.comp (contDiff_fst.sub contDiff_snd)
    have hsin2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.sin (z.2 - z.1)) :=
      Real.contDiff_sin.comp (contDiff_snd.sub contDiff_fst)
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (v z).1) := by
      have heq : (fun z : ℝ × ℝ ↦ (v z).1) =
          fun z ↦ -z.1 - (6 / 25 : ℝ) * z.2 * Real.sin (z.1 - z.2) := by
        ext z
        dsimp only [v]
        rw [interconnectedField_apply]
        dsimp [example1Field₁]
        ring
      rw [heq]
      exact contDiff_fst.neg.sub ((contDiff_const.mul contDiff_snd).mul hsin1)
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (v z).2) := by
      have heq : (fun z : ℝ × ℝ ↦ (v z).2) =
          fun z ↦ -z.2 - (4 / 25 : ℝ) * z.1 * Real.sin (z.2 - z.1) := by
        ext z
        dsimp only [v]
        rw [interconnectedField_apply]
        dsimp [example1Field₂]
        ring
      rw [heq]
      exact contDiff_snd.neg.sub ((contDiff_const.mul contDiff_fst).mul hsin2)
    exact h1.prodMk h2
  let V : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  let V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hV' : ∀ z ∈ (univ : Set (ℝ × ℝ)), HasFDerivAt V (V' z) z := fun z _ ↦ by
    have hd1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2
    have hd2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2
    exact (hd1.add hd2).congr_fderiv (by simp [V'])
  have hdiss : ∀ z ∈ (univ : Set (ℝ × ℝ)), V' z (v z) ≤ 0 := fun z _ ↦ by
    have heval : V' z (v z) =
        -2 * z.1 ^ 2 - 2 * z.2 ^ 2 - (4 / 25 : ℝ) * z.1 * z.2 * Real.sin (z.1 - z.2) := by
      simp only [V', v, add_apply, smul_apply, smul_eq_mul]
      rw [interconnectedField_apply]
      dsimp [example1Field₁, example1Field₂]
      have hsin_neg : Real.sin (z.2 - z.1) = -Real.sin (z.1 - z.2) := by
        rw [show z.2 - z.1 = -(z.1 - z.2) by ring, Real.sin_neg]
      rw [hsin_neg]
      ring
    rw [heval]
    have habs_sin : |z.1 * z.2 * Real.sin (z.1 - z.2)| ≤ |z.1| * |z.2| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg z.1) (abs_nonneg z.2))
        (Real.abs_sin_le_one _)
    have hamgm : 2 * (|z.1| * |z.2|) ≤ z.1 ^ 2 + z.2 ^ 2 := by
      nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
    have hbound : -(4 / 25 : ℝ) * z.1 * z.2 * Real.sin (z.1 - z.2) ≤
        (2 / 25 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by
      have h1 : -(z.1 * z.2 * Real.sin (z.1 - z.2)) ≤ |z.1 * z.2 * Real.sin (z.1 - z.2)| :=
        neg_le_abs _
      linarith
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hsub : {z ∈ (univ : Set (ℝ × ℝ)) | V z ≤ V x₀} ⊆ Metric.closedBall (0 : ℝ × ℝ) 9 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hx₀_1 : |x₀.1| ≤ 6 := by
      simpa only [Real.norm_eq_abs] using (norm_fst_le x₀).trans hx₀
    have hx₀_2 : |x₀.2| ≤ 6 := by
      simpa only [Real.norm_eq_abs] using (norm_snd_le x₀).trans hx₀
    have hVx₀ : V x₀ ≤ 72 := by
      dsimp [V]
      nlinarith [sq_abs x₀.1, sq_abs x₀.2, abs_nonneg x₀.1, abs_nonneg x₀.2]
    have hVz : z.1 ^ 2 + z.2 ^ 2 ≤ 72 := hz.2.trans hVx₀
    have hz1 : |z.1| ≤ 9 := by
      by_contra hgt
      have hlt := not_le.mp hgt
      nlinarith [sq_abs z.1, sq_nonneg z.2]
    have hz2 : |z.2| ≤ 9 := by
      by_contra hgt
      have hlt := not_le.mp hgt
      nlinarith [sq_abs z.2, sq_nonneg z.1]
    exact ⟨hz1, hz2⟩
  obtain ⟨x, hx, _, _, _⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ hv_cd.locallyLipschitz.locallyLipschitzOn (isCompact_closedBall 0 9)
    (subset_univ _) (mem_univ x₀) hsub hV' hdiss
  exact ⟨x, hx.continuousOn, hx.apply_zero, fun t ht ↦ hx.hasDerivWithinAt ht⟩

/-- **Example 1 Exit Counterexample**: under zero input $u \equiv (0, 0)$, the initial state
$x_0 = (0, 3\pi/2)$ lies on the boundary of Example 1's composite safety set
$\mathcal{S} = \{(x_1, x_2) : \min\{x_1, x_2\} \ge 0\}$ and admits a global trajectory on
$[0, \infty)$, yet $\dot{x}_1(0) = -9\pi/25 < 0$, so every trajectory starting at $x_0$ exits
$\mathcal{S}$ immediately on every interval $(0, T)$ and `IsInvariantUnderInputOn` fails. -/
theorem example1_exit_counterexample :
    let x₀ : ℝ × ℝ := (0, 3 * Real.pi / 2)
    let h : ℝ × ℝ → ℝ := fun x ↦ min x.1 x.2
    x₀ ∈ safetySet h 0 ∧
      (∃ x : ℝ → ℝ × ℝ,
        IsControlledODESolOn (interconnectedField example1Field₁ example1Field₂)
          (fun _ ↦ (0, 0)) 0 (Ici 0) x₀ x ∧
        ∃ t ∈ Ici (0 : ℝ), x t ∉ safetySet h 0) ∧
      ¬ IsInvariantUnderInputOn (interconnectedField example1Field₁ example1Field₂)
        (fun _ ↦ (0, 0)) 0 (Ici 0) (safetySet h 0) ∧
      ∀ T > 0, ∀ x : ℝ → ℝ × ℝ,
        IsControlledODESolOn (interconnectedField example1Field₁ example1Field₂)
          (fun _ ↦ (0, 0)) 0 (Ico 0 T) x₀ x →
        ∃ t ∈ Ioo 0 T, x t ∉ safetySet h 0 := by
  intro x₀ h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx₀_mem : x₀ ∈ safetySet h 0 := by
    rw [mem_safetySet_iff]
    dsimp [h, x₀]
    rw [min_eq_left (by positivity), add_zero]
  have hexit : ∀ T > 0, ∀ x : ℝ → ℝ × ℝ,
      IsControlledODESolOn (interconnectedField example1Field₁ example1Field₂)
        (fun _ ↦ (0, 0)) 0 (Ico 0 T) x₀ x →
      ∃ t ∈ Ioo 0 T, x t ∉ safetySet h 0 := by
    intro T hT x hx
    have hf_val : (interconnectedField example1Field₁ example1Field₂ x₀ (0, 0)).1 =
        -(9 * Real.pi / 25) := by
      rw [interconnectedField_apply]
      dsimp [example1Field₁, x₀]
      have hsin : Real.sin (0 - 3 * Real.pi / 2) = 1 := by
        rw [show (0 : ℝ) - 3 * Real.pi / 2 = Real.pi / 2 - 2 * Real.pi by ring,
          Real.sin_sub_two_pi, Real.sin_pi_div_two]
      rw [hsin]
      ring
    have hf_neg : (interconnectedField example1Field₁ example1Field₂ x₀ (0, 0)).1 < 0 := by
      rw [hf_val]
      linarith
    obtain ⟨t, ht, hxt⟩ := exists_neg_first_coord_of_deriv_neg hT rfl hf_neg hx
    refine ⟨t, ht, ?_⟩
    rw [mem_safetySet_iff, not_le]
    dsimp [h]
    linarith [min_le_left (x t).1 (x t).2]
  have hx₀_norm : ‖x₀‖ ≤ 6 := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [x₀]
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    rw [abs_zero, abs_of_pos (by positivity)]
    exact ⟨by norm_num, by linarith⟩
  obtain ⟨x_glob, hx_glob⟩ := exists_global_example1_zeroInput x₀ hx₀_norm
  obtain ⟨t₁, ht₁, ht₁_out⟩ := hexit 1 zero_lt_one x_glob (hx_glob.mono Ico_subset_Ici_self)
  refine ⟨hx₀_mem, ⟨x_glob, hx_glob, t₁, ht₁.1.le, ht₁_out⟩, fun hinv ↦ ?_, hexit⟩
  exact ht₁_out (hinv x₀ hx₀_mem x_glob hx_glob t₁ ht₁.1.le)

/-! ## Literal `|hᵢ|` Counterexample & Repaired Planar Non-Vacuity Witness -/

/-- **Theorem 2 Literal `|hᵢ|` Counterexample**: for the linear system
$\dot{x}_1 = -2x_1 - \tfrac{1}{2}x_2$, $\dot{x}_2 = -x_2$ with $h_1(x_1) = x_1$, $h_2(x_2) = x_2$,
$\alpha_i(s) = s$, $\phi_i(r) = \tfrac{1}{2} r$, and $\gamma_i(r) = r$, both absolute-value barrier
inequalities and the two-sided small-gain condition hold globally, yet for **every** strictly
increasing $\varphi : \mathbb{R} \to \mathbb{R}$ with $\varphi(0) = 0$, the explicit global
trajectory from `x₀ = (0, 10)` exits $\{x \in \mathbb{R}^2 : \min\{\varphi(x_1), x_2\} \ge 0\}$
immediately on every `(0, T)` and refutes `IsInvariantUnderInputOn`. -/
theorem thm2_literal_abs_exit_counterexample :
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ _ ↦ -2 * x₁ - (1 / 2 : ℝ) * x₂
    let f₂ : ℝ → ℝ → ℝ → ℝ := fun _ x₂ _ ↦ -x₂
    let ϕ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r
    (∀ x₁ x₂ u₁ : ℝ, x₁ ≤ -max (ϕ |x₂|) |u₁| → -x₁ ≤ deriv id x₁ * f₁ x₁ x₂ u₁) ∧
    (∀ x₁ x₂ u₂ : ℝ, x₂ ≤ -max (ϕ |x₁|) |u₂| → -x₂ ≤ deriv id x₂ * f₂ x₁ x₂ u₂) ∧
    (∀ r < 0, r < ϕ (ϕ r)) ∧
    (∀ r > 0, ϕ (ϕ r) < r) ∧
    ∀ φ : ℝ → ℝ, StrictMono φ → φ 0 = 0 →
      let x₀ : ℝ × ℝ := (0, 10)
      let h : ℝ × ℝ → ℝ := fun x ↦ min (φ x.1) x.2
      x₀ ∈ safetySet h 0 ∧
        (∃ x : ℝ → ℝ × ℝ,
          IsControlledODESolOn (interconnectedField f₁ f₂) (fun _ ↦ (0, 0)) 0 (Ici 0) x₀ x ∧
          ∃ t ∈ Ici (0 : ℝ), x t ∉ safetySet h 0) ∧
        ¬ IsInvariantUnderInputOn (interconnectedField f₁ f₂) (fun _ ↦ (0, 0)) 0 (Ici 0)
          (safetySet h 0) ∧
        ∀ T > 0, ∀ x : ℝ → ℝ × ℝ,
          IsControlledODESolOn (interconnectedField f₁ f₂) (fun _ ↦ (0, 0)) 0 (Ico 0 T) x₀ x →
          ∃ t ∈ Ioo 0 T, x t ∉ safetySet h 0 := by
  intro f₁ f₂ ϕ
  refine ⟨fun x₁ x₂ u₁ hle ↦ ?_, fun x₁ x₂ _ _ ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_,
    fun φ hφ_mono hφ_zero ↦ ?_⟩
  · rw [deriv_id, one_mul]
    have h1 : x₁ ≤ -(1 / 2 : ℝ) * |x₂| := by
      have hm : (1 / 2 : ℝ) * |x₂| ≤ max (ϕ |x₂|) |u₁| := le_max_left _ _
      linarith
    have hx₂ : x₂ ≤ |x₂| := le_abs_self x₂
    dsimp [f₁]
    linarith
  · rw [deriv_id, one_mul]
  · dsimp [ϕ]
    linarith
  · dsimp [ϕ]
    linarith
  · intro x₀ h
    have hx₀_mem : x₀ ∈ safetySet h 0 := by
      rw [mem_safetySet_iff]
      dsimp [h, x₀]
      rw [hφ_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 10), add_zero]
    let sol : ℝ → ℝ × ℝ := fun t ↦
      (-5 * (Real.exp (-t) - Real.exp (-2 * t)), 10 * Real.exp (-t))
    have hsol : IsControlledODESolOn (interconnectedField f₁ f₂)
        (fun _ ↦ (0, 0)) 0 (Ici 0) x₀ sol := by
      have hderiv : ∀ t : ℝ, HasDerivAt sol (interconnectedField f₁ f₂ (sol t) (0, 0)) t :=
        fun t ↦ by
        have hd_neg1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        have hd_neg2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
            simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
          exact ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun s : ℝ ↦ (sol s).1)
            (interconnectedField f₁ f₂ (sol t) (0, 0)).1 t := by
          have h1 := (hd_neg1.sub hd_neg2).const_mul (-5 : ℝ)
          refine h1.congr_deriv ?_
          rw [interconnectedField_apply]
          dsimp [f₁, sol]
          ring
        have hd2 : HasDerivAt (fun s : ℝ ↦ (sol s).2)
            (interconnectedField f₁ f₂ (sol t) (0, 0)).2 t := by
          have h2 := hd_neg1.const_mul (10 : ℝ)
          refine h2.congr_deriv ?_
          rw [interconnectedField_apply]
          dsimp [f₂, sol]
          ring
        exact hd1.prodMk hd2
      have h0 : sol 0 = x₀ := by
        dsimp [sol, x₀]
        simp
      exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
        h0, fun t _ ↦ (hderiv t).hasDerivWithinAt⟩
    have hsol1_out : sol 1 ∉ safetySet h 0 := by
      rw [mem_safetySet_iff, not_le]
      dsimp [h, sol]
      have hexp_lt : Real.exp (-2 * (1 : ℝ)) < Real.exp (-(1 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hfst_neg : -5 * (Real.exp (-(1 : ℝ)) - Real.exp (-2 * (1 : ℝ))) < 0 := by linarith
      have hφ_neg : φ (-5 * (Real.exp (-(1 : ℝ)) - Real.exp (-2 * (1 : ℝ)))) < 0 := by
        rw [← hφ_zero]
        exact hφ_mono hfst_neg
      linarith [min_le_left (φ (-5 * (Real.exp (-(1 : ℝ)) - Real.exp (-2 * (1 : ℝ)))))
        (10 * Real.exp (-(1 : ℝ)))]
    have hexit : ∀ T > 0, ∀ x : ℝ → ℝ × ℝ,
        IsControlledODESolOn (interconnectedField f₁ f₂) (fun _ ↦ (0, 0)) 0 (Ico 0 T) x₀ x →
        ∃ t ∈ Ioo 0 T, x t ∉ safetySet h 0 := by
      intro T hT x hx
      have hf_neg : (interconnectedField f₁ f₂ x₀ (0, 0)).1 < 0 := by
        rw [interconnectedField_apply]
        dsimp [f₁, x₀]
        norm_num
      obtain ⟨t, ht, hxt⟩ := exists_neg_first_coord_of_deriv_neg hT rfl hf_neg hx
      refine ⟨t, ht, ?_⟩
      rw [mem_safetySet_iff, not_le]
      dsimp [h]
      have hφ_neg : φ (x t).1 < 0 := by
        rw [← hφ_zero]
        exact hφ_mono hxt
      linarith [min_le_left (φ (x t).1) (x t).2]
    refine ⟨hx₀_mem, ⟨sol, hsol, 1, zero_le_one, hsol1_out⟩, fun hinv ↦ ?_, hexit⟩
    exact hsol1_out (hinv x₀ hx₀_mem sol hsol 1 zero_le_one)

/-- **Repaired Theorem 2 Joint Non-Vacuity & Global Completeness Witness**: on `ℝ × ℝ`, the
nonlinear coupled system $\dot{x}_1 = -x_1 + \tfrac{1}{4}\min\{0, x_2\} + u_1$,
$\dot{x}_2 = -x_2 + \tfrac{1}{4}\min\{0, x_1\} + u_2$ with $h_1(x_1) = x_1$, $h_2(x_2) = x_2$,
$\alpha_i(s) = \tfrac{1}{3} s$, $\phi_i(r) = \tfrac{3}{4} r$, and $\gamma_i(r) = 3 r$ satisfies
`IsInterconnectedISSfSubsystems` and the small-gain condition
$\phi_1(\phi_2(r)) = \tfrac{9}{16} r < r$, and `thm2_repaired_smallGain_invariant` yields an
extended class-$\mathcal{K}_\infty$ separator `φ`, composite barrier
`h x = min (φ x.1) x.2`, and gain `γ r = -φ (-3 r) + 3 r` for which global solutions exist on
`[0, ∞)` for every continuous input and remain in `safetySet h (γ M)` whenever `‖u t‖ ≤ M`. -/
theorem repaired_smallGain_planar_witness :
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₁ ↦ -x₁ + (1 / 4 : ℝ) * min 0 x₂ + u₁
    let f₂ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ u₂ ↦ -x₂ + (1 / 4 : ℝ) * min 0 x₁ + u₂
    let α : ℝ → ℝ := fun s ↦ (1 / 3 : ℝ) * s
    let ϕ : ℝ → ℝ := fun r ↦ (3 / 4 : ℝ) * r
    let γ₀ : ℝ → ℝ := fun r ↦ 3 * r
    IsInterconnectedISSfSubsystems f₁ f₂ id id α α ϕ ϕ γ₀ γ₀ ∧
    (∀ r > 0, ϕ (ϕ r) < r) ∧
    ∃ (φ : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (γ : ℝ → ℝ),
      IsExtendedClassKInf φ ∧ (∀ x : ℝ × ℝ, h x = min (φ x.1) x.2) ∧
      (∀ r : ℝ, γ r = -φ (-γ₀ r) + γ₀ r) ∧
      Continuous h ∧ ODE.IsClassK γ ∧
      ∀ (u : ℝ → ℝ × ℝ), Continuous u →
        ∀ x₀ ∈ safetySet h 0,
          ∃ x : ℝ → ℝ × ℝ,
            IsControlledODESolOn (interconnectedField f₁ f₂) u 0 (Ici 0) x₀ x ∧
            ∀ {M : ℝ}, 0 ≤ M → (∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ M) →
              ∀ t ∈ Ici (0 : ℝ), x t ∈ safetySet h (γ M) := by
  intro f₁ f₂ α ϕ γ₀
  have hα : IsExtendedClassK α := isExtendedClassK_linear (by norm_num)
  have hϕ : ODE.IsClassKInf ϕ := isClassKInf_linear (by norm_num)
  have hγ₀ : ODE.IsClassK γ₀ := (isClassKInf_linear (by norm_num)).isClassK
  have hsub : IsInterconnectedISSfSubsystems f₁ f₂ id id α α ϕ ϕ γ₀ γ₀ := by
    refine ⟨contDiff_id, contDiff_id, hα, hα, hϕ, hϕ, hγ₀, hγ₀, fun x₁ x₂ u₁ hle ↦ ?_,
      fun x₁ x₂ u₂ hle ↦ ?_⟩
    · rw [fderiv_id, ContinuousLinearMap.id_apply]
      dsimp only [id] at hle
      rw [Real.norm_eq_abs] at hle
      have h1 : x₁ ≤ -(3 / 4 : ℝ) * max 0 (-x₂) := by
        have hm : ϕ (max 0 (-x₂)) ≤ max (ϕ (max 0 (-x₂))) (γ₀ |u₁|) := le_max_left _ _
        dsimp [ϕ] at hm
        linarith
      have h2 : x₁ ≤ -3 * |u₁| := by
        have hm : γ₀ |u₁| ≤ max (ϕ (max 0 (-x₂))) (γ₀ |u₁|) := le_max_right _ _
        dsimp [γ₀] at hm
        linarith
      have hmin : min 0 x₂ = -max 0 (-x₂) := by
        rcases le_or_gt 0 x₂ with hx | hx
        · rw [min_eq_left hx, max_eq_left (neg_nonpos.mpr hx), neg_zero]
        · rw [min_eq_right hx.le, max_eq_right (neg_pos.mpr hx).le, neg_neg]
      have hu : -|u₁| ≤ u₁ := neg_abs_le u₁
      dsimp [α, f₁]
      linarith
    · rw [fderiv_id, ContinuousLinearMap.id_apply]
      dsimp only [id] at hle
      rw [Real.norm_eq_abs] at hle
      have h1 : x₂ ≤ -(3 / 4 : ℝ) * max 0 (-x₁) := by
        have hm : ϕ (max 0 (-x₁)) ≤ max (ϕ (max 0 (-x₁))) (γ₀ |u₂|) := le_max_left _ _
        dsimp [ϕ] at hm
        linarith
      have h2 : x₂ ≤ -3 * |u₂| := by
        have hm : γ₀ |u₂| ≤ max (ϕ (max 0 (-x₁))) (γ₀ |u₂|) := le_max_right _ _
        dsimp [γ₀] at hm
        linarith
      have hmin : min 0 x₁ = -max 0 (-x₁) := by
        rcases le_or_gt 0 x₁ with hx | hx
        · rw [min_eq_left hx, max_eq_left (neg_nonpos.mpr hx), neg_zero]
        · rw [min_eq_right hx.le, max_eq_right (neg_pos.mpr hx).le, neg_neg]
      have hu : -|u₂| ≤ u₂ := neg_abs_le u₂
      dsimp [α, f₂]
      linarith
  have hsg : ∀ r > 0, ϕ (ϕ r) < r := fun r hr ↦ by
    dsimp [ϕ]
    linarith
  obtain ⟨φ, h, γ, hφ_k, hh_eq, hγ_eq, hh_cont, hγ_k, _, hIco, _⟩ :=
    thm2_repaired_smallGain_invariant hsub hsg
  refine ⟨hsub, hsg, φ, h, γ, hφ_k, hh_eq, hγ_eq, hh_cont, hγ_k, fun u hu_cont x₀ hx₀ ↦ ?_⟩
  let g : ℝ → ℝ × ℝ → ℝ × ℝ := fun t z ↦ interconnectedField f₁ f₂ z (u t)
  have hg_eval : ∀ t : ℝ, ∀ z : ℝ × ℝ, g t z = (f₁ z.1 z.2 (u t).1, f₂ z.1 z.2 (u t).2) :=
    fun t z ↦ by
      dsimp [g]
      rw [← Prod.mk.eta (p := z), ← Prod.mk.eta (p := u t), interconnectedField_apply]
  have hg_cont : ∀ z : ℝ × ℝ, Continuous (fun t ↦ g t z) := fun z ↦ by
    simp only [hg_eval]
    dsimp [f₁, f₂]
    exact (continuous_const.add (continuous_fst.comp hu_cont)).prodMk
      (continuous_const.add (continuous_snd.comp hu_cont))
  have hg_lip : ∀ t ∈ Ici (0 : ℝ), ∀ z w : ℝ × ℝ, ‖g t z - g t w‖ ≤ (5 / 4 : ℝ) * ‖z - w‖ := by
    intro t _ z w
    have hmin_lip : ∀ a b : ℝ, |min 0 a - min 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb.le, zero_sub, abs_neg, abs_of_neg hb,
          abs_of_pos (by linarith)]
        linarith
      · rw [min_eq_right ha.le, min_eq_left hb, sub_zero, abs_of_neg ha,
          abs_of_neg (by linarith)]
        linarith
      · rw [min_eq_right ha.le, min_eq_right hb.le]
    have h1 : |(g t z - g t w).1| ≤ (5 / 4 : ℝ) * ‖z - w‖ := by
      have heq : (g t z - g t w).1 = -(z.1 - w.1) + (1 / 4 : ℝ) * (min 0 z.2 - min 0 w.2) := by
        simp only [Prod.fst_sub, hg_eval]
        dsimp [f₁]
        ring
      rw [heq]
      have htri : |-(z.1 - w.1) + (1 / 4 : ℝ) * (min 0 z.2 - min 0 w.2)| ≤
          |z.1 - w.1| + (1 / 4 : ℝ) * |min 0 z.2 - min 0 w.2| := by
        calc |-(z.1 - w.1) + (1 / 4 : ℝ) * (min 0 z.2 - min 0 w.2)|
            ≤ |-(z.1 - w.1)| + |(1 / 4 : ℝ) * (min 0 z.2 - min 0 w.2)| := abs_add_le _ _
          _ = |z.1 - w.1| + (1 / 4 : ℝ) * |min 0 z.2 - min 0 w.2| := by
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hfst : |z.1 - w.1| ≤ ‖z - w‖ := by
        simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (z - w)
      have hsnd : |z.2 - w.2| ≤ ‖z - w‖ := by
        simpa only [Real.norm_eq_abs, Prod.snd_sub] using norm_snd_le (z - w)
      linarith [hmin_lip z.2 w.2]
    have h2 : |(g t z - g t w).2| ≤ (5 / 4 : ℝ) * ‖z - w‖ := by
      have heq : (g t z - g t w).2 = -(z.2 - w.2) + (1 / 4 : ℝ) * (min 0 z.1 - min 0 w.1) := by
        simp only [Prod.snd_sub, hg_eval]
        dsimp [f₂]
        ring
      rw [heq]
      have htri : |-(z.2 - w.2) + (1 / 4 : ℝ) * (min 0 z.1 - min 0 w.1)| ≤
          |z.2 - w.2| + (1 / 4 : ℝ) * |min 0 z.1 - min 0 w.1| := by
        calc |-(z.2 - w.2) + (1 / 4 : ℝ) * (min 0 z.1 - min 0 w.1)|
            ≤ |-(z.2 - w.2)| + |(1 / 4 : ℝ) * (min 0 z.1 - min 0 w.1)| := abs_add_le _ _
          _ = |z.2 - w.2| + (1 / 4 : ℝ) * |min 0 z.1 - min 0 w.1| := by
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hfst : |z.1 - w.1| ≤ ‖z - w‖ := by
        simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (z - w)
      have hsnd : |z.2 - w.2| ≤ ‖z - w‖ := by
        simpa only [Real.norm_eq_abs, Prod.snd_sub] using norm_snd_le (z - w)
      linarith [hmin_lip z.1 w.1]
    rw [Prod.norm_def, max_le_iff]
    exact ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const
    (fun z ↦ (hg_cont z).continuousOn) hg_lip x₀
  have hx_sol : IsControlledODESolOn (interconnectedField f₁ f₂) u 0 (Ici 0) x₀ x :=
    ⟨hx.continuousOn, hx.apply_zero, fun _ ht ↦ hx.hasDerivWithinAt ht⟩
  refine ⟨x, hx_sol, fun {M} hM huM t ht ↦ ?_⟩
  have hx₀_M : x₀ ∈ safetySet h (γ M) := by
    rw [mem_safetySet_iff] at hx₀ ⊢
    linarith [hγ_k.nonneg hM]
  exact hIco hM (fun s hs ↦ huM s hs.1) (hx_sol.mono Ico_subset_Ici_self) hx₀_M t ⟨ht, lt_add_one t⟩

end Papers.arxiv_2011_09173
