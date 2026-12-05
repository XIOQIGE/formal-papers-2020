module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.ExponentialOperator

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Local Ill-Posedness, Missing Stability, and Preimage Explosion for Exponential Growth

This module formalizes two-sided local $J$-norm nonlinearity bounds, local ill-posedness, failure of
stable solvability on the range of $F$, absence of local $L^2$ and global $X_{-1}$ lower bounds, and
unboundedness of preimages of noisy data balls around $x^\dagger \equiv 1$ from Section 4.1 of
`arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.norm_volterraJ_le_norm_expGrowthF_sub` and
  `Papers.arxiv_2012_11216.norm_expGrowthF_sub_le_norm_volterraJ`: local two-sided bounds between
  $\|F(x) - F(x^\dagger)\|_{L^2}$ and $\|J(x - x^\dagger)\|_{L^2}$ on $\overline{B}_r(x^\dagger)$.
* `Papers.arxiv_2012_11216.IsLocallyIllPosedAt`, `Papers.arxiv_2012_11216.IsStablySolvableAt`,
  `Papers.arxiv_2012_11216.isLocallyIllPosedAt_expGrowthF`, and
  `Papers.arxiv_2012_11216.not_isStablySolvableAt_expGrowthF`: local ill-posedness everywhere on
  $L^2(0, 1)$ and failure of stable solvability on $\mathcal{R}(F)$.
* `Papers.arxiv_2012_11216.not_exists_local_lower_bound_expGrowthF` and
  `Papers.arxiv_2012_11216.not_exists_global_volterraJ_lower_bound_expGrowthF`: impossibility of
  local $L^2$ lower bounds and global $X_{-1}$ lower bounds.
* `Papers.arxiv_2012_11216.constOne`, `Papers.arxiv_2012_11216.etasinPerturbation`, and
  `Papers.arxiv_2012_11216.not_isBounded_preimage_closedBall_constOne`: oscillatory preimage
  explosion around $x^\dagger \equiv 1$.

## Source correspondence

* `hhmp.tex`, Section 4.1 (, lines 1734–1753):
  `norm_volterraJ_le_norm_expGrowthDeriv`, `norm_expGrowthDeriv_le_norm_volterraJ`,
  `norm_volterraJ_le_norm_expGrowthF_sub`, `norm_expGrowthF_sub_le_norm_volterraJ`.
* `hhmp.tex`, Proposition 4 and Remark 5 (,
  lines 1770–1832):
  `IsLocallyIllPosedAt`, `IsStablySolvableAt`, `isStablySolvableAt_iff_of_injective`,
  `sinBasisSeq`, `orthonormal_sinBasisSeq`, `isLocallyIllPosedAt_expGrowthF`,
  `not_isStablySolvableAt_expGrowthF`, `not_exists_local_lower_bound_expGrowthF`,
  `not_exists_global_volterraJ_lower_bound_expGrowthF`.
* `hhmp.tex`, Proposition 5 (,
  , , lines 1837–1864):
  `constOne`, `etasinCurve`, `etasinPerturbation`, `norm_expGrowthF_etasinPerturbation_sub_le`,
  `tendsto_norm_etasinPerturbation_atTop`,
  `exists_seq_preimage_closedBall_constOne_tendsto_norm_atTop`,
  `not_isBounded_preimage_closedBall_constOne`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2012_11216

/-- Lower norm comparison $\exp(-\|x^\dagger\|_{L^2})\,\|J h\|_{L^2} \le \|F'(x^\dagger) h\|_{L^2}$
for all $x^\dagger, h \in L^2(0, 1)$. -/
theorem norm_volterraJ_le_norm_expGrowthDeriv (xdag h : UnitL2) :
    Real.exp (-‖xdag‖) * ‖volterraJ h‖ ≤ ‖expGrowthDeriv xdag h‖ := by
  have hle : ‖volterraJ h‖ ≤ Real.exp ‖xdag‖ * ‖expGrowthDeriv xdag h‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_volterraJ h, coeFn_expGrowthDeriv xdag h,
      ae_restrict_mem measurableSet_Ioo] with t hJ hD ht_mem
    have hlow := exp_neg_norm_le_expGrowthCurve xdag (Ioo_subset_Icc_self ht_mem)
    have hprod : 1 ≤ Real.exp ‖xdag‖ * expGrowthCurve xdag t := by
      calc (1 : ℝ) = Real.exp ‖xdag‖ * Real.exp (-‖xdag‖) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp ‖xdag‖ * expGrowthCurve xdag t :=
            mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    rw [hJ, hD, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (expGrowthCurve_nonneg xdag t), ← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) hprod
  calc Real.exp (-‖xdag‖) * ‖volterraJ h‖
      ≤ Real.exp (-‖xdag‖) * (Real.exp ‖xdag‖ * ‖expGrowthDeriv xdag h‖) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = ‖expGrowthDeriv xdag h‖ := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Upper norm comparison $\|F'(x^\dagger) h\|_{L^2} \le \exp(\|x^\dagger\|_{L^2})\,\|J h\|_{L^2}$
for all $x^\dagger, h \in L^2(0, 1)$. -/
theorem norm_expGrowthDeriv_le_norm_volterraJ (xdag h : UnitL2) :
    ‖expGrowthDeriv xdag h‖ ≤ Real.exp ‖xdag‖ * ‖volterraJ h‖ := by
  rw [expGrowthDeriv_apply]
  exact ((mulExpGrowthCLM xdag).le_opNorm (volterraJ h)).trans
    (mul_le_mul_of_nonneg_right (norm_mulExpGrowthCLM_le xdag) (norm_nonneg _))

/-- Local lower nonlinearity bound in the weaker norm $\|J(\cdot)\|_{L^2}$: for $r > 0$ and
$x \in \overline{B}_r(x^\dagger)$,
$\frac{\exp(-\|x^\dagger\|_{L^2})}{1 + r}\,\|J(x - x^\dagger)\|_{L^2}
  \le \|F(x) - F(x^\dagger)\|_{L^2}$. -/
theorem norm_volterraJ_le_norm_expGrowthF_sub {r : ℝ} (hr : 0 < r) (xdag : UnitL2) {x : UnitL2}
    (hx : x ∈ closedBall xdag r) :
    (Real.exp (-‖xdag‖) / (1 + r)) * ‖volterraJ (x - xdag)‖ ≤
      ‖expGrowthF x - expGrowthF xdag‖ := by
  have h1r : 0 ≤ 1 / (1 + r) := div_nonneg zero_le_one (add_pos zero_lt_one hr).le
  calc (Real.exp (-‖xdag‖) / (1 + r)) * ‖volterraJ (x - xdag)‖
      = (1 / (1 + r)) * (Real.exp (-‖xdag‖) * ‖volterraJ (x - xdag)‖) := by ring
    _ ≤ (1 / (1 + r)) * ‖expGrowthDeriv xdag (x - xdag)‖ :=
        mul_le_mul_of_nonneg_left (norm_volterraJ_le_norm_expGrowthDeriv xdag (x - xdag)) h1r
    _ ≤ ‖expGrowthF x - expGrowthF xdag‖ := expGrowthF_left_tcc hr xdag hx

/-- Local upper nonlinearity bound in the weaker norm $\|J(\cdot)\|_{L^2}$: for $r < 1$ and
$x \in \overline{B}_r(x^\dagger)$,
$\|F(x) - F(x^\dagger)\|_{L^2}
  \le \frac{\exp(\|x^\dagger\|_{L^2})}{1 - r}\,\|J(x - x^\dagger)\|_{L^2}$. -/
theorem norm_expGrowthF_sub_le_norm_volterraJ {r : ℝ} (hr : r < 1) (xdag : UnitL2) {x : UnitL2}
    (hx : x ∈ closedBall xdag r) :
    ‖expGrowthF x - expGrowthF xdag‖ ≤
      (Real.exp ‖xdag‖ / (1 - r)) * ‖volterraJ (x - xdag)‖ := by
  have h1r : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (sub_pos.mpr hr).le
  calc ‖expGrowthF x - expGrowthF xdag‖
      ≤ (1 / (1 - r)) * ‖expGrowthDeriv xdag (x - xdag)‖ := expGrowthF_right_tcc hr xdag hx
    _ ≤ (1 / (1 - r)) * (Real.exp ‖xdag‖ * ‖volterraJ (x - xdag)‖) :=
        mul_le_mul_of_nonneg_left (norm_expGrowthDeriv_le_norm_volterraJ xdag (x - xdag)) h1r
    _ = (Real.exp ‖xdag‖ / (1 - r)) * ‖volterraJ (x - xdag)‖ := by ring

/-! ### Local ill-posedness, failure of stable solvability, and lack of global lower bounds -/

/-- Local ill-posedness of an operator equation $F(x) = y$ at a solution $x^\dagger$: for every
radius $r > 0$, there exists a sequence $(u_n)$ in $\overline{B}_r(x^\dagger)$ with
$F(u_n) \to F(x^\dagger)$ that fails to converge to $x^\dagger$. -/
def IsLocallyIllPosedAt {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (F : X → Y) (xdag : X) : Prop :=
  ∀ r > 0, ∃ u : ℕ → X, (∀ n, u n ∈ closedBall xdag r) ∧
    Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xdag)) ∧ ¬ Tendsto u atTop (𝓝 xdag)

theorem isLocallyIllPosedAt_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (F : X → Y) (xdag : X) :
    IsLocallyIllPosedAt F xdag ↔
      ∀ r > 0, ∃ u : ℕ → X, (∀ n, u n ∈ closedBall xdag r) ∧
        Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xdag)) ∧ ¬ Tendsto u atTop (𝓝 xdag) :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyIllPosedAt_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {F : X → Y} {xdag : X} :
    IsLocallyIllPosedAt F xdag ↔
      ∀ r > 0, ∃ u : ℕ → X, (∀ n, u n ∈ closedBall xdag r) ∧
        Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xdag)) ∧ ¬ Tendsto u atTop (𝓝 xdag) :=
  Iff.rfl

/-- Stable solvability of $F(x) = y$ at $y \in Y$: every sequence $(u_n)$ with $F(u_n) \to y$
satisfies $\mathrm{dist}(u_n, F^{-1}(\{y\})) \to 0$. -/
def IsStablySolvableAt {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (F : X → Y) (y : Y) : Prop :=
  ∀ u : ℕ → X, Tendsto (fun n ↦ F (u n)) atTop (𝓝 y) →
    Tendsto (fun n ↦ infDist (u n) (F ⁻¹' {y})) atTop (𝓝 0)

theorem isStablySolvableAt_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (F : X → Y) (y : Y) :
    IsStablySolvableAt F y ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ F (u n)) atTop (𝓝 y) →
        Tendsto (fun n ↦ infDist (u n) (F ⁻¹' {y})) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isStablySolvableAt_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {F : X → Y} {y : Y} :
    IsStablySolvableAt F y ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ F (u n)) atTop (𝓝 y) →
        Tendsto (fun n ↦ infDist (u n) (F ⁻¹' {y})) atTop (𝓝 0) :=
  Iff.rfl

/-- For an injective forward operator $F$ and $y = F(x^\dagger)$, stable solvability at $y$
coincides with sequential continuity of $F^{-1}$ at $y$. -/
theorem isStablySolvableAt_iff_of_injective {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {F : X → Y} (hF : Injective F) {xdag : X} {y : Y} (hy : F xdag = y) :
    IsStablySolvableAt F y ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ F (u n)) atTop (𝓝 y) → Tendsto u atTop (𝓝 xdag) := by
  have hpre : F ⁻¹' {y} = {xdag} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, ← hy, hF.eq_iff]
  simp only [IsStablySolvableAt, hpre, infDist_singleton]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ tendsto_iff_dist_tendsto_zero.symm

private lemma not_isStablySolvableAt_of_isLocallyIllPosedAt {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {F : X → Y} (hF : Injective F) {xdag : X}
    (hill : IsLocallyIllPosedAt F xdag) : ¬ IsStablySolvableAt F (F xdag) := by
  rw [isStablySolvableAt_iff_of_injective hF rfl]
  intro hstab
  obtain ⟨u, -, hFu, hnot⟩ := hill 1 zero_lt_one
  exact hnot (hstab u hFu)

/-- Square-integrability of $t \mapsto \sqrt{2} \sin((n + 1)\pi t)$ on $(0, 1)$. -/
theorem memLp_sinBasisFun (n : ℕ) :
    MemLp (fun t : ℝ ↦ √2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t)) 2 unitIntervalMeasure := by
  refine MemLp.of_bound
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) √2 (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- Explicit trigonometric orthonormal sequence $e_n(t) = \sqrt{2} \sin((n + 1)\pi t)$ in
$L^2(0, 1)$. -/
def sinBasisSeq (n : ℕ) : UnitL2 :=
  (memLp_sinBasisFun n).toLp (fun t ↦ √2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t))

/-- Almost-everywhere evaluation of `sinBasisSeq n`. -/
theorem coeFn_sinBasisSeq (n : ℕ) :
    (sinBasisSeq n : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ √2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t) :=
  (memLp_sinBasisFun n).coeFn_toLp

private lemma integral_two_mul_sin_mul_sin (j k : ℕ) :
    ∫ t in (0 : ℝ)..1, 2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t) =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    set a : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi
    have ha_pos : 0 < 2 * a := by positivity
    have hprod : ∀ t : ℝ, 2 * Real.sin (a * t) * Real.sin (a * t) =
        1 - Real.cos ((2 * a) * t) := fun t ↦ by
      have h := Real.cos_two_mul (a * t)
      rw [← mul_assoc] at h
      have hsq := Real.sin_sq_add_cos_sq (a * t)
      linarith
    simp_rw [hprod]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ s - Real.sin ((2 * a) * s) / (2 * a))
          (1 - Real.cos ((2 * a) * t)) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin ((2 * a) * s) / (2 * a))
          (Real.cos ((2 * a) * t)) t := by
        have hraw := (((hasDerivAt_id t).const_mul (2 * a)).sin).div_const (2 * a)
        simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ ha_pos.ne'] using hraw
      exact (hasDerivAt_id t).sub hd
    have hint : IntervalIntegrable (fun t ↦ 1 - Real.cos ((2 * a) * t)) volume 0 1 :=
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (2 * a) = 0 := by
      have heq : 2 * a = ((2 * (j + 1) : ℕ) : ℝ) * Real.pi := by
        simp only [a, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [heq, Real.sin_nat_mul_pi]
    simp [hsin1]
  · simp only [hjk, ↓reduceIte]
    set a : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
    have hprod : ∀ t : ℝ, 2 * Real.sin (a * t) * Real.sin (b * t) =
        Real.cos ((a - b) * t) - Real.cos ((a + b) * t) := fun t ↦ by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hprod]
    have hab_pos : 0 < a + b := by positivity
    have hsub_ne : a - b ≠ 0 := by
      have hne : ((j + 1 : ℕ) : ℝ) ≠ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_ne_succ_iff.mpr hjk
      have hdiff : a - b = (((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * Real.pi := by
        simp only [a, b]
        ring
      rw [hdiff]
      exact mul_ne_zero (sub_ne_zero.mpr hne) Real.pi_ne_zero
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin ((a - b) * s) / (a - b) - Real.sin ((a + b) * s) / (a + b))
          (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) t := fun t _ ↦ by
      have hd₁ : HasDerivAt (fun s : ℝ ↦ Real.sin ((a - b) * s) / (a - b))
          (Real.cos ((a - b) * t)) t := by
        have hraw := (((hasDerivAt_id t).const_mul (a - b)).sin).div_const (a - b)
        simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hsub_ne] using hraw
      have hd₂ : HasDerivAt (fun s : ℝ ↦ Real.sin ((a + b) * s) / (a + b))
          (Real.cos ((a + b) * t)) t := by
        have hraw := (((hasDerivAt_id t).const_mul (a + b)).sin).div_const (a + b)
        simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hab_pos.ne'] using hraw
      exact hd₁.sub hd₂
    have hint : IntervalIntegrable
        (fun t ↦ Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin_sub : Real.sin (a - b) = 0 := by
      have heq : a - b = (((j + 1 : ℤ) - (k + 1 : ℤ) : ℤ) : ℝ) * Real.pi := by
        simp only [a, b, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [heq, Real.sin_int_mul_pi]
    have hsin_add : Real.sin (a + b) = 0 := by
      have heq : a + b = ((j + 1 + (k + 1) : ℕ) : ℝ) * Real.pi := by
        simp only [a, b, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq, Real.sin_nat_mul_pi]
    simp [hsin_sub, hsin_add]

/-- The sine sequence `sinBasisSeq` is orthonormal in $L^2(0, 1)$. -/
theorem orthonormal_sinBasisSeq : Orthonormal ℝ sinBasisSeq := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have hae : (fun t ↦ ⟪sinBasisSeq j t, sinBasisSeq k t⟫_ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ 2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t) := by
    filter_upwards [coeFn_sinBasisSeq j, coeFn_sinBasisSeq k] with t hj hk
    rw [hj, hk, RCLike.inner_apply, conj_trivial]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    linear_combination Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t) *
      Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) * h2
  rw [integral_congr_ae hae, unitIntervalMeasure_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_two_mul_sin_mul_sin j k

private lemma tendsto_toWeakSpace_zero_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (e n)) atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace ℝ H), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  rw [map_zero]
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  have hsum : Summable (fun n ↦ ‖⟪e n, v⟫_ℝ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun _ ↦ he.sum_inner_products_le v)
  have hsq : Tendsto (fun n ↦ ‖⟪e n, v⟫_ℝ‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnorm : Tendsto (fun n ↦ ‖⟪e n, v⟫_ℝ‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hinner : Tendsto (fun n ↦ ⟪e n, v⟫_ℝ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hfun : (fun n ↦ (InnerProductSpace.toDual ℝ H v) (e n)) = fun n ↦ ⟪e n, v⟫_ℝ :=
    funext fun n ↦ InnerProductSpace.toDual_apply_apply.trans (real_inner_comm (e n) v)
  rwa [hfun]

/-- The exponential growth operator equation $F(x) = y$ on $L^2(0, 1)$ is locally ill-posed at
every $x^\dagger \in L^2(0, 1)$. -/
theorem isLocallyIllPosedAt_expGrowthF (xdag : UnitL2) :
    IsLocallyIllPosedAt expGrowthF xdag := by
  intro r hr
  set u : ℕ → UnitL2 := fun n ↦ xdag + r • sinBasisSeq n
  have hdist (n : ℕ) : dist (u n) xdag = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, orthonormal_sinBasisSeq.1 n, mul_one,
      Real.norm_of_nonneg hr.le]
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ UnitL2 (u n)) atTop
      (𝓝 (toWeakSpace ℝ UnitL2 xdag)) := by
    have he := tendsto_toWeakSpace_zero_of_orthonormal orthonormal_sinBasisSeq
    simpa only [u, map_add, map_smul, smul_zero, add_zero] using
      tendsto_const_nhds.add (he.const_smul r)
  refine ⟨u, fun n ↦ mem_closedBall.mpr (hdist n).le,
    tendsto_expGrowthF_of_tendsto_toWeakSpace hweak, fun hconv ↦ ?_⟩
  have h0 : Tendsto (fun _ : ℕ ↦ r) atTop (𝓝 0) := by
    simpa only [hdist] using tendsto_iff_dist_tendsto_zero.mp hconv
  exact hr.ne (tendsto_nhds_unique h0 (tendsto_const_nhds (x := r)))

/-- For every right-hand side $y$ in the range of `expGrowthF`, the operator equation $F(x) = y$ is
not stably solvable at $y$. -/
theorem not_isStablySolvableAt_expGrowthF {y : UnitL2} (hy : y ∈ range expGrowthF) :
    ¬ IsStablySolvableAt expGrowthF y := by
  obtain ⟨xdag, rfl⟩ := hy
  exact not_isStablySolvableAt_of_isLocallyIllPosedAt expGrowthF_injective
    (isLocallyIllPosedAt_expGrowthF xdag)

/-- Local Lipschitz-inverse impossibility in $L^2(0, 1)$: for every $x^\dagger \in L^2(0, 1)$ and
every radius $r > 0$, there is no constant $c_0 > 0$ such that
$c_0\,\|x - x^\dagger\|_{L^2} \le \|F(x) - F(x^\dagger)\|_{L^2}$ on $\overline{B}_r(x^\dagger)$. -/
theorem not_exists_local_lower_bound_expGrowthF (xdag : UnitL2) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ c₀ > 0, ∀ x ∈ closedBall xdag r,
      c₀ * ‖x - xdag‖ ≤ ‖expGrowthF x - expGrowthF xdag‖ := by
  rintro ⟨c₀, hc₀, hbound⟩
  obtain ⟨u, hu_ball, hu_F, hu_not⟩ := isLocallyIllPosedAt_expGrowthF xdag r hr
  refine hu_not (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ (1 / c₀) * ‖expGrowthF (u n) - expGrowthF xdag‖) (fun n ↦ ?_) ?_
  · rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact hbound (u n) (hu_ball n)
  · simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hu_F).const_mul (1 / c₀)

/-! ### Exact solution $x^\dagger \equiv 1$ and preimage unboundedness -/

/-- The constant-one exact solution $x^\dagger \equiv 1$ in $L^2(0, 1)$. -/
def constOne : UnitL2 :=
  Lp.const 2 unitIntervalMeasure (1 : ℝ)

theorem constOne_def : constOne = Lp.const 2 unitIntervalMeasure (1 : ℝ) := rfl

/-- Almost-everywhere evaluation of `constOne`. -/
theorem coeFn_constOne : (constOne : ℝ → ℝ) =ᵐ[unitIntervalMeasure] Function.const ℝ (1 : ℝ) :=
  Lp.coeFn_const 2 unitIntervalMeasure (1 : ℝ)

@[simp, grind =]
theorem norm_constOne : ‖constOne‖ = 1 := by
  rw [constOne, norm_const_unitL2, abs_one]

/-- On $[0, 1]$, the Volterra primitive of `constOne` is $t \mapsto t$. -/
theorem volterraPrimitive_constOne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive constOne t = t := by
  rw [volterraPrimitive_eq_setIntegral_Ioo constOne ht]
  have hae : (constOne : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) t)] fun _ ↦ (1 : ℝ) :=
    coeFn_constOne.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le ht.1, sub_zero,
    smul_eq_mul, mul_one]

/-- On $[0, 1]$, `expGrowthCurve constOne t` equals $\exp(t)$. -/
theorem expGrowthCurve_constOne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    expGrowthCurve constOne t = Real.exp t := by
  rw [expGrowthCurve_def, volterraPrimitive_constOne ht]

/-- Almost-everywhere evaluation $[F(x^\dagger)](t) = \exp(t)$ for $x^\dagger \equiv 1$. -/
theorem coeFn_expGrowthF_constOne :
    (expGrowthF constOne : ℝ → ℝ) =ᵐ[unitIntervalMeasure] Real.exp := by
  filter_upwards [coeFn_expGrowthF constOne, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [ht, expGrowthCurve_constOne (Ioo_subset_Icc_self ht_mem)]

/-- No global lower bound holds even in the weaker norm $\|J(\cdot)\|_{L^2}$: for every
$x^\dagger \in L^2(0, 1)$, there is no constant $c_1 > 0$ such that
$c_1\,\|J(x - x^\dagger)\|_{L^2} \le \|F(x) - F(x^\dagger)\|_{L^2}$ for all $x \in L^2(0, 1)$. -/
theorem not_exists_global_volterraJ_lower_bound_expGrowthF (xdag : UnitL2) :
    ¬ ∃ c₁ > 0, ∀ x : UnitL2,
      c₁ * ‖volterraJ (x - xdag)‖ ≤ ‖expGrowthF x - expGrowthF xdag‖ := by
  rintro ⟨c₁, hc₁, hbound⟩
  have hJ1_ne : volterraJ constOne ≠ 0 := fun h0 ↦ by
    have h1 : constOne = 0 := volterraJ_injective (h0.trans (map_zero volterraJ).symm)
    have hn : ‖constOne‖ = 0 := by rw [h1, norm_zero]
    rw [norm_constOne] at hn
    exact one_ne_zero hn
  have hJ1_pos : 0 < ‖volterraJ constOne‖ := norm_pos_iff.mpr hJ1_ne
  set B := (1 + ‖expGrowthF xdag‖) / c₁ + ‖volterraJ xdag‖
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖volterraJ constOne‖)
  set xn : UnitL2 := -(n : ℝ) • constOne
  have hFn_le : ‖expGrowthF xn‖ ≤ 1 := by
    refine norm_unitL2_le_of_ae_bound ?_
    filter_upwards [coeFn_expGrowthF xn, ae_restrict_mem measurableSet_Ioo] with t hxF ht_mem
    have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
    have hprim : volterraPrimitive xn t ≤ 0 := by
      dsimp only [xn]
      rw [volterraPrimitive_smul (-(n : ℝ)) constOne ht, volterraPrimitive_constOne ht]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
    rw [hxF, Real.norm_of_nonneg (expGrowthCurve_nonneg xn t), expGrowthCurve_def]
    exact Real.exp_le_one_iff.mpr hprim
  have hupper : ‖expGrowthF xn - expGrowthF xdag‖ ≤ 1 + ‖expGrowthF xdag‖ :=
    (norm_sub_le _ _).trans (add_le_add_left hFn_le _)
  have hJ_low : (n : ℝ) * ‖volterraJ constOne‖ - ‖volterraJ xdag‖ ≤ ‖volterraJ (xn - xdag)‖ := by
    have htri := norm_sub_norm_le (volterraJ xn) (volterraJ xdag)
    have hxn : ‖volterraJ xn‖ = (n : ℝ) * ‖volterraJ constOne‖ := by
      dsimp only [xn]
      rw [map_smul, norm_smul, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    rw [← map_sub] at htri
    linarith
  have hgt : B < (n : ℝ) * ‖volterraJ constOne‖ := (div_lt_iff₀ hJ1_pos).mp hn
  have hlt : 1 + ‖expGrowthF xdag‖ < c₁ * ‖volterraJ (xn - xdag)‖ := by
    have hB : (1 + ‖expGrowthF xdag‖) / c₁ < ‖volterraJ (xn - xdag)‖ := by linarith [B]
    rwa [div_lt_iff₀ hc₁, mul_comm] at hB
  linarith [hbound xn]

/-- Explicit oscillatory curve
$x_n(t) = \frac{\exp(t) + n\,\delta\,\cos(n t)}{\exp(t) + \delta\,\sin(n t)}$ corresponding to the
data perturbation $\eta(t) = \delta \sin(n t)$ around $\exp(t)$. -/
def etasinCurve (δ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Real.exp t + (n : ℝ) * δ * Real.cos ((n : ℝ) * t)) /
    (Real.exp t + δ * Real.sin ((n : ℝ) * t))

theorem etasinCurve_def (δ : ℝ) (n : ℕ) (t : ℝ) :
    etasinCurve δ n t =
      (Real.exp t + (n : ℝ) * δ * Real.cos ((n : ℝ) * t)) /
        (Real.exp t + δ * Real.sin ((n : ℝ) * t)) := rfl

private lemma one_sub_abs_le_etasin_denom {δ : ℝ} (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - |δ| ≤ Real.exp t + δ * Real.sin ((n : ℝ) * t) := by
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht.1
  have hsin : |δ * Real.sin ((n : ℝ) * t)| ≤ |δ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_sin_le_one _)
  linarith [neg_abs_le (δ * Real.sin ((n : ℝ) * t))]

/-- For $|\delta| < 1$, `etasinCurve δ n` is continuous on $[0, 1]$. -/
theorem continuousOn_etasinCurve {δ : ℝ} (hδ : |δ| < 1) (n : ℕ) :
    ContinuousOn (etasinCurve δ n) (Icc (0 : ℝ) 1) := by
  refine ContinuousOn.div
    ((Real.continuous_exp.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn)
    ((Real.continuous_exp.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn)
    fun t ht ↦ ?_
  linarith [one_sub_abs_le_etasin_denom (δ := δ) n ht]

/-- For $|\delta| < 1$, `etasinCurve δ n` belongs to $L^2(0, 1)$. -/
theorem memLp_etasinCurve {δ : ℝ} (hδ : |δ| < 1) (n : ℕ) :
    MemLp (etasinCurve δ n) 2 unitIntervalMeasure := by
  have hpos : 0 < 1 - |δ| := sub_pos.mpr hδ
  refine MemLp.of_bound
    (((continuousOn_etasinCurve hδ n).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ((Real.exp 1 + (n : ℝ) * |δ|) / (1 - |δ|)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_mem
  have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
  have hden : 1 - |δ| ≤ Real.exp t + δ * Real.sin ((n : ℝ) * t) := one_sub_abs_le_etasin_denom n ht
  have hnum : |Real.exp t + (n : ℝ) * δ * Real.cos ((n : ℝ) * t)| ≤
      Real.exp 1 + (n : ℝ) * |δ| := by
    have hcos : |(n : ℝ) * δ * Real.cos ((n : ℝ) * t)| ≤ (n : ℝ) * |δ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg δ))
        (Real.abs_cos_le_one _)
    linarith [abs_add_le (Real.exp t) ((n : ℝ) * δ * Real.cos ((n : ℝ) * t)),
      abs_of_pos (Real.exp_pos t), Real.exp_le_exp.mpr ht.2]
  rw [etasinCurve_def, Real.norm_eq_abs, abs_div, abs_of_pos (hpos.trans_le hden)]
  exact div_le_div₀ (by positivity) hnum hpos hden

/-- Oscillatory $L^2(0, 1)$ sequence $x_n$ associated with $\eta(t) = \delta \sin(n t)$ for
$|\delta| < 1$ (defaulting to $0$ outside $|\delta| < 1$). -/
def etasinPerturbation (δ : ℝ) (n : ℕ) : UnitL2 :=
  if h : |δ| < 1 then (memLp_etasinCurve h n).toLp (etasinCurve δ n) else 0

/-- Almost-everywhere representation of `etasinPerturbation δ n` by `etasinCurve δ n` for
$|\delta| < 1$. -/
theorem coeFn_etasinPerturbation {δ : ℝ} (hδ : |δ| < 1) (n : ℕ) :
    (etasinPerturbation δ n : ℝ → ℝ) =ᵐ[unitIntervalMeasure] etasinCurve δ n := by
  simp only [etasinPerturbation, hδ, ↓reduceDIte]
  exact (memLp_etasinCurve hδ n).coeFn_toLp

/-- For $0 < \delta < 1$ and every $n \in \mathbb{N}$, `etasinPerturbation δ n` maps into the
closed ball $\overline{B}_\delta(F(x^\dagger))$ around $F(x^\dagger)(t) = \exp(t)$. -/
theorem norm_expGrowthF_etasinPerturbation_sub_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℕ) :
    ‖expGrowthF (etasinPerturbation δ n) - expGrowthF constOne‖ ≤ δ := by
  have habs : |δ| < 1 := abs_lt.mpr ⟨by linarith, hδ₁⟩
  set g : ℝ → ℝ := fun t ↦ Real.exp t + δ * Real.sin ((n : ℝ) * t)
  have hg_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t := fun t ht ↦
    lt_of_lt_of_le (sub_pos.mpr habs) (one_sub_abs_le_etasin_denom n ht)
  have hprim : ∀ t ∈ Icc (0 : ℝ) 1,
      volterraPrimitive (etasinPerturbation δ n) t = Real.log (g t) := fun t ht ↦ by
    have hcongr : volterraPrimitive (etasinPerturbation δ n) t =
        ∫ τ in (0 : ℝ)..t, etasinCurve δ n τ := by
      rw [volterraPrimitive_eq_setIntegral_Ioo _ ht, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ((coeFn_etasinPerturbation habs n).filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)))
    rw [hcongr]
    have huIcc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht.1
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ ↦ Real.log (g τ)) (etasinCurve δ n s) s := fun s hs ↦ by
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
        rw [huIcc] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩
      have hd_sin : HasDerivAt (fun τ ↦ δ * Real.sin ((n : ℝ) * τ))
          ((n : ℝ) * δ * Real.cos ((n : ℝ) * s)) s := by
        have hraw := (((hasDerivAt_id s).const_mul (n : ℝ)).sin).const_mul δ
        have hval : δ * (Real.cos ((n : ℝ) * id s) * ((n : ℝ) * 1)) =
            (n : ℝ) * δ * Real.cos ((n : ℝ) * s) := by
          simp only [id_eq]
          ring
        rwa [hval] at hraw
      exact ((Real.hasDerivAt_exp s).add hd_sin).log (hg_pos s hs_mem).ne'
    have hint : IntervalIntegrable (etasinCurve δ n) volume 0 t :=
      ((continuousOn_etasinCurve habs n).mono
        (huIcc ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [g]
  refine norm_unitL2_le_of_ae_bound ?_
  filter_upwards [Lp.coeFn_sub (expGrowthF (etasinPerturbation δ n)) (expGrowthF constOne),
    coeFn_expGrowthF (etasinPerturbation δ n), coeFn_expGrowthF_constOne,
    ae_restrict_mem measurableSet_Ioo] with t hsub hxF hcF ht_mem
  have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
  rw [hsub, Pi.sub_apply, hxF, hcF, expGrowthCurve_def, hprim t ht, Real.exp_log (hg_pos t ht)]
  simp only [g, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hδ₀]
  exact mul_le_of_le_one_right hδ₀.le (Real.abs_sin_le_one _)

private lemma quarter_le_integral_cos_sq {n : ℕ} (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.cos ((n : ℝ) * t) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hcos : ∀ t : ℝ, Real.cos ((n : ℝ) * t) ^ 2 =
      1 / 2 + Real.cos (2 * (n : ℝ) * t) / 2 := fun t ↦ by
    have h := Real.cos_two_mul ((n : ℝ) * t)
    rw [← mul_assoc] at h
    linarith
  simp_rw [hcos]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ s / 2 + Real.sin (2 * (n : ℝ) * s) / (4 * (n : ℝ)))
        (1 / 2 + Real.cos (2 * (n : ℝ) * t) / 2) t := fun t _ ↦ by
    have hd₁ : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa only [id_eq] using (hasDerivAt_id t).div_const 2
    have hd₂ : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * (n : ℝ) * s) / (4 * (n : ℝ)))
        (Real.cos (2 * (n : ℝ) * t) / 2) t := by
      have hraw := (((hasDerivAt_id t).const_mul (2 * (n : ℝ))).sin).div_const (4 * (n : ℝ))
      have hval : Real.cos (2 * (n : ℝ) * id t) * (2 * (n : ℝ) * 1) / (4 * (n : ℝ)) =
          Real.cos (2 * (n : ℝ) * t) / 2 := by
        simp only [id_eq]
        field_simp [hn_pos.ne']
        ring
      rwa [hval] at hraw
    exact hd₁.add hd₂
  have hint : IntervalIntegrable (fun t ↦ 1 / 2 + Real.cos (2 * (n : ℝ) * t) / 2) volume 0 1 :=
    (continuous_const.add ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).div_const 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsin : -(1 / 4 : ℝ) ≤ Real.sin (2 * (n : ℝ) * 1) / (4 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.neg_one_le_sin (2 * (n : ℝ) * 1)]
  simp only [zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
  linarith

/-- For $0 < \delta < 1$, the $L^2(0, 1)$ norm of `etasinPerturbation δ n` diverges to $+\infty$
as $n \to \infty$. -/
theorem tendsto_norm_etasinPerturbation_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun n ↦ ‖etasinPerturbation δ n‖) atTop atTop := by
  have habs : |δ| < 1 := abs_lt.mpr ⟨by linarith, hδ₁⟩
  have hden_pos : 0 < Real.exp 1 + δ := add_pos (Real.exp_pos 1) hδ₀
  have hlow : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) * (δ / 4) - Real.exp 1) / (Real.exp 1 + δ) ≤ ‖etasinPerturbation δ n‖ := by
    intro n hn
    set w : ℝ → ℝ := fun t ↦
      Real.cos ((n : ℝ) * t) * (Real.exp t + δ * Real.sin ((n : ℝ) * t))
    have hw_cont : Continuous w :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.add (continuous_const.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    have hw_mem : MemLp w 2 unitIntervalMeasure := by
      refine MemLp.of_bound hw_cont.aestronglyMeasurable (Real.exp 1 + δ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_mem
      have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
      have hpos : 0 < Real.exp t + δ * Real.sin ((n : ℝ) * t) :=
        lt_of_lt_of_le (sub_pos.mpr habs) (one_sub_abs_le_etasin_denom n ht)
      have hup : Real.exp t + δ * Real.sin ((n : ℝ) * t) ≤ Real.exp 1 + δ :=
        add_le_add (Real.exp_le_exp.mpr ht.2)
          (mul_le_of_le_one_right hδ₀.le (Real.sin_le_one _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact (mul_le_of_le_one_left hpos.le (Real.abs_cos_le_one _)).trans hup
    have hw_norm : ‖hw_mem.toLp w‖ ≤ Real.exp 1 + δ := by
      refine norm_unitL2_le_of_ae_bound ?_
      filter_upwards [hw_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hwt ht_mem
      have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
      have hpos : 0 < Real.exp t + δ * Real.sin ((n : ℝ) * t) :=
        lt_of_lt_of_le (sub_pos.mpr habs) (one_sub_abs_le_etasin_denom n ht)
      have hup : Real.exp t + δ * Real.sin ((n : ℝ) * t) ≤ Real.exp 1 + δ :=
        add_le_add (Real.exp_le_exp.mpr ht.2)
          (mul_le_of_le_one_right hδ₀.le (Real.sin_le_one _))
      rw [hwt, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact (mul_le_of_le_one_left hpos.le (Real.abs_cos_le_one _)).trans hup
    have hpair : ⟪hw_mem.toLp w, etasinPerturbation δ n⟫_ℝ =
        (∫ t in (0 : ℝ)..1, Real.cos ((n : ℝ) * t) * Real.exp t) +
          (n : ℝ) * δ * ∫ t in (0 : ℝ)..1, Real.cos ((n : ℝ) * t) ^ 2 := by
      rw [L2.inner_def]
      have hae : (fun t ↦ ⟪(hw_mem.toLp w : ℝ → ℝ) t, (etasinPerturbation δ n : ℝ → ℝ) t⟫_ℝ) =ᵐ[
          unitIntervalMeasure]
          fun t ↦ Real.cos ((n : ℝ) * t) * Real.exp t +
            (n : ℝ) * δ * Real.cos ((n : ℝ) * t) ^ 2 := by
        filter_upwards [hw_mem.coeFn_toLp, coeFn_etasinPerturbation habs n,
          ae_restrict_mem measurableSet_Ioo] with t hwt het ht_mem
        have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
        have hne : Real.exp t + δ * Real.sin ((n : ℝ) * t) ≠ 0 :=
          (lt_of_lt_of_le (sub_pos.mpr habs) (one_sub_abs_le_etasin_denom n ht)).ne'
        rw [hwt, het, RCLike.inner_apply, conj_trivial]
        dsimp only [w, etasinCurve]
        field_simp [hne]
      rw [integral_congr_ae hae, unitIntervalMeasure_def, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hi₁ : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t) * Real.exp t) volume 0 1 :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          Real.continuous_exp).intervalIntegrable 0 1
      have hi₂ : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t) ^ 2) volume 0 1 :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
          ).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi₁ (hi₂.const_mul ((n : ℝ) * δ)),
        intervalIntegral.integral_const_mul]
    have hint1 : -Real.exp 1 ≤ ∫ t in (0 : ℝ)..1, Real.cos ((n : ℝ) * t) * Real.exp t := by
      have hi₁ : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t) * Real.exp t) volume 0 1 :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          Real.continuous_exp).intervalIntegrable 0 1
      calc -Real.exp 1
          = ∫ _ in (0 : ℝ)..1, -Real.exp 1 := by simp
        _ ≤ ∫ t in (0 : ℝ)..1, Real.cos ((n : ℝ) * t) * Real.exp t := by
            refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi₁
              fun t ht ↦ ?_
            calc -Real.exp 1 ≤ -Real.exp t := neg_le_neg (Real.exp_le_exp.mpr ht.2)
              _ = (-1) * Real.exp t := by ring
              _ ≤ Real.cos ((n : ℝ) * t) * Real.exp t :=
                  mul_le_mul_of_nonneg_right (Real.neg_one_le_cos _) (Real.exp_pos t).le
    have hcs : ⟪hw_mem.toLp w, etasinPerturbation δ n⟫_ℝ ≤
        (Real.exp 1 + δ) * ‖etasinPerturbation δ n‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)))
    have hq := mul_le_mul_of_nonneg_left (quarter_le_integral_cos_sq hn)
      (mul_nonneg (Nat.cast_nonneg n) hδ₀.le)
    rw [div_le_iff₀ hden_pos, mul_comm _ (Real.exp 1 + δ)]
    linarith
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (δ / 4) - Real.exp 1) / (Real.exp 1 + δ))
      atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < δ / 4)).atTop_add
      tendsto_const_nhds).atTop_div_const hden_pos
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hlow) hlin

/-- For every $\delta > 0$, there exists a sequence $(u_n)$ in the preimage
$F^{-1}(\overline{B}_\delta(F(x^\dagger)))$ of $x^\dagger \equiv 1$ whose $L^2(0, 1)$ norm
diverges to $+\infty$. -/
theorem exists_seq_preimage_closedBall_constOne_tendsto_norm_atTop {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℕ → UnitL2,
      (∀ n, u n ∈ expGrowthF ⁻¹' closedBall (expGrowthF constOne) δ) ∧
        Tendsto (fun n ↦ ‖u n‖) atTop atTop := by
  set δ' := min (δ / 2) (1 / 2)
  have hδ'₀ : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'₁ : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
  refine ⟨etasinPerturbation δ', fun n ↦ ?_, tendsto_norm_etasinPerturbation_atTop hδ'₀ hδ'₁⟩
  rw [mem_preimage, mem_closedBall, dist_eq_norm]
  exact (norm_expGrowthF_etasinPerturbation_sub_le hδ'₀ hδ'₁ n).trans hδ'_le

/-- Preimage explosion around $x^\dagger \equiv 1$: for every $\delta > 0$, the preimage set
$F^{-1}(\overline{B}_\delta(F(x^\dagger)))$ is unbounded in $L^2(0, 1)$. -/
theorem not_isBounded_preimage_closedBall_constOne {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsBounded (expGrowthF ⁻¹' closedBall (expGrowthF constOne) δ) := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨u, hu_mem, hu_lim⟩ := exists_seq_preimage_closedBall_constOne_tendsto_norm_atTop hδ
  obtain ⟨n, hn⟩ := (hu_lim.eventually_gt_atTop C).exists
  exact not_le_of_gt hn (hC (u n) (hu_mem n))

end Papers.arxiv_2012_11216

end
