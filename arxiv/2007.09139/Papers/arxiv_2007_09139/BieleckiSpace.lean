module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar T. Sutar, Kishor D. Kucche, "Implicit
   Fractional Differential Equations in Banach Spaces via Picard and Weakly Picard Operator
   Theory", arXiv:2007.09139 (v1), https://arxiv.org/abs/2007.09139. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic
import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

/-!
# Mittag-Leffler–Bielecki Space and Riemann–Liouville Integral Operator

This module formalizes the Mittag-Leffler weighted Bielecki Banach space
$\mathcal{B} = (C([0, T], E), \|\cdot\|_B)$, the Riemann–Liouville fractional integral operator
on $C([0, T], E)$ together with its uniform, Bielecki-norm, and $\alpha$-Hölder estimates, and the
closed function subsets $C(J, B_R)$, $C_L(J, E)$, $C_L(J, B_R)$, and $C_L^\alpha(J, B_R)$ used in
the fixed-point analysis of implicit Caputo fractional differential equations. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2007_09139

open MeasureTheory Set

section MittagLefflerWeight

/-- Mittag-Leffler weight function $t \mapsto E_\alpha(\theta t^\alpha)$ used to define the
Bielecki norm on $C([0, T], E)$. -/
noncomputable def mittagLefflerWeight (α θ t : ℝ) : ℝ :=
  Real.mittagLefflerOne α (θ * t ^ α)

/-- Definitional unfolding of `mittagLefflerWeight`. -/
lemma mittagLefflerWeight_def (α θ t : ℝ) :
    mittagLefflerWeight α θ t = Real.mittagLefflerOne α (θ * t ^ α) := by
  rfl

/-- At $t = 0$ with $\alpha > 0$, the Mittag-Leffler weight evaluates to $1$. -/
@[simp]
theorem mittagLefflerWeight_zero {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    mittagLefflerWeight α θ 0 = 1 := by
  rw [mittagLefflerWeight_def, Real.zero_rpow hα.ne', mul_zero, Real.mittagLefflerOne_zero]

/-- For $\alpha > 0$, $\theta \ge 0$, and $t \ge 0$, the Mittag-Leffler weight satisfies
$1 \le E_\alpha(\theta t^\alpha)$. -/
theorem one_le_mittagLefflerWeight {α θ t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    1 ≤ mittagLefflerWeight α θ t := by
  rw [mittagLefflerWeight_def, Real.mittagLefflerOne_def]
  calc (1 : ℝ)
      = Real.mittagLeffler α 1 0 := by rw [← Real.mittagLefflerOne_def, Real.mittagLefflerOne_zero]
    _ ≤ Real.mittagLeffler α 1 (θ * t ^ α) :=
        MeasureTheory.mittagLeffler_mono_of_nonneg hα zero_lt_one le_rfl
          (mul_nonneg hθ (Real.rpow_nonneg ht α))

/-- Alias for `one_le_mittagLefflerWeight`: $E_\alpha(\theta t^\alpha) \ge 1$. -/
theorem mittagLefflerWeight_ge_one {α θ t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    1 ≤ mittagLefflerWeight α θ t :=
  one_le_mittagLefflerWeight hα hθ ht

/-- For $\alpha > 0$, $\theta \ge 0$, and $t \ge 0$, the Mittag-Leffler weight is strictly
positive. -/
theorem mittagLefflerWeight_pos {α θ t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    0 < mittagLefflerWeight α θ t := by
  rw [mittagLefflerWeight_def]
  exact Real.mittagLefflerOne_pos hα (mul_nonneg hθ (Real.rpow_nonneg ht α))

/-- Monotonicity of the Mittag-Leffler weight on $[0, \infty)$ for $\alpha > 0$ and
$\theta \ge 0$. -/
theorem mittagLefflerWeight_mono {α θ s t : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (hst : s ≤ t) :
    mittagLefflerWeight α θ s ≤ mittagLefflerWeight α θ t := by
  rw [mittagLefflerWeight_def, mittagLefflerWeight_def, Real.mittagLefflerOne_def,
    Real.mittagLefflerOne_def]
  exact MeasureTheory.mittagLeffler_mono_of_nonneg hα zero_lt_one
    (mul_nonneg hθ (Real.rpow_nonneg hs α))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hα.le) hθ)

/-- Continuity of the Mittag-Leffler weight on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_mittagLefflerWeight {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    ContinuousOn (mittagLefflerWeight α θ) (Set.Ici 0) := by
  have hfun : mittagLefflerWeight α θ = fun t ↦ Real.mittagLefflerOne α (θ * t ^ α) := rfl
  rw [hfun]
  have hml : Continuous (Real.mittagLefflerOne α) :=
    (Real.contDiff_mittagLefflerOne hα).continuous
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Ici 0) :=
    fun t _ ↦ (Real.continuous_rpow_const hα.le).continuousAt.continuousWithinAt
  exact hml.comp_continuousOn (continuousOn_const.mul hpow)

/-- Exact Riemann–Liouville fractional integral identity for the Mittag-Leffler weight: for
$0 < \alpha < 1$, $\theta \ne 0$, and $t \ge 0$,
$(I_{0^+}^\alpha E_\alpha(\theta (\cdot)^\alpha))(t) = (E_\alpha(\theta t^\alpha) - 1) / \theta$.
-/
theorem riemannLiouvilleIntegral_mittagLefflerWeight {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : θ ≠ 0) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (mittagLefflerWeight α θ) t =
      (mittagLefflerWeight α θ t - 1) / θ := by
  have hy_cont : ContinuousOn (mittagLefflerWeight α θ) (Set.Icc 0 t) :=
    (continuousOn_mittagLefflerWeight hα0 θ).mono fun s hs ↦ hs.1
  have hy_diff : ∀ s ∈ Set.Ioc 0 t, DifferentiableAt ℝ (mittagLefflerWeight α θ) s := fun s hs ↦
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 θ hs.1).differentiableAt
  have hy_deriv : ∀ s ∈ Set.Ioc 0 t,
      deriv (mittagLefflerWeight α θ) s =
        θ * s ^ (α - 1) * Real.mittagLeffler α α (θ * s ^ α) := fun s hs ↦
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 θ hs.1).deriv
  have hy_rl : ∀ s ∈ Set.Ioc 0 t,
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv (mittagLefflerWeight α θ)) s := by
    intro s hs
    have hbase :=
      (PaperLib.Real.riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self hα0 (sub_pos.mpr hα1) θ
        hs.1.le).smul θ
    rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
    refine hbase.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu_mem : u ∈ Set.Ioc 0 t := ⟨hu.1, hu.2.le.trans hs.2⟩
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hy_deriv u hu_mem, mul_assoc]
  have hinv :=
    PaperLib.MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc hα0 hα1
      hy_cont hy_diff hy_rl t ⟨ht, le_rfl⟩
  rw [mittagLefflerWeight_zero hα0 θ] at hinv
  have hcongr :
      MeasureTheory.riemannLiouvilleIntegral α 0
        (MeasureTheory.caputoDeriv α 0 (mittagLefflerWeight α θ)) t =
      MeasureTheory.riemannLiouvilleIntegral α 0 (θ • mittagLefflerWeight α θ) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    exact PaperLib.Real.caputoDeriv_mittagLefflerOne_mul_rpow hα0 hα1 θ hs.1
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hinv
  exact (eq_div_iff hθ).mpr (by linarith)

/-- Upper bound on the Riemann–Liouville fractional integral of the Mittag-Leffler weight: for
$0 < \alpha < 1$, $\theta > 0$, and $t \ge 0$,
$(I_{0^+}^\alpha E_\alpha(\theta (\cdot)^\alpha))(t) \le E_\alpha(\theta t^\alpha) / \theta$. -/
theorem riemannLiouvilleIntegral_mittagLefflerWeight_le {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (mittagLefflerWeight α θ) t ≤
      mittagLefflerWeight α θ t / θ := by
  rw [riemannLiouvilleIntegral_mittagLefflerWeight hα0 hα1 hθ.ne' ht]
  exact div_le_div_of_nonneg_right (by linarith) hθ.le

end MittagLefflerWeight

section BieleckiNormDefs

/-- Continuous weight map $t \mapsto E_\alpha(\theta t^\alpha)$ on $[0, T]$. -/
private noncomputable def weightContMap (α θ T : ℝ) (hα : 0 < α) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := mittagLefflerWeight α θ (t : ℝ)
  continuous_toFun :=
    (continuousOn_mittagLefflerWeight hα θ).comp_continuous continuous_subtype_val fun t ↦ t.2.1

/-- Continuous reciprocal weight map $t \mapsto E_\alpha(\theta t^\alpha)^{-1}$ on $[0, T]$. -/
private noncomputable def invWeightContMap (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) :
    C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := (mittagLefflerWeight α θ (t : ℝ))⁻¹
  continuous_toFun :=
    (weightContMap α θ T hα).continuous.inv₀ fun t ↦
      (mittagLefflerWeight_pos hα hθ t.2.1).ne'

/-- Pointwise multiplication by a continuous real weight as a continuous linear map on
$C([0, T], E)$. -/
private noncomputable def smulContMapCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (w : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, E) →L[ℝ] C(Set.Icc (0 : ℝ) T, E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ↦ w t • u t, w.continuous.smul u.continuous⟩
      map_add' := fun u v ↦ by
        ext t
        exact smul_add (w t) (u t) (v t)
      map_smul' := fun c u ↦ by
        ext t
        exact smul_comm (w t) c (u t) }
    ‖w‖
    (fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg w) (norm_nonneg u))]
      intro t
      change ‖w t • u t‖ ≤ ‖w‖ * ‖u‖
      rw [norm_smul]
      exact mul_le_mul (w.norm_coe_le_norm t) (u.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))

/-- The Mittag-Leffler–Bielecki rescaling continuous linear equivalence on $C([0, T], E)$,
sending $u(t) \mapsto E_\alpha(\theta t^\alpha)^{-1} u(t)$. -/
noncomputable def bieleckiRescale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) :
    C(Set.Icc (0 : ℝ) T, E) ≃L[ℝ] C(Set.Icc (0 : ℝ) T, E) :=
  ContinuousLinearEquiv.equivOfInverse
    (smulContMapCLM E T (invWeightContMap α θ T hα hθ))
    (smulContMapCLM E T (weightContMap α θ T hα))
    (fun u ↦ by
      ext t
      change (mittagLefflerWeight α θ (t : ℝ)) •
        ((mittagLefflerWeight α θ (t : ℝ))⁻¹ • u t) = u t
      rw [smul_smul, mul_inv_cancel₀ (mittagLefflerWeight_pos hα hθ t.2.1).ne', one_smul])
    (fun u ↦ by
      ext t
      change (mittagLefflerWeight α θ (t : ℝ))⁻¹ •
        ((mittagLefflerWeight α θ (t : ℝ)) • u t) = u t
      rw [smul_smul, inv_mul_cancel₀ (mittagLefflerWeight_pos hα hθ t.2.1).ne', one_smul])

/-- Mittag-Leffler–Bielecki norm on $C([0, T], E)$:
$\|u\|_B = \sup_{t \in [0, T]} \|u(t)\| / E_\alpha(\theta t^\alpha)$. -/
noncomputable def bieleckiNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, E)) : ℝ :=
  ‖bieleckiRescale E α θ T hα hθ u‖

end BieleckiNormDefs

section BieleckiNormAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of `bieleckiRescale`. -/
@[simp]
theorem bieleckiRescale_apply (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    bieleckiRescale E α θ T hα hθ u t =
      (mittagLefflerWeight α θ (t : ℝ))⁻¹ • u t := by
  rfl

/-- Pointwise evaluation of the inverse of `bieleckiRescale`. -/
@[simp]
theorem bieleckiRescale_symm_apply (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    (bieleckiRescale E α θ T hα hθ).symm u t =
      mittagLefflerWeight α θ (t : ℝ) • u t := by
  rfl

/-- Definitional unfolding of `bieleckiNorm`. -/
lemma bieleckiNorm_def (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ u = ‖bieleckiRescale E α θ T hα hθ u‖ := by
  rfl

/-- The Bielecki norm of the zero function is zero. -/
@[simp]
theorem bieleckiNorm_zero (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) :
    bieleckiNorm α θ T hα hθ (0 : C(Set.Icc (0 : ℝ) T, E)) = 0 := by
  rw [bieleckiNorm_def, map_zero, norm_zero]

/-- The Bielecki norm is invariant under negation. -/
@[simp]
theorem bieleckiNorm_neg (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ (-u) = bieleckiNorm α θ T hα hθ u := by
  rw [bieleckiNorm_def, bieleckiNorm_def, map_neg, norm_neg]

/-- The Bielecki norm is nonnegative. -/
theorem bieleckiNorm_nonneg (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, E)) :
    0 ≤ bieleckiNorm α θ T hα hθ u :=
  norm_nonneg _

/-- The Bielecki norm vanishes if and only if the function is identically zero. -/
@[simp]
theorem bieleckiNorm_eq_zero_iff (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ u = 0 ↔ u = 0 := by
  rw [bieleckiNorm_def, norm_eq_zero, map_eq_zero_iff _ (bieleckiRescale E α θ T hα hθ).injective]

/-- Scalar homogeneity of the Bielecki norm. -/
@[simp]
theorem bieleckiNorm_smul (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (c : ℝ)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ (c • u) = |c| * bieleckiNorm α θ T hα hθ u := by
  rw [bieleckiNorm_def, bieleckiNorm_def, map_smul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for the Bielecki norm. -/
theorem bieleckiNorm_add_le (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ)
    (u v : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ (u + v) ≤
      bieleckiNorm α θ T hα hθ u + bieleckiNorm α θ T hα hθ v := by
  rw [bieleckiNorm_def, bieleckiNorm_def, bieleckiNorm_def, map_add]
  exact norm_add_le _ _

/-- Symmetry of the Bielecki distance between two continuous functions. -/
theorem bieleckiNorm_sub_comm (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ)
    (u v : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ (u - v) = bieleckiNorm α θ T hα hθ (v - u) := by
  rw [← bieleckiNorm_neg, neg_sub]

/-- Characterization of upper bounds on `bieleckiNorm` via pointwise weighted bounds. -/
theorem bieleckiNorm_le_iff {α θ T C : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ u ≤ C ↔
      ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ / mittagLefflerWeight α θ (t : ℝ) ≤ C := by
  rw [bieleckiNorm_def, ContinuousMap.norm_le _ hC]
  refine forall_congr' fun t ↦ ?_
  have hw : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα hθ t.2.1
  rw [bieleckiRescale_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw, inv_mul_eq_div]

/-- Pointwise weighted norm is bounded above by the Bielecki norm. -/
theorem div_mittagLefflerWeight_le_bieleckiNorm {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ / mittagLefflerWeight α θ (t : ℝ) ≤ bieleckiNorm α θ T hα hθ u :=
  (bieleckiNorm_le_iff hα hθ (bieleckiNorm_nonneg α θ T hα hθ u) u).mp le_rfl t

/-- Pointwise norm estimate from the Bielecki norm:
$\|u(t)\| \le \|u\|_B \cdot E_\alpha(\theta t^\alpha)$. -/
theorem norm_apply_le_bieleckiNorm_mul {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ bieleckiNorm α θ T hα hθ u * mittagLefflerWeight α θ (t : ℝ) :=
  (div_le_iff₀ (mittagLefflerWeight_pos hα hθ t.2.1)).mp
    (div_mittagLefflerWeight_le_bieleckiNorm hα hθ u t)

/-- The Bielecki norm is bounded above by the Chebyshev supremum norm. -/
theorem bieleckiNorm_le_norm {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ u ≤ ‖u‖ := by
  rw [bieleckiNorm_le_iff hα hθ (norm_nonneg u)]
  intro t
  have hw : 1 ≤ mittagLefflerWeight α θ (t : ℝ) := one_le_mittagLefflerWeight hα hθ t.2.1
  calc ‖u t‖ / mittagLefflerWeight α θ (t : ℝ)
      ≤ ‖u t‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw
    _ = ‖u t‖ := div_one _
    _ ≤ ‖u‖ := u.norm_coe_le_norm t

/-- The Chebyshev supremum norm is bounded above by $E_\alpha(\theta T^\alpha) \|u\|_B$. -/
theorem norm_le_mittagLefflerWeight_mul_bieleckiNorm {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, E)) :
    ‖u‖ ≤ mittagLefflerWeight α θ T * bieleckiNorm α θ T hα hθ u := by
  have hnonneg : 0 ≤ mittagLefflerWeight α θ T * bieleckiNorm α θ T hα hθ u :=
    mul_nonneg (mittagLefflerWeight_pos hα hθ hT).le (bieleckiNorm_nonneg α θ T hα hθ u)
  rw [ContinuousMap.norm_le _ hnonneg]
  intro t
  calc ‖u t‖
      ≤ bieleckiNorm α θ T hα hθ u * mittagLefflerWeight α θ (t : ℝ) :=
        norm_apply_le_bieleckiNorm_mul hα hθ u t
    _ ≤ bieleckiNorm α θ T hα hθ u * mittagLefflerWeight α θ T :=
        mul_le_mul_of_nonneg_left (mittagLefflerWeight_mono hα hθ t.2.1 t.2.2)
          (bieleckiNorm_nonneg α θ T hα hθ u)
    _ = mittagLefflerWeight α θ T * bieleckiNorm α θ T hα hθ u := mul_comm _ _

/-- Supremum formula for the Bielecki norm on $[0, T]$. -/
theorem bieleckiNorm_eq_iSup {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    bieleckiNorm α θ T hα hθ u =
      ⨆ t : Set.Icc (0 : ℝ) T, ‖u t‖ / mittagLefflerWeight α θ (t : ℝ) := by
  rw [bieleckiNorm_def, ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ ?_
  have hw : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα hθ t.2.1
  rw [bieleckiRescale_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw, inv_mul_eq_div]

/-- Attainment of the Bielecki norm on the compact nonempty interval $[0, T]$ ($T \ge 0$). -/
theorem exists_eq_bieleckiNorm {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, E)) :
    ∃ t : Set.Icc (0 : ℝ) T,
      ‖u t‖ / mittagLefflerWeight α θ (t : ℝ) = bieleckiNorm α θ T hα hθ u := by
  let g : Set.Icc (0 : ℝ) T → ℝ := fun t ↦ ‖u t‖ / mittagLefflerWeight α θ (t : ℝ)
  have hg_cont : Continuous g :=
    u.continuous.norm.div (weightContMap α θ T hα).continuous fun t ↦
      (mittagLefflerWeight_pos hα hθ t.2.1).ne'
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) T)).Nonempty :=
    ⟨⟨0, ⟨le_rfl, hT⟩⟩, Set.mem_univ _⟩
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn hne hg_cont.continuousOn
  refine ⟨t₀, le_antisymm (div_mittagLefflerWeight_le_bieleckiNorm hα hθ u t₀) ?_⟩
  have hg0 : 0 ≤ g t₀ :=
    div_nonneg (norm_nonneg _) (mittagLefflerWeight_pos hα hθ t₀.2.1).le
  exact (bieleckiNorm_le_iff hα hθ hg0 u).mpr fun t ↦ ht₀ (Set.mem_univ t)

end BieleckiNormAPI

section BieleckiSpaceCarrier

/-- The space $C([0, T], E)$ equipped with the Mittag-Leffler–Bielecki norm
$\|u\|_B = \sup_{t \in [0, T]} \|u(t)\| / E_\alpha(\theta t^\alpha)$. -/
@[ext]
structure BieleckiSpace (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying continuous map on $[0, T]$. -/
  toFun : C(Set.Icc (0 : ℝ) T, E)

namespace BieleckiSpace

variable {α θ T : ℝ} {hα : 0 < α} {hθ : 0 ≤ θ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Underlying equivalence between `BieleckiSpace` and `C([0, T], E)` via `toFun`. -/
def toFunEquiv : BieleckiSpace α θ T hα hθ E ≃ C(Set.Icc (0 : ℝ) T, E) :=
  ⟨toFun, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `toFunEquiv`. -/
@[simp]
theorem toFunEquiv_apply (x : BieleckiSpace α θ T hα hθ E) :
    toFunEquiv x = x.toFun := by
  rfl

/-- Inverse evaluation of `toFunEquiv`. -/
@[simp]
theorem toFunEquiv_symm_apply (u : C(Set.Icc (0 : ℝ) T, E)) :
    (toFunEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm u = ⟨u⟩ := by
  rfl

/-- Underlying `AddCommGroup` on `BieleckiSpace`, transferred pointwise from `C([0, T], E)`. -/
instance instAddCommGroup : AddCommGroup (BieleckiSpace α θ T hα hθ E) :=
  (toFunEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).addCommGroup

/-- Additive equivalence between `BieleckiSpace` and `C([0, T], E)`. -/
def toFunAddEquiv : BieleckiSpace α θ T hα hθ E ≃+ C(Set.Icc (0 : ℝ) T, E) :=
  { toFunEquiv with map_add' := fun _ _ ↦ rfl }

/-- Forward evaluation of `toFunAddEquiv`. -/
@[simp]
theorem toFunAddEquiv_apply (x : BieleckiSpace α θ T hα hθ E) :
    toFunAddEquiv x = x.toFun := by
  rfl

/-- Inverse evaluation of `toFunAddEquiv`. -/
@[simp]
theorem toFunAddEquiv_symm_apply (u : C(Set.Icc (0 : ℝ) T, E)) :
    (toFunAddEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm u = ⟨u⟩ := by
  rfl

/-- Underlying real vector-space structure on `BieleckiSpace`. -/
instance instModule : Module ℝ (BieleckiSpace α θ T hα hθ E) :=
  (toFunAddEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).module ℝ

/-- Underlying continuous map of `0` in `BieleckiSpace`. -/
@[simp]
theorem toFun_zero : (0 : BieleckiSpace α θ T hα hθ E).toFun = 0 := by
  rfl

/-- Underlying continuous map of `x + y` in `BieleckiSpace`. -/
@[simp]
theorem toFun_add (x y : BieleckiSpace α θ T hα hθ E) : (x + y).toFun = x.toFun + y.toFun := by
  rfl

/-- Underlying continuous map of `-x` in `BieleckiSpace`. -/
@[simp]
theorem toFun_neg (x : BieleckiSpace α θ T hα hθ E) : (-x).toFun = -x.toFun := by
  rfl

/-- Underlying continuous map of `x - y` in `BieleckiSpace`. -/
@[simp]
theorem toFun_sub (x y : BieleckiSpace α θ T hα hθ E) : (x - y).toFun = x.toFun - y.toFun := by
  rfl

/-- Underlying continuous map of `c • x` in `BieleckiSpace`. -/
@[simp]
theorem toFun_smul (c : ℝ) (x : BieleckiSpace α θ T hα hθ E) : (c • x).toFun = c • x.toFun := by
  rfl

/-- Linear equivalence from `BieleckiSpace` to `C([0, T], E)` given by `bieleckiRescale`. -/
noncomputable def toWeightedLinearEquiv :
    BieleckiSpace α θ T hα hθ E ≃ₗ[ℝ] C(Set.Icc (0 : ℝ) T, E) :=
  ({ toFunAddEquiv with map_smul' := fun _ _ ↦ rfl } :
      BieleckiSpace α θ T hα hθ E ≃ₗ[ℝ] C(Set.Icc (0 : ℝ) T, E)).trans
    (bieleckiRescale E α θ T hα hθ).toLinearEquiv

/-- Forward evaluation of `toWeightedLinearEquiv`. -/
@[simp]
theorem toWeightedLinearEquiv_apply (x : BieleckiSpace α θ T hα hθ E) :
    toWeightedLinearEquiv x = bieleckiRescale E α θ T hα hθ x.toFun := by
  rfl

/-- Inverse evaluation of `toWeightedLinearEquiv`. -/
@[simp]
theorem toWeightedLinearEquiv_symm_apply (u : C(Set.Icc (0 : ℝ) T, E)) :
    (toWeightedLinearEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm u =
      ⟨(bieleckiRescale E α θ T hα hθ).symm u⟩ := by
  rfl

/-- `BieleckiSpace` inherits a `NormedAddCommGroup` structure from `C([0, T], E)` via
`bieleckiRescale`, preserving the exact `AddCommGroup` structure. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BieleckiSpace α θ T hα hθ E) :=
  NormedAddCommGroup.induced (BieleckiSpace α θ T hα hθ E) (C(Set.Icc (0 : ℝ) T, E))
    (toWeightedLinearEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ) :
      BieleckiSpace α θ T hα hθ E ≃ₗ[ℝ] C(Set.Icc (0 : ℝ) T, E))
    (toWeightedLinearEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).injective

/-- `BieleckiSpace` inherits a `NormedSpace ℝ` structure from `C([0, T], E)` via
`bieleckiRescale`. -/
noncomputable instance instNormedSpace :
    NormedSpace ℝ (BieleckiSpace α θ T hα hθ E) :=
  NormedSpace.induced ℝ (BieleckiSpace α θ T hα hθ E) (C(Set.Icc (0 : ℝ) T, E))
    (toWeightedLinearEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ) :
      BieleckiSpace α θ T hα hθ E ≃ₗ[ℝ] C(Set.Icc (0 : ℝ) T, E))

/-- The norm on `BieleckiSpace` equals `bieleckiNorm` of the underlying continuous map. -/
@[simp]
theorem norm_eq_bieleckiNorm (x : BieleckiSpace α θ T hα hθ E) :
    ‖x‖ = bieleckiNorm α θ T hα hθ x.toFun := by
  rfl

/-- The distance on `BieleckiSpace` equals `bieleckiNorm` of the difference. -/
@[simp]
theorem dist_eq_bieleckiNorm (x y : BieleckiSpace α θ T hα hθ E) :
    dist x y = bieleckiNorm α θ T hα hθ (x.toFun - y.toFun) := by
  rw [dist_eq_norm, norm_eq_bieleckiNorm]
  rfl

/-- Linear isometry equivalence between `BieleckiSpace α θ T hα hθ E` and the unweighted
sup-norm space `C([0, T], E)`, given by `bieleckiRescale`. -/
noncomputable def toWeighted :
    BieleckiSpace α θ T hα hθ E ≃ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) T, E) :=
  { toWeightedLinearEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ) with
    norm_map' := fun _ ↦ rfl }

/-- Evaluation of `BieleckiSpace.toWeighted`. -/
@[simp]
theorem toWeighted_apply (x : BieleckiSpace α θ T hα hθ E) :
    toWeighted x = bieleckiRescale E α θ T hα hθ x.toFun := by
  rfl

/-- Evaluation of the inverse of `BieleckiSpace.toWeighted`. -/
@[simp]
theorem toWeighted_symm_apply (u : C(Set.Icc (0 : ℝ) T, E)) :
    (toWeighted (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm u =
      ⟨(bieleckiRescale E α θ T hα hθ).symm u⟩ := by
  rfl

/-- Continuous linear equivalence between `BieleckiSpace α θ T hα hθ E` and
`C(Set.Icc (0 : ℝ) T, E)` with the underlying identity map `toFun`. -/
noncomputable def toContinuousMapEquiv :
    BieleckiSpace α θ T hα hθ E ≃L[ℝ] C(Set.Icc (0 : ℝ) T, E) :=
  (toWeighted (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).toContinuousLinearEquiv.trans
    (bieleckiRescale E α θ T hα hθ).symm

/-- Evaluation of `toContinuousMapEquiv` returns `x.toFun`. -/
@[simp]
theorem toContinuousMapEquiv_apply (x : BieleckiSpace α θ T hα hθ E) :
    toContinuousMapEquiv x = x.toFun := by
  change (bieleckiRescale E α θ T hα hθ).symm (toWeighted x) = x.toFun
  rw [toWeighted_apply]
  exact (bieleckiRescale E α θ T hα hθ).symm_apply_apply x.toFun

/-- Inverse of `toContinuousMapEquiv` wraps a continuous map into `BieleckiSpace`. -/
@[simp]
theorem toContinuousMapEquiv_symm_apply (u : C(Set.Icc (0 : ℝ) T, E)) :
    (toContinuousMapEquiv (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm u = ⟨u⟩ := by
  ext t
  change ((toWeighted (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).symm
    (bieleckiRescale E α θ T hα hθ u)).toFun t = u t
  rw [toWeighted_symm_apply]
  exact congrArg (fun f ↦ f t) ((bieleckiRescale E α θ T hα hθ).symm_apply_apply u)

/-- Pointwise evaluation at a fixed time $t \in [0, T]$ is continuous on `BieleckiSpace`. -/
theorem continuous_eval (t : Set.Icc (0 : ℝ) T) :
    Continuous (fun x : BieleckiSpace α θ T hα hθ E ↦ x.toFun t) := by
  have hfun : (fun x : BieleckiSpace α θ T hα hθ E ↦ x.toFun t) =
      fun x ↦ (toContinuousMapEquiv x) t := by
    ext x
    simp
  rw [hfun]
  exact (continuous_eval_const t).comp toContinuousMapEquiv.continuous

/-- `BieleckiSpace α θ T hα hθ E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (BieleckiSpace α θ T hα hθ E) :=
  (toWeighted (α := α) (θ := θ) (T := T) (hα := hα) (hθ := hθ)).toIsometryEquiv.completeSpace_iff.2
    inferInstance

end BieleckiSpace

end BieleckiSpaceCarrier

section RLIntegralMap

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper: extending a continuous map on $[0, T]$ by `Set.projIcc 0 T hT` gives a continuous
function on $\mathbb{R}$. -/
private lemma continuous_comp_projIcc {T : ℝ} (hT : 0 ≤ T) (z : C(Set.Icc (0 : ℝ) T, E)) :
    Continuous (fun s : ℝ ↦ z (Set.projIcc 0 T hT s)) :=
  z.continuous.comp continuous_projIcc

variable [NormedSpace ℝ E]

/-- The Riemann–Liouville fractional integral operator $I_{0^+}^\alpha$ acting on $C([0, T], E)$.
-/
noncomputable def rlIntegralMap (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) where
  toFun t :=
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ z (Set.projIcc 0 T hT s)) (t : ℝ)
  continuous_toFun :=
    (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hT
      (continuous_comp_projIcc hT z).continuousOn).comp_continuous
      continuous_subtype_val fun t ↦ t.2

/-- Pointwise evaluation of `rlIntegralMap`. -/
@[simp]
theorem rlIntegralMap_apply (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    rlIntegralMap α T hα hT z t =
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ z (Set.projIcc 0 T hT s)) (t : ℝ) := by
  rfl

/-- If $f : \mathbb{R} \to E$ agrees with $z$ on $(0, t)$, then `rlIntegralMap α T hα hT z t`
equals the Riemann–Liouville fractional integral of $f$ at $t$. -/
theorem rlIntegralMap_apply_eq_of_eqOn {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {z : C(Set.Icc (0 : ℝ) T, E)} {f : ℝ → E} {t : Set.Icc (0 : ℝ) T}
    (hf : ∀ s (hs : s ∈ Set.Ioo 0 (t : ℝ)),
      f s = z ⟨s, ⟨hs.1.le, hs.2.le.trans t.2.2⟩⟩) :
    rlIntegralMap α T hα hT z t = MeasureTheory.riemannLiouvilleIntegral α 0 f (t : ℝ) := by
  rw [rlIntegralMap_apply]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
  rw [Set.projIcc_of_mem hT hs_mem, hf s hs]

/-- At $t = 0$, the Riemann–Liouville fractional integral vanishes. -/
theorem rlIntegralMap_zero_time (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) :
    rlIntegralMap α T hα hT z ⟨0, ⟨le_rfl, hT⟩⟩ = 0 := by
  rw [rlIntegralMap_apply]
  exact MeasureTheory.riemannLiouvilleIntegral_same α 0 _

/-- Linearity of `rlIntegralMap` with respect to subtraction. -/
theorem rlIntegralMap_sub (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (z₁ z₂ : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    rlIntegralMap α T hα hT (z₁ - z₂) t =
      rlIntegralMap α T hα hT z₁ t - rlIntegralMap α T hα hT z₂ t := by
  rw [rlIntegralMap_apply, rlIntegralMap_apply, rlIntegralMap_apply]
  have h1 : RiemannLiouvilleIntegrable α 0 (fun s ↦ z₁ (Set.projIcc 0 T hT s)) (t : ℝ) :=
    (continuous_comp_projIcc hT z₁).continuousOn.riemannLiouvilleIntegrable hα
  have h2 : RiemannLiouvilleIntegrable α 0 (fun s ↦ z₂ (Set.projIcc 0 T hT s)) (t : ℝ) :=
    (continuous_comp_projIcc hT z₂).continuousOn.riemannLiouvilleIntegrable hα
  have hfun : (fun s ↦ (z₁ - z₂) (Set.projIcc 0 T hT s)) =
      (fun s ↦ z₁ (Set.projIcc 0 T hT s)) - (fun s ↦ z₂ (Set.projIcc 0 T hT s)) := rfl
  rw [hfun, MeasureTheory.riemannLiouvilleIntegral_sub h1 h2]

/-- Uniform bound on `rlIntegralMap`: if $\|z(s)\| \le R$ for all $s \in [0, T]$, then
$\|(I_{0^+}^\alpha z)(t)\| \le R t^\alpha / \Gamma(\alpha + 1)$. -/
theorem norm_rlIntegralMap_le {α T R : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {z : C(Set.Icc (0 : ℝ) T, E)} (hR : ∀ s, ‖z s‖ ≤ R) (t : Set.Icc (0 : ℝ) T) :
    ‖rlIntegralMap α T hα hT z t‖ ≤ R * (t : ℝ) ^ α / Real.Gamma (α + 1) := by
  rw [rlIntegralMap_apply]
  simpa only [sub_zero] using
    MeasureTheory.norm_riemannLiouvilleIntegral_le hα t.2.1 (M := R)
      (f := fun s ↦ z (Set.projIcc 0 T hT s)) fun s _ ↦ hR _

/-- Pointwise bound on `rlIntegralMap` in terms of the Bielecki norm and the Mittag-Leffler
weight integral: for $0 < \alpha < 1$ and $\theta > 0$,
$\|(I_{0^+}^\alpha z)(t)\| \le \|z\|_B (E_\alpha(\theta t^\alpha) - 1) / \theta$. -/
theorem norm_rlIntegralMap_le_bieleckiNorm_sub_one {α θ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hT : 0 ≤ T) (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖rlIntegralMap α T hα0 hT z t‖ ≤
      bieleckiNorm α θ T hα0 hθ.le z * ((mittagLefflerWeight α θ (t : ℝ) - 1) / θ) := by
  rw [rlIntegralMap_apply, MeasureTheory.riemannLiouvilleIntegral_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_w :
      IntegrableOn
        (fun s : ℝ ↦
          ((t : ℝ) - s) ^ (α - 1) / Real.Gamma α *
            (bieleckiNorm α θ T hα0 hθ.le z * mittagLefflerWeight α θ s))
        (Set.Ioo 0 (t : ℝ)) := by
    have hml : RiemannLiouvilleIntegrable α 0
        (bieleckiNorm α θ T hα0 hθ.le z • mittagLefflerWeight α θ) (t : ℝ) :=
      ((continuousOn_mittagLefflerWeight hα0 θ).mono
        (fun s (hs : s ∈ Set.Icc 0 (t : ℝ)) ↦ hs.1)).riemannLiouvilleIntegrable hα0 |>.smul _
    rw [riemannLiouvilleIntegrable_iff] at hml
    simpa only [Pi.smul_apply, smul_eq_mul] using hml
  have hle :
      ‖∫ s in Set.Ioo 0 (t : ℝ),
          (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) • z (Set.projIcc 0 T hT s)‖ ≤
      ∫ s in Set.Ioo 0 (t : ℝ),
          ((t : ℝ) - s) ^ (α - 1) / Real.Gamma α *
            (bieleckiNorm α θ T hα0 hθ.le z * mittagLefflerWeight α θ s) := by
    refine norm_integral_le_of_norm_le hint_w ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
      abs_of_pos hG]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_pos_of_pos hts _).le hG.le)
    rw [Set.projIcc_of_mem hT hs_mem]
    exact norm_apply_le_bieleckiNorm_mul hα0 hθ.le z ⟨s, hs_mem⟩
  calc ‖∫ s in Set.Ioo 0 (t : ℝ),
          (((t : ℝ) - s) ^ (α - 1) / Real.Gamma α) • z (Set.projIcc 0 T hT s)‖
      ≤ ∫ s in Set.Ioo 0 (t : ℝ),
          ((t : ℝ) - s) ^ (α - 1) / Real.Gamma α *
            (bieleckiNorm α θ T hα0 hθ.le z * mittagLefflerWeight α θ s) := hle
    _ = MeasureTheory.riemannLiouvilleIntegral α 0
          (bieleckiNorm α θ T hα0 hθ.le z • mittagLefflerWeight α θ) (t : ℝ) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        simp only [Pi.smul_apply, smul_eq_mul]
    _ = bieleckiNorm α θ T hα0 hθ.le z *
          MeasureTheory.riemannLiouvilleIntegral α 0 (mittagLefflerWeight α θ) (t : ℝ) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    _ = bieleckiNorm α θ T hα0 hθ.le z * ((mittagLefflerWeight α θ (t : ℝ) - 1) / θ) := by
        rw [riemannLiouvilleIntegral_mittagLefflerWeight hα0 hα1 hθ.ne' t.2.1]

/-- Bielecki-weighted bound on `rlIntegralMap`: for $0 < \alpha < 1$ and $\theta > 0$,
$\|(I_{0^+}^\alpha z)(t)\| \le \|z\|_B \cdot E_\alpha(\theta t^\alpha) / \theta$. -/
theorem norm_rlIntegralMap_le_bieleckiNorm {α θ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hT : 0 ≤ T) (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖rlIntegralMap α T hα0 hT z t‖ ≤
      bieleckiNorm α θ T hα0 hθ.le z * (mittagLefflerWeight α θ (t : ℝ) / θ) := by
  refine (norm_rlIntegralMap_le_bieleckiNorm_sub_one hα0 hα1 hθ hT z t).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hθ.le)
    (bieleckiNorm_nonneg α θ T hα0 hθ.le z)

/-- Pointwise bound on `rlIntegralMap` combining the Bielecki norm and $t^\alpha / \Gamma(\alpha
+ 1)$: for $\alpha > 0$ and $\theta \ge 0$,
$\|(I_{0^+}^\alpha z)(t)\| \le \|z\|_B E_\alpha(\theta t^\alpha) t^\alpha / \Gamma(\alpha + 1)$.
-/
theorem norm_rlIntegralMap_le_bieleckiNorm_mul_rpow {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ)
    (hT : 0 ≤ T) (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    ‖rlIntegralMap α T hα hT z t‖ ≤
      bieleckiNorm α θ T hα hθ z * mittagLefflerWeight α θ (t : ℝ) *
        ((t : ℝ) ^ α / Real.Gamma (α + 1)) := by
  rw [rlIntegralMap_apply]
  have hbound : ∀ s ∈ Set.Ioo 0 (t : ℝ),
      ‖z (Set.projIcc 0 T hT s)‖ ≤
        bieleckiNorm α θ T hα hθ z * mittagLefflerWeight α θ (t : ℝ) := by
    intro s hs
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    rw [Set.projIcc_of_mem hT hs_mem]
    exact (norm_apply_le_bieleckiNorm_mul hα hθ z ⟨s, hs_mem⟩).trans
      (mul_le_mul_of_nonneg_left (mittagLefflerWeight_mono hα hθ hs.1.le hs.2.le)
        (bieleckiNorm_nonneg α θ T hα hθ z))
  have hle := MeasureTheory.norm_riemannLiouvilleIntegral_le hα t.2.1 hbound
  simpa only [sub_zero, mul_div_assoc] using hle

/-- Elementary scalar integral $\int_a^b (b - s)^{\alpha - 1}\,\mathrm{d}s =
(b - a)^\alpha / \alpha$ for $\alpha > 0$ and $a \le b$. -/
private lemma integral_Ioo_sub_rpow_eq {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫ s in Set.Ioo a b, (b - s) ^ (α - 1) = (b - a) ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) b (a := a) (b := b)
  simp only [sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero]

/-- Elementary scalar integral $\int_0^a (b - s)^{\alpha - 1}\,\mathrm{d}s =
(b^\alpha - (b - a)^\alpha) / \alpha$ for $\alpha > 0$ and $0 \le a$. -/
private lemma integral_Ioo_sub_rpow_prefix {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫ s in Set.Ioo 0 a, (b - s) ^ (α - 1) = (b ^ α - (b - a) ^ α) / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) b (a := 0) (b := a)
  simp only [sub_zero] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel]

/-- Integrability of $s \mapsto (c - s)^{\alpha - 1}$ on $(a, b)$ when $\alpha > 0$ and
$a \le b$. -/
private lemma integrableOn_sub_rpow_Ioo_of_le {α a b c : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (c - s) ^ (α - 1)) (Set.Ioo a b) := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (c - b) (c - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc := hi.comp_sub_left c
  simp only [sub_sub_cancel] at hc
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hc.symm

/-- Core ordered $\alpha$-Hölder estimate for `rlIntegralMap` when $t_1 \le t_2$. -/
private lemma norm_rlIntegralMap_sub_le_of_le {α T R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) {z : C(Set.Icc (0 : ℝ) T, E)} (hR : ∀ s, ‖z s‖ ≤ R)
    {t₁ t₂ : Set.Icc (0 : ℝ) T} (h12 : (t₁ : ℝ) ≤ (t₂ : ℝ)) :
    ‖rlIntegralMap α T hα0 hT z t₂ - rlIntegralMap α T hα0 hT z t₁‖ ≤
      (2 * R / Real.Gamma (α + 1)) * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α := by
  rcases h12.eq_or_lt with hEq | hlt
  · have ht : t₁ = t₂ := Subtype.ext hEq
    subst ht
    simp [Real.zero_rpow hα0.ne']
  have hR_nn : 0 ≤ R := (norm_nonneg (z t₁)).trans (hR t₁)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let f : ℝ → E := fun s ↦ z (Set.projIcc 0 T hT s)
  have hf_cont : Continuous f := continuous_comp_projIcc hT z
  have hf_le : ∀ s : ℝ, ‖f s‖ ≤ R := fun s ↦ hR _
  let K₂ : ℝ → E := fun s ↦ (((t₂ : ℝ) - s) ^ (α - 1) / Real.Gamma α) • f s
  let K₁ : ℝ → E := fun s ↦ (((t₁ : ℝ) - s) ^ (α - 1) / Real.Gamma α) • f s
  have hK₂_int_full : IntegrableOn K₂ (Set.Ioo 0 (t₂ : ℝ)) := by
    have h := hf_cont.continuousOn.riemannLiouvilleIntegrable (a := 0) (x := (t₂ : ℝ)) hα0
    rwa [riemannLiouvilleIntegrable_iff] at h
  have hK₁_int : IntegrableOn K₁ (Set.Ioo 0 (t₁ : ℝ)) := by
    have h := hf_cont.continuousOn.riemannLiouvilleIntegrable (a := 0) (x := (t₁ : ℝ)) hα0
    rwa [riemannLiouvilleIntegrable_iff] at h
  have hK₂_int₁ : IntegrableOn K₂ (Set.Ioo 0 (t₁ : ℝ)) :=
    hK₂_int_full.mono_set (Set.Ioo_subset_Ioo_right hlt.le)
  have hK₂_int₂ : IntegrableOn K₂ (Set.Ioo (t₁ : ℝ) (t₂ : ℝ)) :=
    hK₂_int_full.mono_set (Set.Ioo_subset_Ioo_left t₁.2.1)
  have hsplit :
      ∫ s in Set.Ioo 0 (t₂ : ℝ), K₂ s =
        (∫ s in Set.Ioo 0 (t₁ : ℝ), K₂ s) + ∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s := by
    have hi₁ : IntervalIntegrable K₂ volume 0 (t₁ : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.2.1).mpr hK₂_int₁
    have hi₂ : IntervalIntegrable K₂ volume (t₁ : ℝ) (t₂ : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hK₂_int₂
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    rw [intervalIntegral.integral_of_le t₁.2.1, intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_of_le t₂.2.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadd
    exact hadd.symm
  have hdiff_eq :
      rlIntegralMap α T hα0 hT z t₂ - rlIntegralMap α T hα0 hT z t₁ =
        (∫ s in Set.Ioo 0 (t₁ : ℝ), (K₂ s - K₁ s)) +
          ∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s := by
    rw [rlIntegralMap_apply, rlIntegralMap_apply, MeasureTheory.riemannLiouvilleIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def]
    change (∫ s in Set.Ioo 0 (t₂ : ℝ), K₂ s) - (∫ s in Set.Ioo 0 (t₁ : ℝ), K₁ s) = _
    rw [hsplit, integral_sub hK₂_int₁ hK₁_int]
    abel
  have hp₁ : IntegrableOn (fun s : ℝ ↦ ((t₁ : ℝ) - s) ^ (α - 1)) (Set.Ioo 0 (t₁ : ℝ)) :=
    integrableOn_sub_rpow_Ioo_of_le hα0 t₁.2.1
  have hp₂ : IntegrableOn (fun s : ℝ ↦ ((t₂ : ℝ) - s) ^ (α - 1)) (Set.Ioo 0 (t₁ : ℝ)) :=
    integrableOn_sub_rpow_Ioo_of_le hα0 t₁.2.1
  have hdom₁_int :
      IntegrableOn
        (fun s : ℝ ↦
          (R / Real.Gamma α) * (((t₁ : ℝ) - s) ^ (α - 1) - ((t₂ : ℝ) - s) ^ (α - 1)))
        (Set.Ioo 0 (t₁ : ℝ)) :=
    (hp₁.sub hp₂).const_mul (R / Real.Gamma α)
  have hdom₂_int :
      IntegrableOn (fun s : ℝ ↦ (R / Real.Gamma α) * ((t₂ : ℝ) - s) ^ (α - 1))
        (Set.Ioo (t₁ : ℝ) (t₂ : ℝ)) :=
    (integrableOn_sub_rpow_Ioo_of_le hα0 hlt.le).const_mul (R / Real.Gamma α)
  have hterm₁ :
      ‖∫ s in Set.Ioo 0 (t₁ : ℝ), (K₂ s - K₁ s)‖ ≤
        (R / Real.Gamma (α + 1)) *
          ((t₁ : ℝ) ^ α - (t₂ : ℝ) ^ α + ((t₂ : ℝ) - (t₁ : ℝ)) ^ α) := by
    have hnorm :
        ‖∫ s in Set.Ioo 0 (t₁ : ℝ), (K₂ s - K₁ s)‖ ≤
          ∫ s in Set.Ioo 0 (t₁ : ℝ),
            (R / Real.Gamma α) * (((t₁ : ℝ) - s) ^ (α - 1) - ((t₂ : ℝ) - s) ^ (α - 1)) := by
      refine norm_integral_le_of_norm_le hdom₁_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 0 < (t₁ : ℝ) - s := sub_pos.mpr hs.2
      have h2s : 0 < (t₂ : ℝ) - s := by linarith
      have hker : ((t₂ : ℝ) - s) ^ (α - 1) ≤ ((t₁ : ℝ) - s) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos h1s (by linarith) (by linarith)
      have hsub_smul :
          K₂ s - K₁ s =
            ((((t₂ : ℝ) - s) ^ (α - 1) - ((t₁ : ℝ) - s) ^ (α - 1)) / Real.Gamma α) • f s := by
        dsimp only [K₂, K₁]
        rw [← sub_smul, sub_div]
      rw [hsub_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hG,
        abs_of_nonpos (sub_nonpos.mpr hker), neg_sub]
      calc (((t₁ : ℝ) - s) ^ (α - 1) - ((t₂ : ℝ) - s) ^ (α - 1)) / Real.Gamma α * ‖f s‖
          ≤ (((t₁ : ℝ) - s) ^ (α - 1) - ((t₂ : ℝ) - s) ^ (α - 1)) / Real.Gamma α * R :=
            mul_le_mul_of_nonneg_left (hf_le s)
              (div_nonneg (sub_nonneg.mpr hker) hG.le)
        _ = (R / Real.Gamma α) * (((t₁ : ℝ) - s) ^ (α - 1) - ((t₂ : ℝ) - s) ^ (α - 1)) := by ring
    refine hnorm.trans_eq ?_
    rw [integral_const_mul, integral_sub hp₁ hp₂,
      integral_Ioo_sub_rpow_eq hα0 t₁.2.1, integral_Ioo_sub_rpow_prefix hα0 t₁.2.1,
      sub_zero, Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hG.ne']
    ring
  have hterm₂ :
      ‖∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s‖ ≤
        (R / Real.Gamma (α + 1)) * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α := by
    have hnorm :
        ‖∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s‖ ≤
          ∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ),
            (R / Real.Gamma α) * ((t₂ : ℝ) - s) ^ (α - 1) := by
      refine norm_integral_le_of_norm_le hdom₂_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2s : 0 < (t₂ : ℝ) - s := sub_pos.mpr hs.2
      dsimp only [K₂]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos h2s _),
        abs_of_pos hG]
      calc ((t₂ : ℝ) - s) ^ (α - 1) / Real.Gamma α * ‖f s‖
          ≤ ((t₂ : ℝ) - s) ^ (α - 1) / Real.Gamma α * R :=
            mul_le_mul_of_nonneg_left (hf_le s)
              (div_nonneg (Real.rpow_pos_of_pos h2s _).le hG.le)
        _ = (R / Real.Gamma α) * ((t₂ : ℝ) - s) ^ (α - 1) := by ring
    refine hnorm.trans_eq ?_
    rw [integral_const_mul, integral_Ioo_sub_rpow_eq hα0 hlt.le, Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hG.ne']
  have hpow_le : (t₁ : ℝ) ^ α ≤ (t₂ : ℝ) ^ α := Real.rpow_le_rpow t₁.2.1 hlt.le hα0.le
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  calc ‖rlIntegralMap α T hα0 hT z t₂ - rlIntegralMap α T hα0 hT z t₁‖
      = ‖(∫ s in Set.Ioo 0 (t₁ : ℝ), (K₂ s - K₁ s)) +
          ∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s‖ := by rw [hdiff_eq]
    _ ≤ ‖∫ s in Set.Ioo 0 (t₁ : ℝ), (K₂ s - K₁ s)‖ +
          ‖∫ s in Set.Ioo (t₁ : ℝ) (t₂ : ℝ), K₂ s‖ := norm_add_le _ _
    _ ≤ (R / Real.Gamma (α + 1)) *
          ((t₁ : ℝ) ^ α - (t₂ : ℝ) ^ α + ((t₂ : ℝ) - (t₁ : ℝ)) ^ α) +
        (R / Real.Gamma (α + 1)) * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α := add_le_add hterm₁ hterm₂
    _ = (R / Real.Gamma (α + 1)) *
          (2 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α + ((t₁ : ℝ) ^ α - (t₂ : ℝ) ^ α)) := by ring
    _ ≤ (R / Real.Gamma (α + 1)) * (2 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hR_nn hG1.le)
        linarith
    _ = (2 * R / Real.Gamma (α + 1)) * ((t₂ : ℝ) - (t₁ : ℝ)) ^ α := by ring

/-- $\alpha$-Hölder modulus of continuity of the Riemann–Liouville fractional integral operator on
$C([0, T], E)$: for $0 < \alpha < 1$ and $\|z\|_\infty \le R$,
$\|(I_{0^+}^\alpha z)(t_2) - (I_{0^+}^\alpha z)(t_1)\| \le
\frac{2 R}{\Gamma(\alpha + 1)} |t_2 - t_1|^\alpha$. -/
theorem norm_rlIntegralMap_sub_le {α T R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {z : C(Set.Icc (0 : ℝ) T, E)} (hR : ∀ s, ‖z s‖ ≤ R) (t₁ t₂ : Set.Icc (0 : ℝ) T) :
    ‖rlIntegralMap α T hα0 hT z t₂ - rlIntegralMap α T hα0 hT z t₁‖ ≤
      (2 * R / Real.Gamma (α + 1)) * |(t₂ : ℝ) - (t₁ : ℝ)| ^ α := by
  rcases le_total (t₁ : ℝ) (t₂ : ℝ) with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact norm_rlIntegralMap_sub_le_of_le hα0 hα1 hT hR h12
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact norm_rlIntegralMap_sub_le_of_le hα0 hα1 hT hR h21

end RLIntegralMap

section FunctionSubsetDefs

/-- The set $C(J, B_R)$ of continuous maps $[0, T] \to E$ bounded pointwise by $R$. -/
def closedBallSet (T R : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Set (C(Set.Icc (0 : ℝ) T, E)) :=
  {z | ∀ t, ‖z t‖ ≤ R}

/-- The set $C_L(J, E)$ of $L$-Lipschitz continuous maps $[0, T] \to E$. -/
def lipschitzSet (T L : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Set (C(Set.Icc (0 : ℝ) T, E)) :=
  {z | ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂|}

/-- The set $C_L(J, B_R)$ of $L$-Lipschitz continuous maps $[0, T] \to B_R$. -/
def lipschitzBallSet (T L R : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Set (C(Set.Icc (0 : ℝ) T, E)) :=
  {z | (∀ t, ‖z t‖ ≤ R) ∧ ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂|}

/-- The set $C_L^\alpha(J, B_R)$ of $\alpha$-Hölder continuous maps $[0, T] \to B_R$ with
modulus constant $L$. -/
def holderBallSet (α T L R : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Set (C(Set.Icc (0 : ℝ) T, E)) :=
  {z | (∀ t, ‖z t‖ ≤ R) ∧ ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂| ^ α}

end FunctionSubsetDefs

section FunctionSubsetAPI

variable {E : Type*} [NormedAddCommGroup E]

/-- Membership characterization for `closedBallSet`. -/
@[simp]
theorem mem_closedBallSet_iff {T R : ℝ} {z : C(Set.Icc (0 : ℝ) T, E)} :
    z ∈ closedBallSet T R E ↔ ∀ t, ‖z t‖ ≤ R := by
  rfl

/-- Membership characterization for `lipschitzSet`. -/
@[simp]
theorem mem_lipschitzSet_iff {T L : ℝ} {z : C(Set.Icc (0 : ℝ) T, E)} :
    z ∈ lipschitzSet T L E ↔ ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂| := by
  rfl

/-- Membership characterization for `lipschitzBallSet`. -/
@[simp]
theorem mem_lipschitzBallSet_iff {T L R : ℝ} {z : C(Set.Icc (0 : ℝ) T, E)} :
    z ∈ lipschitzBallSet T L R E ↔
      (∀ t, ‖z t‖ ≤ R) ∧ ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂| := by
  rfl

/-- Membership characterization for `holderBallSet`. -/
@[simp]
theorem mem_holderBallSet_iff {α T L R : ℝ} {z : C(Set.Icc (0 : ℝ) T, E)} :
    z ∈ holderBallSet α T L R E ↔
      (∀ t, ‖z t‖ ≤ R) ∧ ∀ t₁ t₂, ‖z t₁ - z t₂‖ ≤ L * |(t₁ : ℝ) - t₂| ^ α := by
  rfl

/-- The zero function belongs to `closedBallSet T R E` whenever $0 \le R$. -/
theorem zero_mem_closedBallSet {T R : ℝ} (hR : 0 ≤ R) :
    (0 : C(Set.Icc (0 : ℝ) T, E)) ∈ closedBallSet T R E := by
  intro t
  simpa using hR

/-- The zero function belongs to `lipschitzBallSet T L R E` whenever $0 \le L$ and $0 \le R$. -/
theorem zero_mem_lipschitzBallSet {T L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (0 : C(Set.Icc (0 : ℝ) T, E)) ∈ lipschitzBallSet T L R E := by
  refine ⟨fun _ ↦ by simpa using hR, fun t₁ t₂ ↦ ?_⟩
  simpa using mul_nonneg hL (abs_nonneg ((t₁ : ℝ) - t₂))

/-- The zero function belongs to `holderBallSet α T L R E` whenever $0 \le L$ and $0 \le R$. -/
theorem zero_mem_holderBallSet {α T L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (0 : C(Set.Icc (0 : ℝ) T, E)) ∈ holderBallSet α T L R E := by
  refine ⟨fun _ ↦ by simpa using hR, fun t₁ t₂ ↦ ?_⟩
  simpa using mul_nonneg hL (Real.rpow_nonneg (abs_nonneg ((t₁ : ℝ) - t₂)) α)

variable [NormedSpace ℝ E]

/-- The closed ball subset $C(J, B_R)$ is closed in `BieleckiSpace`. -/
theorem isClosed_closedBallSet_bielecki (α θ T R : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) :
    IsClosed {x : BieleckiSpace α θ T hα hθ E | x.toFun ∈ closedBallSet T R E} := by
  have heq :
      {x : BieleckiSpace α θ T hα hθ E | x.toFun ∈ closedBallSet T R E} =
        ⋂ t : Set.Icc (0 : ℝ) T, {x : BieleckiSpace α θ T hα hθ E | ‖x.toFun t‖ ≤ R} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun t ↦
    isClosed_le (BieleckiSpace.continuous_eval t).norm continuous_const

/-- The Lipschitz-ball subset $C_L(J, B_R)$ is closed in `BieleckiSpace`. -/
theorem isClosed_lipschitzBallSet_bielecki (α θ T L R : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) :
    IsClosed {x : BieleckiSpace α θ T hα hθ E | x.toFun ∈ lipschitzBallSet T L R E} := by
  have heq :
      {x : BieleckiSpace α θ T hα hθ E | x.toFun ∈ lipschitzBallSet T L R E} =
        {x : BieleckiSpace α θ T hα hθ E | x.toFun ∈ closedBallSet T R E} ∩
          ⋂ t₁ : Set.Icc (0 : ℝ) T, ⋂ t₂ : Set.Icc (0 : ℝ) T,
            {x : BieleckiSpace α θ T hα hθ E |
              ‖x.toFun t₁ - x.toFun t₂‖ ≤ L * |(t₁ : ℝ) - t₂|} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_lipschitzBallSet_iff, Set.mem_inter_iff,
      mem_closedBallSet_iff, Set.mem_iInter]
  rw [heq]
  refine (isClosed_closedBallSet_bielecki α θ T R hα hθ).inter ?_
  refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
  exact isClosed_le
    ((BieleckiSpace.continuous_eval t₁).sub (BieleckiSpace.continuous_eval t₂)).norm
    continuous_const

/-- The $\alpha$-Hölder-ball subset $C_L^\alpha(J, B_R)$ is closed in `BieleckiSpace`. -/
theorem isClosed_holderBallSet_bielecki (α β θ T L R : ℝ) (hβ : 0 < β) (hθ : 0 ≤ θ) :
    IsClosed {x : BieleckiSpace β θ T hβ hθ E | x.toFun ∈ holderBallSet α T L R E} := by
  have heq :
      {x : BieleckiSpace β θ T hβ hθ E | x.toFun ∈ holderBallSet α T L R E} =
        {x : BieleckiSpace β θ T hβ hθ E | x.toFun ∈ closedBallSet T R E} ∩
          ⋂ t₁ : Set.Icc (0 : ℝ) T, ⋂ t₂ : Set.Icc (0 : ℝ) T,
            {x : BieleckiSpace β θ T hβ hθ E |
              ‖x.toFun t₁ - x.toFun t₂‖ ≤ L * |(t₁ : ℝ) - t₂| ^ α} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_holderBallSet_iff, Set.mem_inter_iff,
      mem_closedBallSet_iff, Set.mem_iInter]
  rw [heq]
  refine (isClosed_closedBallSet_bielecki β θ T R hβ hθ).inter ?_
  refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
  exact isClosed_le
    ((BieleckiSpace.continuous_eval t₁).sub (BieleckiSpace.continuous_eval t₂)).norm
    continuous_const

/-- Every constant-initial-value fiber $\{z \in \mathcal{B} \mid z(0) = a\}$ is closed in
`BieleckiSpace`. -/
theorem isClosed_fiber_bielecki (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (a : E) :
    IsClosed {x : BieleckiSpace α θ T hα hθ E | x.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a} :=
  isClosed_eq (BieleckiSpace.continuous_eval ⟨0, ⟨le_rfl, hT⟩⟩) continuous_const

/-- Every constant-initial-value fiber $\{z \in \mathcal{B} \mid z(0) = a\}$ is nonempty in
`BieleckiSpace`, witnessed by the constant map $t \mapsto a$. -/
theorem nonempty_fiber_bielecki (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (a : E) :
    {x : BieleckiSpace α θ T hα hθ E | x.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a}.Nonempty :=
  ⟨⟨ContinuousMap.const _ a⟩, rfl⟩

end FunctionSubsetAPI

end Papers.arxiv_2007_09139
