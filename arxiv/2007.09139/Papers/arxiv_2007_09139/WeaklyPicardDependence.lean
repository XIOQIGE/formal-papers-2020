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

public import PaperLib.Topology.FixedPoint.PicardOperator
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2007_09139.BieleckiSpace

/-!
# Weakly Picard Operator Theory and Pompeiu–Hausdorff Data Dependence

This module formalizes the free initial-value fractional functional operator on the
Mittag-Leffler–Bielecki Banach space, its fiberwise Picard decomposition and weakly Picard
property, exact solution-set cardinality relative to both the ambient Banach space and closed
balls, Pompeiu–Hausdorff data dependence for solution sets under perturbations of the right-hand
side, the zero-perturbation uniqueness specialization, and a joint non-vacuity witness. All
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2007_09139

open Filter Set
open scoped NNReal Topology

section FreeOperatorDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The free initial-value fractional functional operator acting on $C([0, T], E)$, sending
$z \mapsto \bigl(t \mapsto f(t, z(0) + (I_{0^+}^\alpha z)(t), z(t))\bigr)$. -/
noncomputable def freeOperatorFun {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (z : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) where
  toFun t := f t (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t) (z t)
  continuous_toFun := by
    have harg : Continuous
        (fun t : Set.Icc (0 : ℝ) T ↦
          (t, (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t, z t))) :=
      continuous_id.prodMk
        ((continuous_const.add (rlIntegralMap α T hα hT z).continuous).prodMk z.continuous)
    exact hf_cont.comp harg

/-- The free initial-value fractional functional operator lifted to `BieleckiSpace`. -/
noncomputable def freeOperator {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (z : BieleckiSpace α θ T hα hθ E) : BieleckiSpace α θ T hα hθ E :=
  ⟨freeOperatorFun hα hT f hf_cont z.toFun⟩

/-- Solution reconstruction map sending a continuous derivative profile $z \in C([0, T], E)$ to
$x_z(t) = z(0) + (I_{0^+}^\alpha z)(t)$. -/
noncomputable def freeReconstruction {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) :=
  ContinuousMap.const (Set.Icc (0 : ℝ) T) (z ⟨0, ⟨le_rfl, hT⟩⟩) + rlIntegralMap α T hα hT z

/-- Fixed-point set of the free initial-value fractional functional equation in $C([0, T], E)$. -/
def freeFixedPoints {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) : Set (C(Set.Icc (0 : ℝ) T, E)) :=
  {z | ∀ t, z t = f t (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t) (z t)}

/-- Solution set of the free initial-value integral equation in $C([0, T], E)$, obtained as the
image of `freeFixedPoints` under `freeReconstruction`. -/
noncomputable def freeSolutionSet {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) : Set (C(Set.Icc (0 : ℝ) T, E)) :=
  freeReconstruction hα hT '' freeFixedPoints hα hT f

/-- The free solution set viewed as a subset of `BieleckiSpace`. -/
noncomputable def freeSolutionSetBielecki {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) : Set (BieleckiSpace α θ T hα hθ E) :=
  BieleckiSpace.toFun ⁻¹' freeSolutionSet hα hT f

/-- Constant-initial-value fiber $\{z \in \mathcal{B} \mid z(0) = a\}$ in `BieleckiSpace`. -/
def fiberBielecki (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (a : E) :
    Set (BieleckiSpace α θ T hα hθ E) :=
  {z | z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a}

end FreeOperatorDefs

section FreeOperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of `freeOperatorFun`. -/
@[simp]
theorem freeOperatorFun_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    freeOperatorFun hα hT f hf_cont z t =
      f t (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t) (z t) := by
  rfl

/-- Definitional equation for `freeOperator`. -/
theorem freeOperator_def {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2)) :
    freeOperator hα hθ hT f hf_cont =
      fun z : BieleckiSpace α θ T hα hθ E ↦ ⟨freeOperatorFun hα hT f hf_cont z.toFun⟩ := by
  rfl

/-- Underlying continuous map of `freeOperator`. -/
@[simp]
theorem freeOperator_toFun {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (z : BieleckiSpace α θ T hα hθ E) :
    (freeOperator hα hθ hT f hf_cont z).toFun = freeOperatorFun hα hT f hf_cont z.toFun := by
  rfl

/-- Definitional equation for `freeReconstruction`. -/
theorem freeReconstruction_def {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    (freeReconstruction hα hT (E := E)) =
      fun z ↦ ContinuousMap.const (Set.Icc (0 : ℝ) T) (z ⟨0, ⟨le_rfl, hT⟩⟩) +
        rlIntegralMap α T hα hT z := by
  rfl

/-- Pointwise evaluation of `freeReconstruction`. -/
@[simp]
theorem freeReconstruction_apply {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    freeReconstruction hα hT z t = z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t := by
  rfl

/-- At $t = 0$, the reconstructed solution recovers the initial value $z(0)$. -/
theorem freeReconstruction_zero {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (z : C(Set.Icc (0 : ℝ) T, E)) :
    freeReconstruction hα hT z ⟨0, ⟨le_rfl, hT⟩⟩ = z ⟨0, ⟨le_rfl, hT⟩⟩ := by
  rw [freeReconstruction_apply, rlIntegralMap_zero_time, add_zero]

/-- Definitional equation for `freeFixedPoints`. -/
theorem freeFixedPoints_def {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) :
    freeFixedPoints hα hT f =
      {z | ∀ t, z t = f t (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t) (z t)} := by
  rfl

/-- Membership characterization for `freeFixedPoints`. -/
@[simp]
theorem mem_freeFixedPoints_iff {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) {z : C(Set.Icc (0 : ℝ) T, E)} :
    z ∈ freeFixedPoints hα hT f ↔
      ∀ t, z t = f t (z ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα hT z t) (z t) := by
  rfl

/-- Definitional equation for `freeSolutionSet`. -/
theorem freeSolutionSet_def {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) :
    freeSolutionSet hα hT f = freeReconstruction hα hT '' freeFixedPoints hα hT f := by
  rfl

/-- Membership characterization for `freeSolutionSet`. -/
@[simp]
theorem mem_freeSolutionSet_iff {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) {x : C(Set.Icc (0 : ℝ) T, E)} :
    x ∈ freeSolutionSet hα hT f ↔
      ∃ z ∈ freeFixedPoints hα hT f, freeReconstruction hα hT z = x := by
  rfl

/-- Definitional equation for `freeSolutionSetBielecki`. -/
theorem freeSolutionSetBielecki_def {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) :
    freeSolutionSetBielecki hα hθ hT f = BieleckiSpace.toFun ⁻¹' freeSolutionSet hα hT f := by
  rfl

/-- Membership characterization for `freeSolutionSetBielecki`. -/
@[simp]
theorem mem_freeSolutionSetBielecki_iff {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E) {x : BieleckiSpace α θ T hα hθ E} :
    x ∈ freeSolutionSetBielecki hα hθ hT f ↔ x.toFun ∈ freeSolutionSet hα hT f := by
  rfl

/-- Definitional equation for `fiberBielecki`. -/
theorem fiberBielecki_def (α θ T : ℝ) (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (a : E) :
    fiberBielecki α θ T hα hθ hT a = {z | z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a} := by
  rfl

/-- Membership characterization for `fiberBielecki`. -/
@[simp]
theorem mem_fiberBielecki_iff {α θ T : ℝ} {hα : 0 < α} {hθ : 0 ≤ θ} {hT : 0 ≤ T} {a : E}
    {z : BieleckiSpace α θ T hα hθ E} :
    z ∈ fiberBielecki α θ T hα hθ hT a ↔ z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a := by
  rfl

/-- The fixed-point set of `freeOperator` in `BieleckiSpace` is the preimage of
`freeFixedPoints` under `BieleckiSpace.toFun`. -/
theorem fixedPoints_freeOperator_eq {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2)) :
    Function.fixedPoints (freeOperator hα hθ hT f hf_cont) =
      BieleckiSpace.toFun ⁻¹' freeFixedPoints hα hT f := by
  ext z
  simp only [Function.mem_fixedPoints_iff, Set.mem_preimage, mem_freeFixedPoints_iff,
    BieleckiSpace.ext_iff, ContinuousMap.ext_iff, freeOperator_toFun, freeOperatorFun_apply]
  exact forall_congr' fun _ ↦ eq_comm

end FreeOperatorAPI

section WeaklyPicardAndCardinality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When $f(0, x, x) = x$ for all $x \in E$, the free operator preserves evaluation at $t = 0$. -/
theorem freeOperator_eval_zero {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (z : BieleckiSpace α θ T hα hθ E) :
    (freeOperator hα hθ hT f hf_cont z).toFun ⟨0, ⟨le_rfl, hT⟩⟩ =
      z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ := by
  rw [freeOperator_toFun, freeOperatorFun_apply, rlIntegralMap_zero_time, add_zero, hf0]

/-- Every constant-initial-value fiber is invariant under the free operator. -/
theorem freeOperator_mapsTo_fiber {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (f : Set.Icc (0 : ℝ) T → E → E → E)
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (a : E) :
    Set.MapsTo (freeOperator hα hθ hT f hf_cont)
      (fiberBielecki α θ T hα hθ hT a) (fiberBielecki α θ T hα hθ hT a) := by
  intro z hz
  rw [mem_fiberBielecki_iff] at hz ⊢
  rw [freeOperator_eval_zero hα hθ hT f hf_cont hf0 z, hz]

/-- Master Bielecki-distance estimate for the free operator, separating the initial-value
discrepancy at $t = 0$ from the Bielecki-norm contraction term. -/
theorem dist_freeOperator_le {α θ T M₂ M₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (z₁ z₂ : BieleckiSpace α θ T hα0 hθ.le E) :
    dist (freeOperator hα0 hθ.le hT f hf_cont z₁) (freeOperator hα0 hθ.le hT f hf_cont z₂) ≤
      M₂ * ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ +
        (M₂ / θ + M₃) * dist z₁ z₂ := by
  have hC : 0 ≤ M₂ * ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ +
      (M₂ / θ + M₃) * dist z₁ z₂ := by
    positivity
  rw [BieleckiSpace.dist_eq_bieleckiNorm, bieleckiNorm_le_iff hα0 hθ.le hC]
  intro t
  have hw_pos : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα0 hθ.le t.2.1
  have hw_one : 1 ≤ mittagLefflerWeight α θ (t : ℝ) := one_le_mittagLefflerWeight hα0 hθ.le t.2.1
  rw [div_le_iff₀ hw_pos]
  have hsub :
      (z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα0 hT z₁.toFun t) -
        (z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα0 hT z₂.toFun t) =
      (z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩) +
        rlIntegralMap α T hα0 hT (z₁.toFun - z₂.toFun) t := by
    rw [rlIntegralMap_sub]
    abel
  have h0_le : ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ ≤
      ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ *
        mittagLefflerWeight α θ (t : ℝ) :=
    le_mul_of_one_le_right (norm_nonneg _) hw_one
  have hint_le : ‖rlIntegralMap α T hα0 hT (z₁.toFun - z₂.toFun) t‖ ≤
      dist z₁ z₂ * (mittagLefflerWeight α θ (t : ℝ) / θ) := by
    rw [BieleckiSpace.dist_eq_bieleckiNorm]
    exact norm_rlIntegralMap_le_bieleckiNorm hα0 hα1 hθ hT (z₁.toFun - z₂.toFun) t
  have hz_le : ‖z₁.toFun t - z₂.toFun t‖ ≤
      dist z₁ z₂ * mittagLefflerWeight α θ (t : ℝ) := by
    rw [BieleckiSpace.dist_eq_bieleckiNorm]
    exact norm_apply_le_bieleckiNorm_mul hα0 hθ.le (z₁.toFun - z₂.toFun) t
  calc
    ‖(freeOperator hα0 hθ.le hT f hf_cont z₁).toFun t -
        (freeOperator hα0 hθ.le hT f hf_cont z₂).toFun t‖
      ≤ M₂ * ‖(z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα0 hT z₁.toFun t) -
          (z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα0 hT z₂.toFun t)‖ +
        M₃ * ‖z₁.toFun t - z₂.toFun t‖ :=
        hf_lip t _ _ _ _
    _ ≤ M₂ * (‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ +
          ‖rlIntegralMap α T hα0 hT (z₁.toFun - z₂.toFun) t‖) +
        M₃ * ‖z₁.toFun t - z₂.toFun t‖ := by
        rw [hsub]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM₂) _
    _ ≤ M₂ * (‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ *
            mittagLefflerWeight α θ (t : ℝ) +
          dist z₁ z₂ * (mittagLefflerWeight α θ (t : ℝ) / θ)) +
        M₃ * (dist z₁ z₂ * mittagLefflerWeight α θ (t : ℝ)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add h0_le hint_le) hM₂)
          (mul_le_mul_of_nonneg_left hz_le hM₃)
    _ = (M₂ * ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ +
          (M₂ / θ + M₃) * dist z₁ z₂) * mittagLefflerWeight α θ (t : ℝ) := by
        ring

/-- On each constant-initial-value fiber, the free operator is a Banach contraction with constant
$M_2 / \theta + M_3 < 1$. -/
theorem freeOperator_restrict_contractingWith {α θ T M₂ M₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (a : E) :
    ContractingWith ⟨M₂ / θ + M₃, by positivity⟩
      ((freeOperator_mapsTo_fiber hα0 hθ.le hT f hf_cont hf0 a).restrict
        (freeOperator hα0 hθ.le hT f hf_cont)
        (fiberBielecki α θ T hα0 hθ.le hT a) (fiberBielecki α θ T hα0 hθ.le hT a)) := by
  refine ⟨by exact_mod_cast hθ_cond, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  change dist (freeOperator hα0 hθ.le hT f hf_cont z₁.1)
      (freeOperator hα0 hθ.le hT f hf_cont z₂.1) ≤
    (M₂ / θ + M₃) * dist z₁.1 z₂.1
  have hle := dist_freeOperator_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip z₁.1 z₂.1
  have h1 : z₁.1.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a := z₁.2
  have h2 : z₂.1.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = a := z₂.2
  rw [h1, h2, sub_self, norm_zero, mul_zero, zero_add] at hle
  exact hle

/-- On a Banach space, each fiber restriction of the free operator is a Picard operator. -/
theorem freeOperator_restrict_isPicardOperator [CompleteSpace E] {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (a : E) :
    Metric.IsPicardOperator
      ((freeOperator_mapsTo_fiber hα0 hθ.le hT f hf_cont hf0 a).restrict
        (freeOperator hα0 hθ.le hT f hf_cont)
        (fiberBielecki α θ T hα0 hθ.le hT a) (fiberBielecki α θ T hα0 hθ.le hT a)) := by
  have : CompleteSpace (fiberBielecki α θ T hα0 hθ.le hT a) :=
    (isClosed_fiber_bielecki α θ T hα0 hθ.le hT a).completeSpace_coe
  have : Nonempty (fiberBielecki α θ T hα0 hθ.le hT a) :=
    (nonempty_fiber_bielecki α θ T hα0 hθ.le hT a).to_subtype
  exact Metric.isPicardOperator_of_contractingWith
    (freeOperator_restrict_contractingWith hα0 hα1 hθ hT hf_cont hM₂ hM₃ hθ_cond hf_lip hf0 a)

/-- The free operator is a weakly Picard operator on `BieleckiSpace`, proved by partitioning the
space into its constant-initial-value fibers and applying Rus's partition theorem. -/
theorem freeOperator_isWeaklyPicardOperator [CompleteSpace E] {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) :
    Metric.IsWeaklyPicardOperator (freeOperator hα0 hθ.le hT f hf_cont) := by
  refine Metric.isWeaklyPicardOperator_of_exists_cover
    (fun a : E ↦ fiberBielecki α θ T hα0 hθ.le hT a) ?_
    (freeOperator_mapsTo_fiber hα0 hθ.le hT f hf_cont hf0)
    (freeOperator_restrict_isPicardOperator hα0 hα1 hθ hT hf_cont hM₂ hM₃ hθ_cond hf_lip hf0)
  ext z
  simp only [Set.mem_iUnion, mem_fiberBielecki_iff, Set.mem_univ, iff_true]
  exact ⟨z.toFun ⟨0, ⟨le_rfl, hT⟩⟩, rfl⟩

/-- Elementary choice of Bielecki weight parameter $\theta > 0$ ensuring $M_2 / \theta + M_3 < 1$
whenever $M_2 \ge 0$ and $M_3 < 1$. -/
private lemma exists_theta_cond {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂) (hM₃_lt : M₃ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ M₂ / θ + M₃ < 1 := by
  have h1 : 0 < 1 - M₃ := sub_pos.mpr hM₃_lt
  have h2 : 0 < 2 * (M₂ + 1) := by linarith
  refine ⟨2 * (M₂ + 1) / (1 - M₃), by positivity, ?_⟩
  rw [div_div_eq_mul_div, ← sub_pos]
  have hpos : 0 < (1 - M₃) * (M₂ + 2) / (2 * (M₂ + 1)) := by positivity
  convert hpos using 1
  field_simp [h2.ne']
  ring

/-- Continuous dependence in the Bielecki norm for fixed points of the free fractional functional
equation with respect to their initial values at $t = 0$. -/
theorem bieleckiNorm_sub_le_of_mem_freeFixedPoints {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    {z₁ z₂ : C(Set.Icc (0 : ℝ) T, E)}
    (hz₁ : z₁ ∈ freeFixedPoints hα0 hT f) (hz₂ : z₂ ∈ freeFixedPoints hα0 hT f) :
    bieleckiNorm α θ T hα0 hθ.le (z₁ - z₂) ≤
      M₂ / (1 - (M₂ / θ + M₃)) *
        ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ := by
  let w₁ : BieleckiSpace α θ T hα0 hθ.le E := ⟨z₁⟩
  let w₂ : BieleckiSpace α θ T hα0 hθ.le E := ⟨z₂⟩
  have hw₁ : freeOperator hα0 hθ.le hT f hf_cont w₁ = w₁ := by
    have hmem : w₁ ∈ Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont) := by
      rw [fixedPoints_freeOperator_eq]
      exact hz₁
    exact hmem
  have hw₂ : freeOperator hα0 hθ.le hT f hf_cont w₂ = w₂ := by
    have hmem : w₂ ∈ Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont) := by
      rw [fixedPoints_freeOperator_eq]
      exact hz₂
    exact hmem
  have hle := dist_freeOperator_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip w₁ w₂
  rw [hw₁, hw₂, BieleckiSpace.dist_eq_bieleckiNorm] at hle
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hmul : (1 - (M₂ / θ + M₃)) * bieleckiNorm α θ T hα0 hθ.le (z₁ - z₂) ≤
      M₂ * ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- Uniform continuous dependence on initial values for solutions in `freeSolutionSet`. -/
theorem norm_sub_le_of_mem_freeSolutionSet {α θ T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    {x₁ x₂ : C(Set.Icc (0 : ℝ) T, E)}
    (hx₁ : x₁ ∈ freeSolutionSet hα0 hT f) (hx₂ : x₂ ∈ freeSolutionSet hα0 hT f) :
    ‖x₁ - x₂‖ ≤
      (1 + M₂ / (1 - (M₂ / θ + M₃)) * (mittagLefflerWeight α θ T / θ)) *
        ‖x₁ ⟨0, ⟨le_rfl, hT⟩⟩ - x₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ := by
  rcases hx₁ with ⟨z₁, hz₁, rfl⟩
  rcases hx₂ with ⟨z₂, hz₂, rfl⟩
  rw [freeReconstruction_zero, freeReconstruction_zero]
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hwT : 0 < mittagLefflerWeight α θ T := mittagLefflerWeight_pos hα0 hθ.le hT
  have hC : 0 ≤ (1 + M₂ / (1 - (M₂ / θ + M₃)) * (mittagLefflerWeight α θ T / θ)) *
      ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ := by
    positivity
  rw [ContinuousMap.norm_le _ hC]
  intro t
  have hsub : freeReconstruction hα0 hT z₁ t - freeReconstruction hα0 hT z₂ t =
      (z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩) +
        rlIntegralMap α T hα0 hT (z₁ - z₂) t := by
    rw [freeReconstruction_apply, freeReconstruction_apply, rlIntegralMap_sub]
    abel
  have hzb := bieleckiNorm_sub_le_of_mem_freeFixedPoints hα0 hα1 hθ hT hf_cont hM₂ hM₃ hθ_cond
    hf_lip hz₁ hz₂
  have hrl : ‖rlIntegralMap α T hα0 hT (z₁ - z₂) t‖ ≤
      bieleckiNorm α θ T hα0 hθ.le (z₁ - z₂) * (mittagLefflerWeight α θ T / θ) :=
    (norm_rlIntegralMap_le_bieleckiNorm hα0 hα1 hθ hT (z₁ - z₂) t).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mittagLefflerWeight_mono hα0 hθ.le t.2.1 t.2.2) hθ.le)
        (bieleckiNorm_nonneg α θ T hα0 hθ.le (z₁ - z₂)))
  calc
    ‖(freeReconstruction hα0 hT z₁ - freeReconstruction hα0 hT z₂) t‖
      = ‖(z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩) +
          rlIntegralMap α T hα0 hT (z₁ - z₂) t‖ := by
        change ‖freeReconstruction hα0 hT z₁ t - freeReconstruction hα0 hT z₂ t‖ = _
        rw [hsub]
    _ ≤ ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ +
        ‖rlIntegralMap α T hα0 hT (z₁ - z₂) t‖ := norm_add_le _ _
    _ ≤ ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ +
        bieleckiNorm α θ T hα0 hθ.le (z₁ - z₂) * (mittagLefflerWeight α θ T / θ) :=
        add_le_add_right hrl _
    _ ≤ ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ +
        (M₂ / (1 - (M₂ / θ + M₃)) * ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖) *
          (mittagLefflerWeight α θ T / θ) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hzb (div_nonneg hwT.le hθ.le)) _
    _ = (1 + M₂ / (1 - (M₂ / θ + M₃)) * (mittagLefflerWeight α θ T / θ)) *
        ‖z₁ ⟨0, ⟨le_rfl, hT⟩⟩ - z₂ ⟨0, ⟨le_rfl, hT⟩⟩‖ := by
        ring

/-- For every initial value $a \in E$, the free fractional functional equation has a unique
solution $z$ satisfying $z(0) = a$. -/
theorem exists_unique_freeFixedPoint_on_fiber [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (a : E) :
    ∃! z : C(Set.Icc (0 : ℝ) T, E),
      z ∈ freeFixedPoints hα0 hT f ∧ z ⟨0, ⟨le_rfl, hT⟩⟩ = a := by
  rcases exists_theta_cond hM₂ hM₃_lt with ⟨θ, hθ, hθ_cond⟩
  have hpic := freeOperator_restrict_isPicardOperator hα0 hα1 hθ hT hf_cont hM₂ hM₃ hθ_cond
    hf_lip hf0 a
  refine ⟨hpic.fixedPoint.1.toFun, ⟨?_, hpic.fixedPoint.2⟩, ?_⟩
  · have hfix : freeOperator hα0 hθ.le hT f hf_cont hpic.fixedPoint.1 = hpic.fixedPoint.1 :=
      congrArg Subtype.val hpic.isFixedPt_fixedPoint
    have hmem : hpic.fixedPoint.1 ∈ Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont) :=
      hfix
    rw [fixedPoints_freeOperator_eq] at hmem
    exact hmem
  · rintro z ⟨hz_fix, hz0⟩
    have hmem : (⟨z⟩ : BieleckiSpace α θ T hα0 hθ.le E) ∈ fiberBielecki α θ T hα0 hθ.le hT a :=
      hz0
    have hfix_sub :
        Function.IsFixedPt
          ((freeOperator_mapsTo_fiber hα0 hθ.le hT f hf_cont hf0 a).restrict
            (freeOperator hα0 hθ.le hT f hf_cont)
            (fiberBielecki α θ T hα0 hθ.le hT a) (fiberBielecki α θ T hα0 hθ.le hT a))
          ⟨⟨z⟩, hmem⟩ := by
      apply Subtype.ext
      have hz_fp : (⟨z⟩ : BieleckiSpace α θ T hα0 hθ.le E) ∈
          Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont) := by
        rw [fixedPoints_freeOperator_eq]
        exact hz_fix
      exact hz_fp
    have heq := hpic.eq_fixedPoint_of_isFixedPt hfix_sub
    exact congrArg (fun u ↦ u.1.toFun) heq

/-- Explicit bijection between the ambient Banach space $E$ and `freeSolutionSet`, pairing each
initial value $a \in E$ with the unique solution $x_a$ satisfying $x_a(0) = a$. -/
noncomputable def freeSolutionEquiv [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) :
    E ≃ freeSolutionSet hα0 hT f where
  toFun a :=
    let hex := exists_unique_freeFixedPoint_on_fiber hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0 a
    ⟨freeReconstruction hα0 hT hex.choose, ⟨hex.choose, hex.choose_spec.1.1, rfl⟩⟩
  invFun x := x.1 ⟨0, ⟨le_rfl, hT⟩⟩
  left_inv a := by
    dsimp only
    rw [freeReconstruction_zero]
    exact (exists_unique_freeFixedPoint_on_fiber hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0
      a).choose_spec.1.2
  right_inv x := by
    dsimp only
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨z, hz, rfl⟩
    apply Subtype.ext
    dsimp only
    have hz0 : z ⟨0, ⟨le_rfl, hT⟩⟩ = freeReconstruction hα0 hT z ⟨0, ⟨le_rfl, hT⟩⟩ :=
      (freeReconstruction_zero hα0 hT z).symm
    have heq :=
      (exists_unique_freeFixedPoint_on_fiber hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0
        (freeReconstruction hα0 hT z ⟨0, ⟨le_rfl, hT⟩⟩)).choose_spec.2 z ⟨hz, hz0⟩
    exact congrArg (freeReconstruction hα0 hT) heq.symm

/-- The inverse of `freeSolutionEquiv` evaluates a solution at $t = 0$. -/
@[simp]
theorem freeSolutionEquiv_symm_apply [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (x : freeSolutionSet hα0 hT f) :
    (freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0).symm x =
      x.1 ⟨0, ⟨le_rfl, hT⟩⟩ := by
  rfl

/-- Evaluating `freeSolutionEquiv` at $t = 0$ returns the prescribed initial value. -/
theorem freeSolutionEquiv_apply_zero [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (a : E) :
    (freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0 a).1 ⟨0, ⟨le_rfl, hT⟩⟩ = a := by
  exact (freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0).left_inv a

/-- Existence of solutions to the free initial-value integral equation. -/
theorem freeSolutionSet_nonempty [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) :
    (freeSolutionSet hα0 hT f).Nonempty :=
  let e := freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0
  ⟨(e 0).1, (e 0).2⟩

/-- The cardinality of the free solution set equals the cardinality of the ambient Banach space
$E$. -/
theorem theorem_4_1_card_eq_space [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) :
    Cardinal.mk (freeSolutionSet hα0 hT f) = Cardinal.mk E :=
  (Cardinal.mk_congr (freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0)).symm

/-- Bijection between closed balls of positive radii around the origin in a real normed space via
radial rescaling. -/
private noncomputable def closedBallScaleEquiv {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Metric.closedBall (0 : E) R ≃ Metric.closedBall (0 : E) r where
  toFun a :=
    ⟨(r / R) • a.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hR)]
      have ha : ‖a.1‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using a.2
      calc
        r / R * ‖a.1‖ ≤ r / R * R := mul_le_mul_of_nonneg_left ha (div_pos hr hR).le
        _ = r := div_mul_cancel₀ r hR.ne'⟩
  invFun b :=
    ⟨(R / r) • b.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hR hr)]
      have hb : ‖b.1‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using b.2
      calc
        R / r * ‖b.1‖ ≤ R / r * r := mul_le_mul_of_nonneg_left hb (div_pos hR hr).le
        _ = R := div_mul_cancel₀ R hr.ne'⟩
  left_inv a := by
    apply Subtype.ext
    dsimp only
    rw [smul_smul]
    have h1 : R / r * (r / R) = 1 := by field_simp [hr.ne', hR.ne']
    rw [h1, one_smul]
  right_inv b := by
    apply Subtype.ext
    dsimp only
    rw [smul_smul]
    have h1 : r / R * (R / r) = 1 := by field_simp [hr.ne', hR.ne']
    rw [h1, one_smul]

/-- For every sufficiently large radius $R$, the intersection of the free solution set with the
closed ball function space $C([0, T], B_R)$ is nonempty and has the same cardinality as the closed
ball $B_R \subset E$. -/
theorem theorem_4_1_card_inter_closedBallSet [CompleteSpace E] {α T M₂ M₃ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₃_lt : M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (freeSolutionSet hα0 hT f ∩ closedBallSet T R E).Nonempty ∧
      Cardinal.mk ↑(freeSolutionSet hα0 hT f ∩ closedBallSet T R E) =
        Cardinal.mk (Metric.closedBall (0 : E) R) := by
  rcases exists_theta_cond hM₂ hM₃_lt with ⟨θ, hθ, hθ_cond⟩
  let e := freeSolutionEquiv hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0
  let x₀ : C(Set.Icc (0 : ℝ) T, E) := (e 0).1
  let C : ℝ := 1 + M₂ / (1 - (M₂ / θ + M₃)) * (mittagLefflerWeight α θ T / θ)
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hwT : 0 < mittagLefflerWeight α θ T := mittagLefflerWeight_pos hα0 hθ.le hT
  have hC_pos : 0 < C := by positivity
  refine ⟨‖x₀‖ + 1, by linarith [norm_nonneg x₀], fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [norm_nonneg x₀]
  have hR_sub_pos : 0 < R - ‖x₀‖ := by linarith
  let r : ℝ := (R - ‖x₀‖) / C
  have hr_pos : 0 < r := div_pos hR_sub_pos hC_pos
  have hmem_ball : ∀ a ∈ Metric.closedBall (0 : E) r,
      (e a).1 ∈ freeSolutionSet hα0 hT f ∩ closedBallSet T R E := by
    intro a ha
    refine ⟨(e a).2, mem_closedBallSet_iff.mpr fun t ↦ ?_⟩
    have ha_le : ‖a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    have hdiff := norm_sub_le_of_mem_freeSolutionSet hα0 hα1 hθ hT hf_cont hM₂ hM₃ hθ_cond
      hf_lip (e a).2 (e 0).2
    have ha0 : (e a).1 ⟨0, ⟨le_rfl, hT⟩⟩ = a :=
      freeSolutionEquiv_apply_zero hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0 a
    have h00 : (e 0).1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0 :=
      freeSolutionEquiv_apply_zero hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0 0
    rw [ha0, h00, sub_zero] at hdiff
    calc
      ‖(e a).1 t‖ = ‖((e a).1 t - x₀ t) + x₀ t‖ := by rw [sub_add_cancel]
      _ ≤ ‖(e a).1 t - x₀ t‖ + ‖x₀ t‖ := norm_add_le _ _
      _ ≤ ‖(e a).1 - x₀‖ + ‖x₀‖ :=
          add_le_add (((e a).1 - x₀).norm_coe_le_norm t) (x₀.norm_coe_le_norm t)
      _ ≤ C * ‖a‖ + ‖x₀‖ := add_le_add_left hdiff _
      _ ≤ C * r + ‖x₀‖ := add_le_add_left (mul_le_mul_of_nonneg_left ha_le hC_pos.le) _
      _ = R := by
          dsimp only [r]
          rw [mul_div_cancel₀ _ hC_pos.ne']
          ring
  refine ⟨⟨(e 0).1, hmem_ball 0 (Metric.mem_closedBall_self hr_pos.le)⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · let g : ↑(freeSolutionSet hα0 hT f ∩ closedBallSet T R E) → Metric.closedBall (0 : E) R :=
      fun x ↦
        ⟨x.1 ⟨0, ⟨le_rfl, hT⟩⟩, by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact mem_closedBallSet_iff.mp x.2.2 ⟨0, ⟨le_rfl, hT⟩⟩⟩
    refine Cardinal.mk_le_of_injective (f := g) fun x₁ x₂ hx ↦ ?_
    have hval : x₁.1 ⟨0, ⟨le_rfl, hT⟩⟩ = x₂.1 ⟨0, ⟨le_rfl, hT⟩⟩ := congrArg Subtype.val hx
    have hsymm : e.symm ⟨x₁.1, x₁.2.1⟩ = e.symm ⟨x₂.1, x₂.2.1⟩ := hval
    have heq := e.symm.injective hsymm
    exact Subtype.ext (congrArg (fun u : freeSolutionSet hα0 hT f ↦ u.1) heq)
  · rw [Cardinal.mk_congr (closedBallScaleEquiv hr_pos hR_pos)]
    let ι : Metric.closedBall (0 : E) r → ↑(freeSolutionSet hα0 hT f ∩ closedBallSet T R E) :=
      fun a ↦ ⟨(e a.1).1, hmem_ball a.1 a.2⟩
    refine Cardinal.mk_le_of_injective (f := ι) fun a₁ a₂ ha ↦ ?_
    have hval : (e a₁.1).1 = (e a₂.1).1 :=
      congrArg (fun u : ↑(freeSolutionSet hα0 hT f ∩ closedBallSet T R E) ↦ u.1) ha
    have heq : e a₁.1 = e a₂.1 := Subtype.ext hval
    exact Subtype.ext (e.injective heq)

end WeaklyPicardAndCardinality

section PompeiuHausdorffDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The free operator is globally Lipschitz continuous on `BieleckiSpace`, hence continuous. -/
theorem freeOperator_continuous {α θ T M₂ M₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖) :
    Continuous (freeOperator hα0 hθ.le hT f hf_cont) := by
  have hlip : LipschitzWith ⟨M₂ + (M₂ / θ + M₃), by positivity⟩
      (freeOperator hα0 hθ.le hT f hf_cont) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have h0 : ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ ≤ dist z₁ z₂ := by
      have h := norm_apply_le_bieleckiNorm_mul hα0 hθ.le (z₁.toFun - z₂.toFun) ⟨0, ⟨le_rfl, hT⟩⟩
      simpa only [BieleckiSpace.dist_eq_bieleckiNorm, ContinuousMap.sub_apply,
        mittagLefflerWeight_zero hα0 θ, mul_one] using h
    calc
      dist (freeOperator hα0 hθ.le hT f hf_cont z₁) (freeOperator hα0 hθ.le hT f hf_cont z₂)
        ≤ M₂ * ‖z₁.toFun ⟨0, ⟨le_rfl, hT⟩⟩ - z₂.toFun ⟨0, ⟨le_rfl, hT⟩⟩‖ +
            (M₂ / θ + M₃) * dist z₁ z₂ :=
          dist_freeOperator_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip z₁ z₂
      _ ≤ M₂ * dist z₁ z₂ + (M₂ / θ + M₃) * dist z₁ z₂ :=
          add_le_add_left (mul_le_mul_of_nonneg_left h0 hM₂) _
      _ = (M₂ + (M₂ / θ + M₃)) * dist z₁ z₂ := by ring
  exact hlip.continuous

/-- Graphic contraction inequality for the free operator on `BieleckiSpace`. -/
theorem freeOperator_dist_iterate_two_le {α θ T M₂ M₃ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (z : BieleckiSpace α θ T hα0 hθ.le E) :
    dist (freeOperator hα0 hθ.le hT f hf_cont (freeOperator hα0 hθ.le hT f hf_cont z))
        (freeOperator hα0 hθ.le hT f hf_cont z) ≤
      (M₂ / θ + M₃) * dist (freeOperator hα0 hθ.le hT f hf_cont z) z := by
  have hle := dist_freeOperator_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip
    (freeOperator hα0 hθ.le hT f hf_cont z) z
  rw [freeOperator_eval_zero hα0 hθ.le hT f hf_cont hf0 z, sub_self, norm_zero, mul_zero,
    zero_add] at hle
  exact hle

/-- Uniform Bielecki-distance perturbation bound between two free operators. -/
theorem freeOperator_dist_le {α θ T K : ℝ} (hα0 : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ))
    (z : BieleckiSpace α θ T hα0 hθ E) :
    dist (freeOperator hα0 hθ hT f hf_cont z) (freeOperator hα0 hθ hT g hg_cont z) ≤ K := by
  rw [BieleckiSpace.dist_eq_bieleckiNorm, bieleckiNorm_le_iff hα0 hθ hK]
  intro t
  rw [div_le_iff₀ (mittagLefflerWeight_pos hα0 hθ t.2.1)]
  exact hfg t (z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ + rlIntegralMap α T hα0 hT z.toFun t) (z.toFun t)

/-- Pompeiu–Hausdorff extended distance bound between the fixed-point sets of two perturbed free
operators in `BieleckiSpace`. -/
theorem hausdorffEDist_freeFixedPoints_le [CompleteSpace E] {α θ T M₂ M₃ K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hg_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hg0 : ∀ x : E, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ)) :
    Metric.hausdorffEDist
        (Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont))
        (Function.fixedPoints (freeOperator hα0 hθ.le hT g hg_cont)) ≤
      ENNReal.ofReal (K / (1 - (M₂ / θ + M₃))) :=
  Metric.hausdorffEDist_fixedPoints_le_of_dist_iterate_two_le
    (Metric.IsOrbitallyContinuous.of_continuous
      (freeOperator_continuous hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip))
    (Metric.IsOrbitallyContinuous.of_continuous
      (freeOperator_continuous hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip))
    (by positivity) hθ_cond
    (freeOperator_dist_iterate_two_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip hf0)
    (freeOperator_dist_iterate_two_le hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip hg0)
    hK (freeOperator_dist_le hα0 hθ.le hT hf_cont hg_cont hK hfg)

/-- Pompeiu–Hausdorff real distance bound between the fixed-point sets of two perturbed free
operators in `BieleckiSpace`. -/
theorem hausdorffDist_freeFixedPoints_le [CompleteSpace E] {α θ T M₂ M₃ K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hg_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hg0 : ∀ x : E, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ)) :
    Metric.hausdorffDist
        (Function.fixedPoints (freeOperator hα0 hθ.le hT f hf_cont))
        (Function.fixedPoints (freeOperator hα0 hθ.le hT g hg_cont)) ≤
      K / (1 - (M₂ / θ + M₃)) :=
  Metric.hausdorffDist_fixedPoints_le_of_dist_iterate_two_le
    (Metric.IsOrbitallyContinuous.of_continuous
      (freeOperator_continuous hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip))
    (Metric.IsOrbitallyContinuous.of_continuous
      (freeOperator_continuous hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip))
    (by positivity) hθ_cond
    (freeOperator_dist_iterate_two_le hα0 hα1 hθ hT hf_cont hM₂ hM₃ hf_lip hf0)
    (freeOperator_dist_iterate_two_le hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip hg0)
    hK (freeOperator_dist_le hα0 hθ.le hT hf_cont hg_cont hK hfg)

/-- Iterates of the free operator preserve evaluation at $t = 0$. -/
private lemma freeOperator_iterate_eval_zero {α θ T : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    {f : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) (z : BieleckiSpace α θ T hα hθ E) (n : ℕ) :
    ((freeOperator hα hθ hT f hf_cont)^[n] z).toFun ⟨0, ⟨le_rfl, hT⟩⟩ =
      z.toFun ⟨0, ⟨le_rfl, hT⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', freeOperator_eval_zero hα hθ hT f hf_cont hf0, ih]

/-- One-sided approximation step for the Pompeiu–Hausdorff bound between free solution sets:
every solution for `f` lies within the quantitative Bielecki bound of the reconstructed weakly
Picard limit for `g` sharing the same initial value. -/
private lemma exists_mem_freeSolutionSetBielecki_edist_le [CompleteSpace E] {α θ T M₂ M₃ K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hg_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hg0 : ∀ x : E, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ))
    {x : BieleckiSpace α θ T hα0 hθ.le E}
    (hx : x ∈ freeSolutionSetBielecki hα0 hθ.le hT f) :
    ∃ y ∈ freeSolutionSetBielecki hα0 hθ.le hT g,
      edist x y ≤
        ENNReal.ofReal (K * T ^ α / (Real.Gamma (α + 1) * (1 - (M₂ / θ + M₃)))) := by
  rcases hx with ⟨z, hz, hzx⟩
  let T_op := freeOperator hα0 hθ.le hT f hf_cont
  let S_op := freeOperator hα0 hθ.le hT g hg_cont
  let zB : BieleckiSpace α θ T hα0 hθ.le E := ⟨z⟩
  have hS_oc : Metric.IsOrbitallyContinuous S_op :=
    Metric.IsOrbitallyContinuous.of_continuous
      (freeOperator_continuous hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip)
  have hS_gc : ∀ u, dist (S_op (S_op u)) (S_op u) ≤ (M₂ / θ + M₃) * dist (S_op u) u :=
    freeOperator_dist_iterate_two_le hα0 hα1 hθ hT hg_cont hM₂ hM₃ hg_lip hg0
  have hS_wp : Metric.IsWeaklyPicardOperator S_op :=
    Metric.isWeaklyPicardOperator_of_dist_iterate_two_le hS_oc (by positivity) hθ_cond hS_gc
  let w : BieleckiSpace α θ T hα0 hθ.le E := Metric.weaklyPicardLimit S_op zB
  have hw_fix : w.toFun ∈ freeFixedPoints hα0 hT g := by
    have hmem : w ∈ Function.fixedPoints S_op := hS_wp.isFixedPt_weaklyPicardLimit zB
    rw [fixedPoints_freeOperator_eq] at hmem
    exact hmem
  have hw0 : w.toFun ⟨0, ⟨le_rfl, hT⟩⟩ = z ⟨0, ⟨le_rfl, hT⟩⟩ := by
    have htend : Filter.Tendsto (fun n ↦ (S_op^[n] zB).toFun ⟨0, ⟨le_rfl, hT⟩⟩)
        Filter.atTop (𝓝 (w.toFun ⟨0, ⟨le_rfl, hT⟩⟩)) :=
      ((BieleckiSpace.continuous_eval ⟨0, ⟨le_rfl, hT⟩⟩).tendsto w).comp
        (hS_wp.tendsto_iterate_weaklyPicardLimit zB)
    have hconst : (fun n ↦ (S_op^[n] zB).toFun ⟨0, ⟨le_rfl, hT⟩⟩) =
        fun _ ↦ z ⟨0, ⟨le_rfl, hT⟩⟩ :=
      funext fun n ↦ freeOperator_iterate_eval_zero hα0 hθ.le hT hg_cont hg0 zB n
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hTzB : T_op zB = zB := by
    have hmem : zB ∈ Function.fixedPoints T_op := by
      rw [fixedPoints_freeOperator_eq]
      exact hz
    exact hmem
  have hdist_zw : dist zB w ≤ K / (1 - (M₂ / θ + M₃)) := by
    calc
      dist zB w ≤ dist (S_op zB) zB / (1 - (M₂ / θ + M₃)) :=
        Metric.dist_weaklyPicardLimit_le_of_dist_iterate_two_le hS_oc (by positivity) hθ_cond
          hS_gc zB
      _ = dist (T_op zB) (S_op zB) / (1 - (M₂ / θ + M₃)) := by rw [hTzB, dist_comm]
      _ ≤ K / (1 - (M₂ / θ + M₃)) :=
        div_le_div_of_nonneg_right (freeOperator_dist_le hα0 hθ.le hT hf_cont hg_cont hK hfg zB)
          hden.le
  let y : BieleckiSpace α θ T hα0 hθ.le E := ⟨freeReconstruction hα0 hT w.toFun⟩
  refine ⟨y, ⟨w.toFun, hw_fix, rfl⟩, ?_⟩
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hB : 0 ≤ K * T ^ α / (Real.Gamma (α + 1) * (1 - (M₂ / θ + M₃))) := by
    have hTpow : 0 ≤ T ^ α := Real.rpow_nonneg hT α
    positivity
  rw [BieleckiSpace.dist_eq_bieleckiNorm, bieleckiNorm_le_iff hα0 hθ.le hB]
  intro t
  have hw_pos : 0 < mittagLefflerWeight α θ (t : ℝ) := mittagLefflerWeight_pos hα0 hθ.le t.2.1
  rw [div_le_iff₀ hw_pos]
  have hdiff : (x.toFun - y.toFun) t = rlIntegralMap α T hα0 hT (z - w.toFun) t := by
    change x.toFun t - y.toFun t = _
    rw [← hzx, freeReconstruction_apply, freeReconstruction_apply, hw0, rlIntegralMap_sub]
    abel
  have hpow : (t : ℝ) ^ α ≤ T ^ α := Real.rpow_le_rpow t.2.1 t.2.2 hα0.le
  have hnorm_zw : bieleckiNorm α θ T hα0 hθ.le (z - w.toFun) ≤ K / (1 - (M₂ / θ + M₃)) := by
    simpa only [BieleckiSpace.dist_eq_bieleckiNorm] using hdist_zw
  calc
    ‖(x.toFun - y.toFun) t‖
      = ‖rlIntegralMap α T hα0 hT (z - w.toFun) t‖ := by rw [hdiff]
    _ ≤ bieleckiNorm α θ T hα0 hθ.le (z - w.toFun) * mittagLefflerWeight α θ (t : ℝ) *
          ((t : ℝ) ^ α / Real.Gamma (α + 1)) :=
        norm_rlIntegralMap_le_bieleckiNorm_mul_rpow hα0 hθ.le hT (z - w.toFun) t
    _ ≤ (K / (1 - (M₂ / θ + M₃))) * mittagLefflerWeight α θ (t : ℝ) *
          (T ^ α / Real.Gamma (α + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hnorm_zw hw_pos.le)
          (div_le_div_of_nonneg_right hpow hG1.le)
          (div_nonneg (Real.rpow_nonneg t.2.1 α) hG1.le) ?_
        positivity
    _ = K * T ^ α / (Real.Gamma (α + 1) * (1 - (M₂ / θ + M₃))) *
          mittagLefflerWeight α θ (t : ℝ) := by
        field_simp [hG1.ne', hden.ne']

/-- Pompeiu–Hausdorff extended distance data dependence for the solution sets of two perturbed
implicit fractional integral equations in `BieleckiSpace`. -/
theorem theorem_4_2_hausdorffEDist_le [CompleteSpace E] {α θ T M₂ M₃ K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hg_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hg0 : ∀ x : E, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ)) :
    Metric.hausdorffEDist
        (freeSolutionSetBielecki hα0 hθ.le hT f)
        (freeSolutionSetBielecki hα0 hθ.le hT g) ≤
      ENNReal.ofReal (K * T ^ α / (Real.Gamma (α + 1) * (1 - (M₂ / θ + M₃)))) := by
  have hgf : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖g t x y - f t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ) := fun t x y ↦ by
    rw [norm_sub_rev]
    exact hfg t x y
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro x hx
    exact exists_mem_freeSolutionSetBielecki_edist_le hα0 hα1 hθ hT hf_cont hg_cont hM₂ hM₃
      hθ_cond hg_lip hg0 hK hfg hx
  · intro y hy
    exact exists_mem_freeSolutionSetBielecki_edist_le hα0 hα1 hθ hT hg_cont hf_cont hM₂ hM₃
      hθ_cond hf_lip hf0 hK hgf hy

/-- Pompeiu–Hausdorff real distance data dependence for the solution sets of two perturbed
implicit fractional integral equations in `BieleckiSpace`. -/
theorem theorem_4_2_hausdorffDist_le [CompleteSpace E] {α θ T M₂ M₃ K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E}
    (hf_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ f p.1 p.2.1 p.2.2))
    (hg_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × E × E ↦ g p.1 p.2.1 p.2.2))
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hθ_cond : M₂ / θ + M₃ < 1)
    (hf_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hg_lip : ∀ (t : Set.Icc (0 : ℝ) T) (x₁ x₂ y₁ y₂ : E),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ M₂ * ‖x₁ - x₂‖ + M₃ * ‖y₁ - y₂‖)
    (hf0 : ∀ x : E, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hg0 : ∀ x : E, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x)
    (hK : 0 ≤ K)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ)) :
    Metric.hausdorffDist
        (freeSolutionSetBielecki hα0 hθ.le hT f)
        (freeSolutionSetBielecki hα0 hθ.le hT g) ≤
      K * T ^ α / (Real.Gamma (α + 1) * (1 - (M₂ / θ + M₃))) := by
  have hden : 0 < 1 - (M₂ / θ + M₃) := sub_pos.mpr hθ_cond
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hTpow : 0 ≤ T ^ α := Real.rpow_nonneg hT α
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (theorem_4_2_hausdorffEDist_le hα0 hα1 hθ hT hf_cont hg_cont hM₂ hM₃ hθ_cond hf_lip hg_lip
      hf0 hg0 hK hfg)

/-- Zero-perturbation specialization: when the perturbation bound constant vanishes, the right-hand
sides coincide, the free solution sets coincide, and their Pompeiu–Hausdorff extended distance is
zero. -/
theorem theorem_4_2_remark_zero {α θ T K : ℝ} (hα0 : 0 < α) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    {f g : Set.Icc (0 : ℝ) T → E → E → E} (hK0 : K = 0)
    (hfg : ∀ (t : Set.Icc (0 : ℝ) T) (x y : E),
      ‖f t x y - g t x y‖ ≤ K * mittagLefflerWeight α θ (t : ℝ)) :
    f = g ∧
      freeSolutionSet hα0 hT f = freeSolutionSet hα0 hT g ∧
      Metric.hausdorffEDist
        (freeSolutionSetBielecki hα0 hθ hT f)
        (freeSolutionSetBielecki hα0 hθ hT g) = 0 := by
  have heq : f = g := by
    funext t x y
    have hle := hfg t x y
    rw [hK0, zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  subst heq
  exact ⟨rfl, rfl, Metric.hausdorffEDist_self⟩

end PompeiuHausdorffDependence

section NonvacuityWitness

/-- Joint intended-domain non-vacuity witness on $E = \mathbb{R}$ with $\alpha = 1/2$, $T = 1/4$,
$M_1 = M_2 = M_3 = 1/2$, $\theta = 2$, and $K = 1/16$, verifying every hypothesis of the weakly
Picard cardinality and Pompeiu–Hausdorff data-dependence theorems simultaneously for two distinct
nonlinearities. -/
theorem theorem_4_1_and_4_2_nonvacuity_witness :
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hT : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hθ : (0 : ℝ) < 2 := by norm_num
    let f : Set.Icc (0 : ℝ) (1 / 4 : ℝ) → ℝ → ℝ → ℝ :=
      fun t x y ↦ x / 2 + y / 2 + (t : ℝ) / 4
    let g : Set.Icc (0 : ℝ) (1 / 4 : ℝ) → ℝ → ℝ → ℝ :=
      fun t x y ↦ x / 2 + y / 2 + (t : ℝ) / 2
    f ≠ g ∧
      Continuous (fun p : Set.Icc (0 : ℝ) (1 / 4 : ℝ) × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : Set.Icc (0 : ℝ) (1 / 4 : ℝ) × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) ∧
      (∀ (t₁ t₂ : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
        ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
          (1 / 2 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖) ∧
      (∀ (t₁ t₂ : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
        ‖g t₁ x₁ y₁ - g t₂ x₂ y₂‖ ≤
          (1 / 2 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖) ∧
      (∀ x : ℝ, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) ∧
      (∀ x : ℝ, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x) ∧
      (1 / 2 : ℝ) / 2 + 1 / 2 < 1 ∧
      (∀ (t : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x y : ℝ),
        ‖f t x y - g t x y‖ ≤ (1 / 16 : ℝ) * mittagLefflerWeight (1 / 2) 2 (t : ℝ)) ∧
      Cardinal.mk (freeSolutionSet hα0 hT f) = Cardinal.mk ℝ ∧
      Metric.hausdorffDist
          (freeSolutionSetBielecki hα0 hθ.le hT f)
          (freeSolutionSetBielecki hα0 hθ.le hT g) ≤
        (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ) /
          (Real.Gamma (1 / 2 + 1) * (1 - ((1 / 2 : ℝ) / 2 + 1 / 2))) := by
  intro hα0 hT hθ f g
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hM₂ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hM₃ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hM₃_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hθ_cond : (1 / 2 : ℝ) / 2 + 1 / 2 < 1 := by norm_num
  have hK : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hne : f ≠ g := by
    intro h
    have hval := congrArg (fun h' ↦ h' ⟨1 / 4, by norm_num⟩ 0 0) h
    norm_num [f, g] at hval
  have hf_cont :
      Continuous (fun p : Set.Icc (0 : ℝ) (1 / 4 : ℝ) × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := by
    dsimp only [f]
    fun_prop
  have hg_cont :
      Continuous (fun p : Set.Icc (0 : ℝ) (1 / 4 : ℝ) × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) := by
    dsimp only [g]
    fun_prop
  have hf_A1 : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t₁ x₁ y₁ - f t₂ x₂ y₂‖ ≤
        (1 / 2 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t₁ t₂ x₁ x₂ y₁ y₂
    simp only [f, Real.norm_eq_abs]
    have hrew : x₁ / 2 + y₁ / 2 + (t₁ : ℝ) / 4 - (x₂ / 2 + y₂ / 2 + (t₂ : ℝ) / 4) =
        ((t₁ : ℝ) - t₂) / 4 + ((x₁ - x₂) / 2 + (y₁ - y₂) / 2) := by ring
    rw [hrew]
    have h1 := abs_add_le (((t₁ : ℝ) - t₂) / 4) ((x₁ - x₂) / 2 + (y₁ - y₂) / 2)
    have h2 := abs_add_le ((x₁ - x₂) / 2) ((y₁ - y₂) / 2)
    rw [abs_div] at h1
    rw [abs_div, abs_div] at h2
    norm_num at h1 h2
    linarith [abs_nonneg ((t₁ : ℝ) - t₂)]
  have hg_A1 : ∀ (t₁ t₂ : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
      ‖g t₁ x₁ y₁ - g t₂ x₂ y₂‖ ≤
        (1 / 2 : ℝ) * |(t₁ : ℝ) - t₂| + (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t₁ t₂ x₁ x₂ y₁ y₂
    simp only [g, Real.norm_eq_abs]
    have hrew : x₁ / 2 + y₁ / 2 + (t₁ : ℝ) / 2 - (x₂ / 2 + y₂ / 2 + (t₂ : ℝ) / 2) =
        ((t₁ : ℝ) - t₂) / 2 + ((x₁ - x₂) / 2 + (y₁ - y₂) / 2) := by ring
    rw [hrew]
    have h1 := abs_add_le (((t₁ : ℝ) - t₂) / 2) ((x₁ - x₂) / 2 + (y₁ - y₂) / 2)
    have h2 := abs_add_le ((x₁ - x₂) / 2) ((y₁ - y₂) / 2)
    rw [abs_div] at h1
    rw [abs_div, abs_div] at h2
    norm_num at h1 h2
    linarith
  have hf_lip : ∀ (t : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hf_A1 t t x₁ x₂ y₁ y₂
  have hg_lip : ∀ (t : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x₁ x₂ y₁ y₂ : ℝ),
      ‖g t x₁ y₁ - g t x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro t x₁ x₂ y₁ y₂
    simpa only [sub_self, abs_zero, mul_zero, zero_add] using hg_A1 t t x₁ x₂ y₁ y₂
  have hf0 : ∀ x : ℝ, f ⟨0, ⟨le_rfl, hT⟩⟩ x x = x := fun x ↦ by
    dsimp only [f]
    ring
  have hg0 : ∀ x : ℝ, g ⟨0, ⟨le_rfl, hT⟩⟩ x x = x := fun x ↦ by
    dsimp only [g]
    ring
  have hfg : ∀ (t : Set.Icc (0 : ℝ) (1 / 4 : ℝ)) (x y : ℝ),
      ‖f t x y - g t x y‖ ≤ (1 / 16 : ℝ) * mittagLefflerWeight (1 / 2) 2 (t : ℝ) := by
    intro t x y
    simp only [f, g, Real.norm_eq_abs]
    have hsub : x / 2 + y / 2 + (t : ℝ) / 4 - (x / 2 + y / 2 + (t : ℝ) / 2) = -(t : ℝ) / 4 := by
      ring
    rw [hsub, abs_div, abs_neg, abs_of_nonneg t.2.1]
    norm_num
    have hw : 1 ≤ mittagLefflerWeight (1 / 2) 2 (t : ℝ) :=
      one_le_mittagLefflerWeight hα0 hθ.le t.2.1
    linarith [t.2.2]
  exact ⟨hne, hf_cont, hg_cont, hf_A1, hg_A1, hf0, hg0, hθ_cond, hfg,
    theorem_4_1_card_eq_space hα0 hα1 hT hf_cont hM₂ hM₃ hM₃_lt hf_lip hf0,
    theorem_4_2_hausdorffDist_le hα0 hα1 hθ hT hf_cont hg_cont hM₂ hM₃ hθ_cond hf_lip hg_lip
      hf0 hg0 hK hfg⟩

end NonvacuityWitness

end Papers.arxiv_2007_09139
