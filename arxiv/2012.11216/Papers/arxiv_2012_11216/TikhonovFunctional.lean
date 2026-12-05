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

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2012_11216.HilbertScale

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonlinear Tikhonov Functional, Oversmoothing Penalty, and Two-Sided Nonlinearity

This module formalizes nonlinear Tikhonov regularization in Hilbert scales with smoothness-promoting
and oversmoothing penalties, Tonelli existence of regularized minimizers under weak sequential
continuity of the forward operator, and the two-sided Hilbert-scale nonlinearity condition from
Sections 1.2–1.3 of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.IsWeakSeqContinuousOn`: weak sequential continuity of
  $F \colon X \to Y$ on $\mathcal{D}(F) \subseteq X$.
* `Papers.arxiv_2012_11216.tikhonovValue`, `Papers.arxiv_2012_11216.tikhonovEReal`, and
  `Papers.arxiv_2012_11216.tikhonovEReal_eq_top_of_not_mem_domain`: the Tikhonov functional
  $T_\alpha^\delta(x) = \|F(x) - y^\delta\|_Y^2 + \alpha \|B(x - \bar{x})\|_X^2$ and its infinite
  value $T_\alpha^\delta(x^\dagger) = \top$ in the oversmoothing case
  $x^\dagger \notin \mathcal{D}(B)$.
* `Papers.arxiv_2012_11216.IsTikhonovMinimizer`,
  `Papers.arxiv_2012_11216.exists_isTikhonovMinimizer`, and
  `Papers.arxiv_2012_11216.exists_mem_domain_and_isTikhonovMinimizer`: Tikhonov minimizers on
  $\mathcal{D} = \mathcal{D}(F) \cap \mathcal{D}(B)$ and their existence for all $\alpha > 0$.
* `Papers.arxiv_2012_11216.ObeysTwoSidedCondition`: the two-sided nonlinearity condition
  $c_a \|x - x^\dagger\|_{-a} \le \|F(x) - F(x^\dagger)\|_Y \le C_a \|x - x^\dagger\|_{-a}$ on
  $\mathcal{D}(F) \cap \mathcal{D}(B)$.

## Source correspondence

* `hhmp.tex`, Section 1.2 (,
  , lines 239–266): `IsWeakSeqContinuousOn`, `tikhonovValue`, `tikhonovEReal`,
  `tikhonovEReal_eq_top_of_not_mem_domain`, `IsTikhonovMinimizer`, `exists_isTikhonovMinimizer`,
  `exists_mem_domain_and_isTikhonovMinimizer`.
* `hhmp.tex`, Section 1.3 (,
  , lines 281–289): `ObeysTwoSidedCondition`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2012_11216

/-! ### Tikhonov functional, oversmoothing, existence of minimizers, and nonlinearity -/

section WeakSeqCont

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A mapping `F : X → Y` is *weakly sequentially continuous* on `DF ⊆ X` if `u_n ⇀ x` in `X` with
`u_n ∈ DF` and `x ∈ DF` implies `F(u_n) ⇀ F(x)` in `Y`. -/
def IsWeakSeqContinuousOn (F : X → Y) (DF : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ n, u n ∈ DF) → x ∈ DF →
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
    Tendsto (fun n ↦ toWeakSpace ℝ Y (F (u n))) atTop (𝓝 (toWeakSpace ℝ Y (F x)))

theorem isWeakSeqContinuousOn_def (F : X → Y) (DF : Set X) :
    IsWeakSeqContinuousOn F DF ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ n, u n ∈ DF) → x ∈ DF →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (F (u n))) atTop (𝓝 (toWeakSpace ℝ Y (F x))) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakSeqContinuousOn_iff {F : X → Y} {DF : Set X} :
    IsWeakSeqContinuousOn F DF ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ n, u n ∈ DF) → x ∈ DF →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (F (u n))) atTop (𝓝 (toWeakSpace ℝ Y (F x))) :=
  Iff.rfl

end WeakSeqCont

section TikhonovDefs

variable {X Y : Type*} [SeminormedAddCommGroup X] [Module ℝ X] [SeminormedAddCommGroup Y]

/-- Real value of the Tikhonov functional `T_α^δ(x) = ‖F(x) - y^δ‖_Y² + α * ‖B(x - x̄)‖_X²` at a
point `x` with `x - x̄ ∈ B.domain`. -/
def tikhonovValue (B : X →ₗ.[ℝ] X) (F : X → Y) (xbar : X) (yd : Y) (α : ℝ) (x : X)
    (hx : x - xbar ∈ B.domain) : ℝ :=
  ‖F x - yd‖ ^ 2 + α * ‖B ⟨x - xbar, hx⟩‖ ^ 2

theorem tikhonovValue_def (B : X →ₗ.[ℝ] X) (F : X → Y) (xbar : X) (yd : Y) (α : ℝ) (x : X)
    (hx : x - xbar ∈ B.domain) :
    tikhonovValue B F xbar yd α x hx = ‖F x - yd‖ ^ 2 + α * ‖B ⟨x - xbar, hx⟩‖ ^ 2 :=
  rfl

/-- Nonnegativity of `tikhonovValue` for `α ≥ 0`. -/
theorem tikhonovValue_nonneg (B : X →ₗ.[ℝ] X) (F : X → Y) (xbar : X) (yd : Y) {α : ℝ}
    (hα : 0 ≤ α) (x : X) (hx : x - xbar ∈ B.domain) :
    0 ≤ tikhonovValue B F xbar yd α x hx := by
  rw [tikhonovValue_def]; positivity

/-- Extended-real Tikhonov functional on `X`, equal to `(tikhonovValue ... : EReal)` when `x ∈ DF`
and `x - xbar ∈ B.domain`, and `⊤` (`+∞`) otherwise. -/
noncomputable def tikhonovEReal (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xbar : X) (yd : Y)
    (α : ℝ) (x : X) : EReal := by
  classical
  exact if x ∈ DF then
    if hxB : x - xbar ∈ B.domain then (tikhonovValue B F xbar yd α x hxB : EReal) else ⊤
  else ⊤

theorem tikhonovEReal_of_mem (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xbar : X) (yd : Y)
    (α : ℝ) {x : X} (hxDF : x ∈ DF) (hxB : x - xbar ∈ B.domain) :
    tikhonovEReal B DF F xbar yd α x = (tikhonovValue B F xbar yd α x hxB : EReal) := by
  classical
  simp [tikhonovEReal, hxDF, hxB]

/-- In the oversmoothing regime where `xbar ∈ B.domain` and `xdag ∉ B.domain`, the extended-real
Tikhonov functional evaluates to `⊤` (`T_α^δ(x†) = ∞`). -/
theorem tikhonovEReal_eq_top_of_not_mem_domain (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y)
    {xbar xdag : X} (hxbar : xbar ∈ B.domain) (hxdag : xdag ∉ B.domain) (yd : Y) (α : ℝ) :
    tikhonovEReal B DF F xbar yd α xdag = ⊤ := by
  classical
  have hsub : xdag - xbar ∉ B.domain := fun h ↦ by
    have hmem := B.domain.add_mem h hxbar
    rw [sub_add_cancel] at hmem
    exact hxdag hmem
  simp [tikhonovEReal, hsub]

/-- `xad` is a minimizer of the Tikhonov functional on `DF ∩ (xbar + B.domain)`. -/
def IsTikhonovMinimizer (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xbar : X) (yd : Y)
    (α : ℝ) (xad : X) : Prop :=
  xad ∈ DF ∧ ∃ hxad : xad - xbar ∈ B.domain,
    ∀ x ∈ DF, ∀ hx : x - xbar ∈ B.domain,
      tikhonovValue B F xbar yd α xad hxad ≤ tikhonovValue B F xbar yd α x hx

theorem isTikhonovMinimizer_def (B : X →ₗ.[ℝ] X) (DF : Set X) (F : X → Y) (xbar : X) (yd : Y)
    (α : ℝ) (xad : X) :
    IsTikhonovMinimizer B DF F xbar yd α xad ↔
      xad ∈ DF ∧ ∃ hxad : xad - xbar ∈ B.domain,
        ∀ x ∈ DF, ∀ hx : x - xbar ∈ B.domain,
          tikhonovValue B F xbar yd α xad hxad ≤ tikhonovValue B F xbar yd α x hx :=
  Iff.rfl

@[simp, grind =]
theorem isTikhonovMinimizer_iff {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xbar : X} {yd : Y}
    {α : ℝ} {xad : X} :
    IsTikhonovMinimizer B DF F xbar yd α xad ↔
      xad ∈ DF ∧ ∃ hxad : xad - xbar ∈ B.domain,
        ∀ x ∈ DF, ∀ hx : x - xbar ∈ B.domain,
          tikhonovValue B F xbar yd α xad hxad ≤ tikhonovValue B F xbar yd α x hx :=
  Iff.rfl

/-- Every Tikhonov minimizer belongs to `DF`. -/
theorem IsTikhonovMinimizer.mem_DF {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xbar : X} {yd : Y}
    {α : ℝ} {xad : X} (hmin : IsTikhonovMinimizer B DF F xbar yd α xad) : xad ∈ DF :=
  hmin.1

/-- Every Tikhonov minimizer `xad` satisfies `xad - xbar ∈ B.domain`. -/
theorem IsTikhonovMinimizer.sub_mem_domain {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xbar : X}
    {yd : Y} {α : ℝ} {xad : X} (hmin : IsTikhonovMinimizer B DF F xbar yd α xad) :
    xad - xbar ∈ B.domain :=
  hmin.2.choose

/-- Optimality inequality for a Tikhonov minimizer against any `x ∈ DF` with
`x - xbar ∈ B.domain`. -/
theorem IsTikhonovMinimizer.le {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xbar : X} {yd : Y}
    {α : ℝ} {xad : X} (hmin : IsTikhonovMinimizer B DF F xbar yd α xad)
    {hxad : xad - xbar ∈ B.domain} {x : X} (hxDF : x ∈ DF) (hx : x - xbar ∈ B.domain) :
    tikhonovValue B F xbar yd α xad hxad ≤ tikhonovValue B F xbar yd α x hx :=
  hmin.2.choose_spec x hxDF hx

/-- Whenever `xbar ∈ B.domain`, every Tikhonov minimizer belongs to `B.domain` (`X₁`). -/
theorem IsTikhonovMinimizer.mem_domain {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xbar : X}
    {yd : Y} {α : ℝ} {xad : X} (hmin : IsTikhonovMinimizer B DF F xbar yd α xad)
    (hxbar : xbar ∈ B.domain) : xad ∈ B.domain := by
  simpa only [sub_add_cancel] using B.domain.add_mem hmin.sub_mem_domain hxbar

end TikhonovDefs

section ScaleNormAndTwoSided

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup Y]

/-- Expressing `tikhonovValue` via the Hilbert-scale `X₁`-norm `‖x - x̄‖₁`. -/
theorem IsHilbertScaleGenerator.tikhonovValue_eq_scaleNorm {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (F : X → Y) (xbar : X) (yd : Y) (α : ℝ) (x : X)
    (hx : x - xbar ∈ B.domain) :
    tikhonovValue B F xbar yd α x hx = ‖F x - yd‖ ^ 2 + α * (hB.scaleNorm 1 (x - xbar)) ^ 2 := by
  rw [tikhonovValue_def, hB.scaleNorm_one_of_mem hx]

/-- Two-sided Hilbert-scale nonlinearity condition on `D := DF ∩ B.domain`:
`c_a * ‖x - x†‖_{-a} ≤ ‖F x - F x†‖_Y ≤ C_a * ‖x - x†‖_{-a}` for all `x ∈ DF ∩ B.domain`. -/
def ObeysTwoSidedCondition {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B) (DF : Set X)
    (F : X → Y) (xdag : X) (a c_a C_a : ℝ) : Prop :=
  ∀ x ∈ DF, x ∈ B.domain →
    c_a * hB.scaleNorm (-a) (x - xdag) ≤ ‖F x - F xdag‖ ∧
      ‖F x - F xdag‖ ≤ C_a * hB.scaleNorm (-a) (x - xdag)

theorem obeysTwoSidedCondition_def {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B) (DF : Set X)
    (F : X → Y) (xdag : X) (a c_a C_a : ℝ) :
    ObeysTwoSidedCondition hB DF F xdag a c_a C_a ↔
      ∀ x ∈ DF, x ∈ B.domain →
        c_a * hB.scaleNorm (-a) (x - xdag) ≤ ‖F x - F xdag‖ ∧
          ‖F x - F xdag‖ ≤ C_a * hB.scaleNorm (-a) (x - xdag) :=
  Iff.rfl

@[simp, grind =]
theorem obeysTwoSidedCondition_iff {B : X →ₗ.[ℝ] X} {hB : IsHilbertScaleGenerator B} {DF : Set X}
    {F : X → Y} {xdag : X} {a c_a C_a : ℝ} :
    ObeysTwoSidedCondition hB DF F xdag a c_a C_a ↔
      ∀ x ∈ DF, x ∈ B.domain →
        c_a * hB.scaleNorm (-a) (x - xdag) ≤ ‖F x - F xdag‖ ∧
          ‖F x - F xdag‖ ≤ C_a * hB.scaleNorm (-a) (x - xdag) :=
  Iff.rfl

/-- Lower inequality `c_a * ‖x - x†‖_{-a} ≤ ‖F x - F x†‖` from `ObeysTwoSidedCondition`. -/
theorem ObeysTwoSidedCondition.lower_le {B : X →ₗ.[ℝ] X} {hB : IsHilbertScaleGenerator B}
    {DF : Set X} {F : X → Y} {xdag : X} {a c_a C_a : ℝ}
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) {x : X} (hxDF : x ∈ DF)
    (hxB : x ∈ B.domain) :
    c_a * hB.scaleNorm (-a) (x - xdag) ≤ ‖F x - F xdag‖ :=
  (hF x hxDF hxB).1

/-- Upper inequality `‖F x - F x†‖ ≤ C_a * ‖x - x†‖_{-a}` from `ObeysTwoSidedCondition`. -/
theorem ObeysTwoSidedCondition.upper_le {B : X →ₗ.[ℝ] X} {hB : IsHilbertScaleGenerator B}
    {DF : Set X} {F : X → Y} {xdag : X} {a c_a C_a : ℝ}
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) {x : X} (hxDF : x ∈ DF)
    (hxB : x ∈ B.domain) :
    ‖F x - F xdag‖ ≤ C_a * hB.scaleNorm (-a) (x - xdag) :=
  (hF x hxDF hxB).2

end ScaleNormAndTwoSided

section TikhonovExistence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Existence of Tikhonov minimizers**: if `B` generates a Hilbert scale on `X`, `DF ⊆ X` is
closed and convex with `xbar ∈ DF`, `F` is weakly sequentially continuous on `DF`, and `α > 0`,
then for every datum `yd : Y` there exists a Tikhonov minimizer `xad`. -/
theorem exists_isTikhonovMinimizer {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    {DF : Set X} (hDF_closed : IsClosed DF) (hDF_conv : Convex ℝ DF)
    {xbar : X} (hxbar_DF : xbar ∈ DF) {F : X → Y} (hF_weak : IsWeakSeqContinuousOn F DF)
    (yd : Y) {α : ℝ} (hα : 0 < α) :
    ∃ xad : X, IsTikhonovMinimizer B DF F xbar yd α xad := by
  set K := hB.invCLM
  let g : X → X := fun w ↦ xbar + K w
  set CW : Set X := {w : X | g w ∈ DF}
  have h0_CW : (0 : X) ∈ CW := by
    simp only [CW, g, mem_ofPred_eq, map_zero, add_zero]
    exact hxbar_DF
  have hCW_closed : IsClosed CW := hDF_closed.preimage (continuous_const.add K.continuous)
  have hCW_conv : Convex ℝ CW := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change g (a • w₁ + b • w₂) ∈ DF
    have hcomb : g (a • w₁ + b • w₂) = a • g w₁ + b • g w₂ := by
      calc
        g (a • w₁ + b • w₂) = (1 : ℝ) • xbar + (a • K w₁ + b • K w₂) := by
          dsimp only [g]
          rw [one_smul, map_add, map_smul, map_smul]
        _ = (a + b) • xbar + (a • K w₁ + b • K w₂) := by rw [hab]
        _ = a • g w₁ + b • g w₂ := by
          dsimp only [g]
          rw [add_smul, smul_add, smul_add]
          abel
    rw [hcomb]
    exact hDF_conv hw₁ hw₂ ha hb hab
  have hCW_weak : TauCeti.IsWeakSeqClosed CW := hCW_closed.isWeakSeqClosed_of_convex hCW_conv
  let Φ : X → EReal := fun w ↦ ((‖F (g w) - yd‖ ^ 2 + α * ‖w‖ ^ 2 : ℝ) : EReal)
  have hΦ_coerc : TauCeti.IsNormCoerciveOn Φ CW := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := α) (β := 0) (p := 2)
      hα (by norm_num) fun w _ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [Real.rpow_two, sub_zero]
    linarith [sq_nonneg ‖F (g w) - yd‖]
  have hΦ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn Φ CW := by
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
    intro w hw u hu hlim
    have hg_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (g (u n))) atTop
        (𝓝 (toWeakSpace ℝ X (g w))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
      intro f
      simpa only [g, map_add, ContinuousLinearMap.comp_apply] using
        tendsto_const_nhds.add (hlim (f.comp K))
    have hF_lim := hF_weak hu hw hg_lim
    have hFsub_lim : Tendsto (fun n ↦ toWeakSpace ℝ Y (F (g (u n)) - yd)) atTop
        (𝓝 (toWeakSpace ℝ Y (F (g w) - yd))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hF_lim ⊢
      intro ℓ
      simpa only [map_sub] using (hF_lim ℓ).sub tendsto_const_nhds
    have hlsc_misfit : ((‖F (g w) - yd‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ ((‖F (g (u n)) - yd‖ ^ 2 : ℝ) : EReal)) atTop := by
      simpa only [Real.rpow_two] using
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
          (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := Y) (p := 2) (by norm_num)) hFsub_lim
    have hlsc_norm : ((‖w‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ ((‖u n‖ ^ 2 : ℝ) : EReal)) atTop := by
      simpa only [Real.rpow_two] using
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
          (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := X) (p := 2) (by norm_num)) hlim
    have hlsc_pen : ((α * ‖w‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ ((α * ‖u n‖ ^ 2 : ℝ) : EReal)) atTop := by
      have hmul : (α : EReal) * ((‖w‖ ^ 2 : ℝ) : EReal) ≤
          liminf (fun n ↦ (α : EReal) * ((‖u n‖ ^ 2 : ℝ) : EReal)) atTop := by
        rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hα.le)
          (EReal.coe_ne_top α)]
        exact mul_le_mul_of_nonneg_left hlsc_norm (EReal.coe_nonneg.mpr hα.le)
      simpa only [EReal.coe_mul] using hmul
    calc
      Φ w = ((‖F (g w) - yd‖ ^ 2 : ℝ) : EReal) + ((α * ‖w‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_add _ _
      _ ≤ liminf (fun n ↦ ((‖F (g (u n)) - yd‖ ^ 2 : ℝ) : EReal)) atTop +
            liminf (fun n ↦ ((α * ‖u n‖ ^ 2 : ℝ) : EReal)) atTop :=
        add_le_add hlsc_misfit hlsc_pen
      _ ≤ liminf (fun n ↦ ((‖F (g (u n)) - yd‖ ^ 2 : ℝ) : EReal) +
            ((α * ‖u n‖ ^ 2 : ℝ) : EReal)) atTop :=
        EReal.le_liminf_add
      _ = liminf (fun n ↦ Φ (u n)) atTop := by simp only [Φ, EReal.coe_add]
  obtain ⟨w₀, hw₀_CW, hw₀_min, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      ⟨0, h0_CW⟩ hCW_weak hΦ_lsc (Or.inr hΦ_coerc)
  refine ⟨g w₀, hw₀_CW, ?_⟩
  have hgw₀_sub : g w₀ - xbar = K w₀ := add_sub_cancel_left xbar (K w₀)
  have hxad : g w₀ - xbar ∈ B.domain := hgw₀_sub ▸ hB.invCLM_mem_domain w₀
  refine ⟨hxad, fun x hxDF hxB ↦ ?_⟩
  set w := B ⟨x - xbar, hxB⟩
  have hgw : g w = x := by
    dsimp only [g]
    rw [hB.invCLM_apply ⟨x - xbar, hxB⟩, add_sub_cancel]
  have hw_CW : w ∈ CW := by change g w ∈ DF; rwa [hgw]
  have hle := EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hw₀_min w hw_CW)
  have hB_w₀ : B ⟨g w₀ - xbar, hxad⟩ = w₀ := by
    have hsub_eq : (⟨g w₀ - xbar, hxad⟩ : B.domain) = ⟨K w₀, hB.invCLM_mem_domain w₀⟩ :=
      Subtype.ext hgw₀_sub
    rw [hsub_eq, hB.apply_invCLM]
  simpa only [tikhonovValue_def, hB_w₀, hgw] using hle

/-- Under the standing assumption `xbar ∈ DF` and `xbar ∈ B.domain`, for every `yd : Y` and
`α > 0` there exists a Tikhonov minimizer `xad ∈ B.domain`. -/
theorem exists_mem_domain_and_isTikhonovMinimizer {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {DF : Set X} (hDF_closed : IsClosed DF)
    (hDF_conv : Convex ℝ DF) {xbar : X} (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    {F : X → Y} (hF_weak : IsWeakSeqContinuousOn F DF) (yd : Y) {α : ℝ} (hα : 0 < α) :
    ∃ xad ∈ B.domain, IsTikhonovMinimizer B DF F xbar yd α xad := by
  obtain ⟨xad, hxad⟩ := exists_isTikhonovMinimizer hB hDF_closed hDF_conv hxbar_DF hF_weak yd hα
  exact ⟨xad, hxad.mem_domain hxbar_B, hxad⟩

end TikhonovExistence
end Papers.arxiv_2012_11216
