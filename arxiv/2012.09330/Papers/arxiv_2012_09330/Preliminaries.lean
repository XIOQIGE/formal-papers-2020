module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Luan, Do Sang Kim, Nguyen Dong
   Yen, "Two Optimal Value Functions in Parametric Conic Linear Programming", arXiv:2012.09330,
   https://arxiv.org/abs/2012.09330. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Luan, Do Sang Kim, and
Nguyen Dong Yen, "Two Optimal Value Functions in Parametric Conic Linear Programming",
arXiv:2012.09330 (v1), https://arxiv.org/abs/2012.09330. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.Conic.FinitelyGenerated
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Preliminaries on Parametric Conic Linear Programming

This module formalizes the foundational definitions, primal-dual conic linear programs, weak and
strong duality under strict feasibility, conic Farkas-type lemmas, parametric optimal value
functions, and polyhedral convex cone characterizations from `arXiv:2012.09330v1`:

1. **Extended-real directional derivatives and subdifferentials**: right-hand difference-quotient
   limits `ConicLinearProgram.HasERealDirDerivAt` and `ConicLinearProgram.erealDirDeriv`, proper
   extended-real convexity `ConicLinearProgram.IsProperERealConvex`, difference-quotient
   monotonicity and infimum representation of directional derivatives, and the Euclidean inner
   product subdifferential characterization `ConicLinearProgram.mem_subdifferential_inner_iff`.
2. **Cone orderings, primal `(P)` and dual `(D)` conic linear programs, and weak duality**:
   `ConicLinearProgram.coneGe`, `ConicLinearProgram.coneGt`, feasible sets, optimal values in
   `EReal`, optimal solution sets, closedness, convexity, and weak duality
   `ConicLinearProgram.conicDualOptVal_le_conicPrimalOptVal`.
3. **Strict feasibility, strong duality, and Farkas-type alternatives**: primal and dual strict
   feasibility predicates `ConicLinearProgram.IsConicPrimalStrictlyFeasible` and
   `ConicLinearProgram.IsConicDualStrictlyFeasible`, strong conic duality with dual/primal
   solution attainment, and the primal/dual conic Farkas lemmas
   `ConicLinearProgram.conic_farkas_primal` and `ConicLinearProgram.conic_farkas_dual`.
4. **Parametric optimal value functions and polyhedral proper cones**: the right-hand-side
   perturbation value function `ConicLinearProgram.rhsValueFun` (`φ`), the objective-perturbation
   value function `ConicLinearProgram.objValueFun` (`ψ`), their convexity/concavity and properness,
   and polyhedral proper cones `ConicLinearProgram.IsPolyhedralProperCone` with Minkowski–Weyl
   finite generation, dual polyhedrality, and `K* = Bᵀ(ℝ^k_+)`.

## Main declarations

- `ConicLinearProgram.HasERealDirDerivAt`, `ConicLinearProgram.erealDirDeriv`,
  `ConicLinearProgram.IsProperERealConvex`,
  `ConicLinearProgram.hasERealDirDerivAt_sInf_of_isProperERealConvex`,
  `ConicLinearProgram.erealDirDeriv_eq_sInf_of_isProperERealConvex`,
  `ConicLinearProgram.erealDirDeriv_le_sub`,
  `ConicLinearProgram.mem_subdifferential_inner_iff`.
- `ConicLinearProgram.coneGe`, `ConicLinearProgram.coneGt`,
  `ConicLinearProgram.conicPrimalFeasible`, `ConicLinearProgram.conicPrimalOptVal`,
  `ConicLinearProgram.conicPrimalSolutions`, `ConicLinearProgram.conicDualFeasible`,
  `ConicLinearProgram.conicDualOptVal`, `ConicLinearProgram.conicDualSolutions`,
  `ConicLinearProgram.inner_le_inner_of_feasible`,
  `ConicLinearProgram.conicDualOptVal_le_conicPrimalOptVal`.
- `ConicLinearProgram.IsConicPrimalStrictlyFeasible`,
  `ConicLinearProgram.IsConicDualStrictlyFeasible`,
  `ConicLinearProgram.exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible`,
  `ConicLinearProgram.exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible`,
  `ConicLinearProgram.conic_farkas_primal`, `ConicLinearProgram.conic_farkas_dual`.
- `ConicLinearProgram.rhsValueFun`, `ConicLinearProgram.isProperERealConvex_rhsValueFun`,
  `ConicLinearProgram.objValueFun`, `ConicLinearProgram.isProperERealConvex_neg_objValueFun`,
  `ConicLinearProgram.IsPolyhedralProperCone`,
  `ConicLinearProgram.isPolyhedralProperCone_iff_fg`,
  `ConicLinearProgram.isPolyhedralProperCone_innerDual_iff`,
  `ConicLinearProgram.isPolyhedralProperCone_nonnegOrthant`,
  `ConicLinearProgram.innerDual_eq_image_transpose_nonneg`.

## Source correspondence

In `LuanKimYen_201215.tex`:
- Section 2, lines 85–91 (directional derivative and subdifferential of proper convex functions):
  `ConicLinearProgram.HasERealDirDerivAt`, `ConicLinearProgram.erealDirDeriv`,
  `ConicLinearProgram.IsProperERealConvex`,
  `ConicLinearProgram.monotoneOn_sub_div_of_isProperERealConvex`,
  `ConicLinearProgram.hasERealDirDerivAt_sInf_of_isProperERealConvex`,
  `ConicLinearProgram.erealDirDeriv_eq_sInf_of_isProperERealConvex`,
  `ConicLinearProgram.erealDirDeriv_le_sub`,
  `ConicLinearProgram.mem_subdifferential_inner_iff`.
- Section 2, line 101 (cone orderings `≥_K` and `>_K`):
  `ConicLinearProgram.coneGe`, `ConicLinearProgram.coneGt`,
  `ConicLinearProgram.coneGe_of_coneGt`.
- Section 2, lines 104–115 (`(P)`, `(D)`, and weak duality):
  `ConicLinearProgram.conicPrimalFeasible`, `ConicLinearProgram.conicPrimalOptVal`,
  `ConicLinearProgram.conicPrimalSolutions`, `ConicLinearProgram.conicDualFeasible`,
  `ConicLinearProgram.conicDualOptVal`, `ConicLinearProgram.conicDualSolutions`,
  `ConicLinearProgram.inner_le_inner_of_feasible`,
  `ConicLinearProgram.conicDualOptVal_le_conicPrimalOptVal`.
- `\label{strict_feassibility}` (lines 117–118):
  `ConicLinearProgram.IsConicPrimalStrictlyFeasible`,
  `ConicLinearProgram.IsConicDualStrictlyFeasible`.
- `\label{Strong_duallity}` (lines 122–123):
  `ConicLinearProgram.exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible`,
  `ConicLinearProgram.exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible`.
- `\label{Farkas_type}` and `\label{FK_proof_1}`, `\label{FK_proof_2}` (lines 127–150):
  `ConicLinearProgram.conic_farkas_primal`, `ConicLinearProgram.conic_farkas_dual`.
- Section 2, lines 155–158 and Section 3, line 161 (optimal value functions `φ` and `ψ`):
  `ConicLinearProgram.rhsValueFun`, `ConicLinearProgram.rhsValueFun_combo_le`,
  `ConicLinearProgram.rhsValueFun_combo_le_of_feasible_nonempty`,
  `ConicLinearProgram.isProperERealConvex_rhsValueFun`,
  `ConicLinearProgram.objValueFun`, `ConicLinearProgram.le_objValueFun_combo`,
  `ConicLinearProgram.isProperERealConvex_neg_objValueFun`.
- Section 5, lines 392–393 and 415–418 (polyhedral convex cones and dual representation):
  `ConicLinearProgram.IsPolyhedralProperCone`,
  `ConicLinearProgram.isPolyhedralProperCone_iff_fg`,
  `ConicLinearProgram.isPolyhedralProperCone_innerDual_iff`,
  `ConicLinearProgram.isPolyhedralProperCone_nonnegOrthant`,
  `ConicLinearProgram.innerDual_eq_image_transpose_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_09330.ConicLinearProgram

/-! ### Extended-real directional derivatives, proper convexity, and subdifferentials -/

section ERealDirDeriv
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Predicate asserting that `f : E → EReal` has extended-real right-hand directional derivative
`L : EReal` at `x` in the direction `h`, i.e., `(f (x + t • h) - f x) / t → L` as `t → 0⁺`. -/
def HasERealDirDerivAt (f : E → EReal) (x h : E) (L : EReal) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds L)

/-- Definitional equality for `ConicLinearProgram.HasERealDirDerivAt`. -/
lemma hasERealDirDerivAt_def (f : E → EReal) (x h : E) (L : EReal) :
    HasERealDirDerivAt f x h L =
      Filter.Tendsto (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := rfl

@[simp, grind =] lemma hasERealDirDerivAt_iff {f : E → EReal} {x h : E} {L : EReal} :
    HasERealDirDerivAt f x h L ↔
      Filter.Tendsto (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := .rfl

/-- The extended-real directional derivative `f'(x; h)` of `f : E → EReal` at `x` in the direction
`h`, defined as the right-hand limit `lim_{t → 0⁺} (f (x + t • h) - f x) / t` in `EReal`. -/
noncomputable def erealDirDeriv (f : E → EReal) (x h : E) : EReal :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal))

/-- Definitional equality for `ConicLinearProgram.erealDirDeriv`. -/
lemma erealDirDeriv_def (f : E → EReal) (x h : E) :
    erealDirDeriv f x h =
      limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal)) := rfl

/-- When `HasERealDirDerivAt f x h L` holds, `erealDirDeriv f x h` equals `L`. -/
theorem HasERealDirDerivAt.erealDirDeriv_eq {f : E → EReal} {x h : E} {L : EReal}
    (hf : HasERealDirDerivAt f x h L) : erealDirDeriv f x h = L :=
  hf.limUnder_eq

/-- At any point `x` where `f x` is finite, `f` has directional derivative `0` in the zero
direction. -/
theorem hasERealDirDerivAt_zero_right {f : E → EReal} {x : E}
    (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    HasERealDirDerivAt f x 0 0 := by
  rw [hasERealDirDerivAt_iff]
  have hsub : f x - f x = 0 := EReal.sub_self hx_top hx_bot
  have hzero : (fun t : ℝ ↦ (f (x + t • (0 : E)) - f x) / (t : EReal)) = fun _ ↦ 0 := by
    ext t
    rw [smul_zero, add_zero, hsub, EReal.zero_div]
  rw [hzero]
  exact tendsto_const_nhds

/-- At any point `x` where `f x` is finite, `erealDirDeriv f x 0 = 0`. -/
theorem erealDirDeriv_zero_right {f : E → EReal} {x : E}
    (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    erealDirDeriv f x 0 = 0 :=
  (hasERealDirDerivAt_zero_right hx_bot hx_top).erealDirDeriv_eq

/-- An extended-real function `f : E → EReal` is a *proper convex function* if it never takes the
value `⊥`, takes a value strictly below `⊤` at least once, and satisfies Jensen's inequality in
`EReal` for all convex combinations. -/
def IsProperERealConvex (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
    ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- Definitional equality for `ConicLinearProgram.IsProperERealConvex`. -/
lemma isProperERealConvex_def (f : E → EReal) :
    IsProperERealConvex f =
      ((∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
        ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y) := rfl

@[simp, grind =] lemma isProperERealConvex_iff {f : E → EReal} :
    IsProperERealConvex f ↔
      (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧
        ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := .rfl

/-- For a proper extended-real convex function `f` finite at `x`, the difference quotient
`t ↦ (f (x + t • h) - f x) / t` is monotone on `(0, ∞)`. -/
theorem monotoneOn_sub_div_of_isProperERealConvex {f : E → EReal} {x : E}
    (hf : IsProperERealConvex f) (hx_top : f x ≠ ⊤) (h : E) :
    MonotoneOn (fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  set r : ℝ := (f x).toReal
  have hfx : f x = (r : EReal) := (EReal.coe_toReal hx_top (hf.1 x)).symm
  have ht₁_pos : (0 : ℝ) < t₁ := ht₁
  have ht₂_pos : (0 : ℝ) < t₂ := ht₂
  rcases eq_or_ne (f (x + t₂ • h)) ⊤ with hy_top | hy_top
  · have hrhs : (⊤ : EReal) / (t₂ : EReal) = ⊤ := by
      rw [div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_coe_of_pos (inv_pos.mpr ht₂_pos)]
    rw [hy_top, hfx, EReal.top_sub_coe, hrhs]
    exact le_top
  · set s₂ : ℝ := (f (x + t₂ • h)).toReal
    have hfy₂ : f (x + t₂ • h) = (s₂ : EReal) :=
      (EReal.coe_toReal hy_top (hf.1 (x + t₂ • h))).symm
    let a : ℝ := 1 - t₁ / t₂
    let b : ℝ := t₁ / t₂
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one ht₂_pos).mpr hle)
    have hb : 0 ≤ b := div_nonneg ht₁_pos.le ht₂_pos.le
    have hab : a + b = 1 := sub_add_cancel 1 (t₁ / t₂)
    have hpt : a • x + b • (x + t₂ • h) = x + t₁ • h := by
      have hbt₂ : b * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul, hbt₂]
    have hconv := hf.2.2 x (x + t₂ • h) a b ha hb hab
    rw [hpt, hfx, hfy₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconv
    have hy₁_top : f (x + t₁ • h) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv
    set s₁ : ℝ := (f (x + t₁ • h)).toReal
    have hfy₁ : f (x + t₁ • h) = (s₁ : EReal) :=
      (EReal.coe_toReal hy₁_top (hf.1 (x + t₁ • h))).symm
    rw [hfy₁, EReal.coe_le_coe_iff] at hconv
    have hreal : (s₁ - r) / t₁ ≤ (s₂ - r) / t₂ := by
      have hsub : s₁ - r ≤ (t₁ / t₂) * (s₂ - r) := by
        dsimp [a, b] at hconv
        linarith
      rw [div_le_iff₀ ht₁_pos]
      have hmul : (s₂ - r) / t₂ * t₁ = (t₁ / t₂) * (s₂ - r) := by ring
      linarith
    have hq₁ : ((s₁ : EReal) - (r : EReal)) / (t₁ : EReal) = (((s₁ - r) / t₁ : ℝ) : EReal) := by
      rw [div_eq_mul_inv, ← EReal.coe_sub, ← EReal.coe_inv, ← EReal.coe_mul, ← div_eq_mul_inv]
    have hq₂ : ((s₂ : EReal) - (r : EReal)) / (t₂ : EReal) = (((s₂ - r) / t₂ : ℝ) : EReal) := by
      rw [div_eq_mul_inv, ← EReal.coe_sub, ← EReal.coe_inv, ← EReal.coe_mul, ← div_eq_mul_inv]
    rw [hfy₁, hfy₂, hfx, hq₁, hq₂]
    exact EReal.coe_le_coe_iff.mpr hreal

/-- Rockafellar's directional derivative theorem for proper extended-real convex functions: if
`IsProperERealConvex f` and `f x ≠ ⊤`, then the right-hand difference quotients of `f` at `x` in
any direction `h` converge as `t → 0⁺` to their infimum over `t > 0`. -/
theorem hasERealDirDerivAt_sInf_of_isProperERealConvex {f : E → EReal} {x : E}
    (hf : IsProperERealConvex f) (hx_top : f x ≠ ⊤) (h : E) :
    HasERealDirDerivAt f x h
      (sInf ((fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal)) '' Set.Ioi 0)) :=
  (monotoneOn_sub_div_of_isProperERealConvex hf hx_top h).tendsto_nhdsGT (OrderBot.bddBelow _)

/-- For a proper extended-real convex function `f` with `f x ≠ ⊤`, the directional derivative
`erealDirDeriv f x h` equals `inf_{t > 0} (f (x + t • h) - f x) / t`. -/
theorem erealDirDeriv_eq_sInf_of_isProperERealConvex {f : E → EReal} {x : E}
    (hf : IsProperERealConvex f) (hx_top : f x ≠ ⊤) (h : E) :
    erealDirDeriv f x h =
      sInf ((fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal)) '' Set.Ioi 0) :=
  (hasERealDirDerivAt_sInf_of_isProperERealConvex hf hx_top h).erealDirDeriv_eq

/-- Global difference lower bound for the directional derivative of a proper extended-real convex
function: when `f x ≠ ⊤`, `erealDirDeriv f x h ≤ f (x + h) - f x`. -/
theorem erealDirDeriv_le_sub {f : E → EReal} {x : E}
    (hf : IsProperERealConvex f) (hx_top : f x ≠ ⊤) (h : E) :
    erealDirDeriv f x h ≤ f (x + h) - f x := by
  rw [erealDirDeriv_eq_sInf_of_isProperERealConvex hf hx_top h]
  have hmem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hle :
      sInf ((fun t : ℝ ↦ (f (x + t • h) - f x) / (t : EReal)) '' Set.Ioi 0) ≤
        (f (x + (1 : ℝ) • h) - f x) / ((1 : ℝ) : EReal) :=
    sInf_le ⟨1, hmem, rfl⟩
  rwa [one_smul, EReal.coe_one, div_one] at hle

end ERealDirDeriv

section SubdifferentialInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space `E`, when `f : E → EReal` is finite at `x`, a vector `p : E`
belongs to `TauCeti.subdifferential (innerₗ E) f x` if and only if
`⟪p, x' - x⟫_ℝ ≤ f x' - f x` in `EReal` for all `x' : E`. -/
theorem mem_subdifferential_inner_iff {f : E → EReal} {x p : E}
    (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) :
    p ∈ TauCeti.subdifferential (innerₗ E) f x ↔
      ∀ x', (inner ℝ p (x' - x) : EReal) ≤ f x' - f x := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [hx_bot, hx_top, ne_eq, not_false_eq_true, true_and, innerₗ_apply_apply]
  set r : ℝ := (f x).toReal
  have hfx : f x = (r : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  rw [hfx]
  refine forall_congr' fun x' ↦ ?_
  rw [real_inner_comm (x' - x) p]
  generalize f x' = z
  induction z with
  | bot =>
    rw [← EReal.coe_add, EReal.bot_sub]
    simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top =>
    rw [EReal.top_sub_coe]
    simp

end SubdifferentialInner

/-! ### Cone orderings `≥_K` and `>_K` -/

section ConeOrderings
variable {m : ℕ}

/-- The non-strict cone ordering `y₁ ≥_K y₂` induced by a proper cone `K` in
`EuclideanSpace ℝ (Fin m)`, defined by `y₁ - y₂ ∈ K`. -/
def coneGe (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : Prop :=
  y₁ - y₂ ∈ K

/-- Definitional equality for `ConicLinearProgram.coneGe`. -/
lemma coneGe_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneGe K y₁ y₂ = (y₁ - y₂ ∈ K) := rfl

@[simp, grind =] lemma coneGe_iff {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    coneGe K y₁ y₂ ↔ y₁ - y₂ ∈ K := .rfl

/-- The strict cone ordering `y₁ >_K y₂` induced by a proper cone `K` in
`EuclideanSpace ℝ (Fin m)`, defined by `y₁ - y₂ ∈ interior K`. -/
def coneGt (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : Prop :=
  y₁ - y₂ ∈ interior (K : Set (EuclideanSpace ℝ (Fin m)))

/-- Definitional equality for `ConicLinearProgram.coneGt`. -/
lemma coneGt_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    coneGt K y₁ y₂ = (y₁ - y₂ ∈ interior (K : Set (EuclideanSpace ℝ (Fin m)))) := rfl

@[simp, grind =] lemma coneGt_iff {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    coneGt K y₁ y₂ ↔ y₁ - y₂ ∈ interior (K : Set (EuclideanSpace ℝ (Fin m))) := .rfl

/-- Strict cone inequality `y₁ >_K y₂` implies `y₁ ≥_K y₂`. -/
theorem coneGe_of_coneGt {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (h : coneGt K y₁ y₂) :
    coneGe K y₁ y₂ :=
  interior_subset h

end ConeOrderings

/-! ### Primal `(P)` and dual `(D)` conic linear programs and weak duality -/

section ProgramsAndWeakDuality
variable {m n : ℕ}

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x ((Aᵀ).toEuclideanLin y) = inner ℝ (A.toEuclideanLin x) y := by
  have hadj : (Aᵀ).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_right]

/-- The feasible set `ℱ(P) = {x ∈ ℝⁿ | A x ≥_K b}` of the primal conic linear program `(P)`. -/
def conicPrimalFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | coneGe K (A.toEuclideanLin x) b}

/-- Definitional equality for `ConicLinearProgram.conicPrimalFeasible`. -/
lemma conicPrimalFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    conicPrimalFeasible K A b = {x | coneGe K (A.toEuclideanLin x) b} := rfl

@[simp, grind =] lemma mem_conicPrimalFeasible_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ conicPrimalFeasible K A b ↔ coneGe K (A.toEuclideanLin x) b := .rfl

/-- The feasible set `conicPrimalFeasible K A b` of `(P)` is closed. -/
theorem isClosed_conicPrimalFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsClosed (conicPrimalFeasible K A b) :=
  K.isClosed.preimage (A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const)

/-- The feasible set `conicPrimalFeasible K A b` of `(P)` is convex. -/
theorem convex_conicPrimalFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (conicPrimalFeasible K A b) := by
  rintro x₁ hx₁ x₂ hx₂ u v hu hv huv
  simp only [mem_conicPrimalFeasible_iff, coneGe_iff] at hx₁ hx₂ ⊢
  have hlin : A.toEuclideanLin (u • x₁ + v • x₂) - b =
      u • (A.toEuclideanLin x₁ - b) + v • (A.toEuclideanLin x₂ - b) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc u • A.toEuclideanLin x₁ + v • A.toEuclideanLin x₂ - b
        = u • A.toEuclideanLin x₁ + v • A.toEuclideanLin x₂ - (u + v) • b := by
            rw [huv, one_smul]
      _ = u • A.toEuclideanLin x₁ - u • b + (v • A.toEuclideanLin x₂ - v • b) := by
            rw [add_smul]; abel
  rw [hlin]
  exact K.convex hx₁ hx₂ hu hv huv

/-- The optimal value `v(P) = inf {⟪c, x⟫_ℝ | A x ≥_K b}` in `EReal` (`⊤` when infeasible). -/
noncomputable def conicPrimalOptVal (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf ((fun x ↦ (inner ℝ c x : EReal)) '' conicPrimalFeasible K A b)

/-- Definitional `sInf` formula for `ConicLinearProgram.conicPrimalOptVal`. -/
lemma conicPrimalOptVal_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicPrimalOptVal K A b c =
      sInf ((fun x ↦ (inner ℝ c x : EReal)) '' conicPrimalFeasible K A b) := rfl

/-- When the primal feasible set is empty, `conicPrimalOptVal K A b c = ⊤`. -/
theorem conicPrimalOptVal_eq_top_of_empty {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (h : conicPrimalFeasible K A b = ∅) :
    conicPrimalOptVal K A b c = ⊤ := by
  simp [conicPrimalOptVal_def, h]

/-- Universal lower-bound characterization of `conicPrimalOptVal` in `EReal`. -/
theorem le_conicPrimalOptVal_iff {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {v : EReal} :
    v ≤ conicPrimalOptVal K A b c ↔
      ∀ x ∈ conicPrimalFeasible K A b, v ≤ (inner ℝ c x : EReal) := by
  rw [conicPrimalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every primal feasible point upper-bounds `conicPrimalOptVal`. -/
theorem conicPrimalOptVal_le_of_mem {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ conicPrimalFeasible K A b) :
    conicPrimalOptVal K A b c ≤ (inner ℝ c x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Nonemptiness of the primal feasible set implies `conicPrimalOptVal K A b c < ⊤`. -/
theorem conicPrimalOptVal_lt_top_of_nonempty {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (hP : (conicPrimalFeasible K A b).Nonempty) :
    conicPrimalOptVal K A b c < ⊤ :=
  let ⟨x, hx⟩ := hP
  (conicPrimalOptVal_le_of_mem hx).trans_lt (EReal.coe_lt_top (inner ℝ c x))

/-- The optimal solution set `𝒮(P) = {x ∈ ℱ(P) | ⟪c, x⟫_ℝ = v(P)}` of `(P)`. -/
def conicPrimalSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ conicPrimalFeasible K A b | (inner ℝ c x : EReal) = conicPrimalOptVal K A b c}

/-- Definitional equality for `ConicLinearProgram.conicPrimalSolutions`. -/
lemma conicPrimalSolutions_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicPrimalSolutions K A b c =
      {x ∈ conicPrimalFeasible K A b | (inner ℝ c x : EReal) = conicPrimalOptVal K A b c} := rfl

@[simp, grind =] lemma mem_conicPrimalSolutions_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c x : EuclideanSpace ℝ (Fin n)} :
    x ∈ conicPrimalSolutions K A b c ↔
      x ∈ conicPrimalFeasible K A b ∧ (inner ℝ c x : EReal) = conicPrimalOptVal K A b c := .rfl

/-- A point belongs to `conicPrimalSolutions K A b c` if and only if it is primal feasible and
minimizes `⟪c, x⟫_ℝ` over `conicPrimalFeasible K A b`. -/
theorem mem_conicPrimalSolutions_iff_forall_le
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c x : EuclideanSpace ℝ (Fin n)} :
    x ∈ conicPrimalSolutions K A b c ↔
      x ∈ conicPrimalFeasible K A b ∧
        ∀ x' ∈ conicPrimalFeasible K A b, inner ℝ c x ≤ inner ℝ c x' := by
  rw [mem_conicPrimalSolutions_iff]
  refine ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ conicPrimalOptVal_le_of_mem hx')⟩,
    fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm
      (le_conicPrimalOptVal_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))
      (conicPrimalOptVal_le_of_mem hx)⟩⟩

/-- The primal solution set `conicPrimalSolutions K A b c` is closed. -/
theorem isClosed_conicPrimalSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    IsClosed (conicPrimalSolutions K A b c) :=
  (isClosed_conicPrimalFeasible K A b).inter
    (isClosed_eq (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id))
      continuous_const)

/-- The primal solution set `conicPrimalSolutions K A b c` is convex. -/
theorem convex_conicPrimalSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (conicPrimalSolutions K A b c) := by
  rintro x₁ hx₁ x₂ hx₂ u v hu hv huv
  rw [mem_conicPrimalSolutions_iff_forall_le] at hx₁ hx₂ ⊢
  refine ⟨convex_conicPrimalFeasible K A b hx₁.1 hx₂.1 hu hv huv, fun x' hx' ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc u * inner ℝ c x₁ + v * inner ℝ c x₂
      ≤ u * inner ℝ c x' + v * inner ℝ c x' :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 x' hx') hu)
          (mul_le_mul_of_nonneg_left (hx₂.2 x' hx') hv)
    _ = inner ℝ c x' := by rw [← add_mul, huv, one_mul]

/-- The feasible set `ℱ(D) = {y ∈ ℝᵐ | Aᵀ y = c ∧ y ≥_{K*} 0}` of the dual conic linear program
`(D)`. -/
def conicDualFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | (Aᵀ).toEuclideanLin y = c ∧
    coneGe (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y 0}

/-- Definitional equality for `ConicLinearProgram.conicDualFeasible`. -/
lemma conicDualFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    conicDualFeasible K A c =
      {y | (Aᵀ).toEuclideanLin y = c ∧
        coneGe (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y 0} := rfl

@[simp, grind =] lemma mem_conicDualFeasible_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ conicDualFeasible K A c ↔
      (Aᵀ).toEuclideanLin y = c ∧
        y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) := by
  simp [conicDualFeasible_def]

/-- The feasible set `conicDualFeasible K A c` of `(D)` is closed. -/
theorem isClosed_conicDualFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    IsClosed (conicDualFeasible K A c) := by
  have heq : conicDualFeasible K A c =
      {y | (Aᵀ).toEuclideanLin y = c} ∩
        (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
          Set (EuclideanSpace ℝ (Fin m))) := by
    ext y; simp
  rw [heq]
  exact (isClosed_eq (Aᵀ).toEuclideanLin.continuous_of_finiteDimensional continuous_const).inter
    (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).isClosed

/-- The feasible set `conicDualFeasible K A c` of `(D)` is convex. -/
theorem convex_conicDualFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (conicDualFeasible K A c) := by
  rintro y₁ hy₁ y₂ hy₂ u v hu hv huv
  rw [mem_conicDualFeasible_iff] at hy₁ hy₂ ⊢
  refine ⟨?_, (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).convex
    hy₁.2 hy₂.2 hu hv huv⟩
  rw [map_add, map_smul, map_smul, hy₁.1, hy₂.1, ← add_smul, huv, one_smul]

/-- The optimal value `v(D) = sup {⟪b, y⟫_ℝ | Aᵀ y = c, y ≥_{K*} 0}` in `EReal` (`⊥` when
infeasible). -/
noncomputable def conicDualOptVal (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup ((fun y ↦ (inner ℝ b y : EReal)) '' conicDualFeasible K A c)

/-- Definitional `sSup` formula for `ConicLinearProgram.conicDualOptVal`. -/
lemma conicDualOptVal_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicDualOptVal K A b c =
      sSup ((fun y ↦ (inner ℝ b y : EReal)) '' conicDualFeasible K A c) := rfl

/-- When the dual feasible set is empty, `conicDualOptVal K A b c = ⊥`. -/
theorem conicDualOptVal_eq_bot_of_empty {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (h : conicDualFeasible K A c = ∅) :
    conicDualOptVal K A b c = ⊥ := by
  simp [conicDualOptVal_def, h]

/-- Universal upper-bound characterization of `conicDualOptVal` in `EReal`. -/
theorem conicDualOptVal_le_iff {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {v : EReal} :
    conicDualOptVal K A b c ≤ v ↔
      ∀ y ∈ conicDualFeasible K A c, (inner ℝ b y : EReal) ≤ v := by
  rw [conicDualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Every dual feasible point lower-bounds `conicDualOptVal`. -/
theorem le_conicDualOptVal_of_mem {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b y : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (hy : y ∈ conicDualFeasible K A c) :
    (inner ℝ b y : EReal) ≤ conicDualOptVal K A b c :=
  le_sSup ⟨y, hy, rfl⟩

/-- Nonemptiness of the dual feasible set implies `⊥ < conicDualOptVal K A b c`. -/
theorem bot_lt_conicDualOptVal_of_nonempty {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (hD : (conicDualFeasible K A c).Nonempty) :
    ⊥ < conicDualOptVal K A b c :=
  let ⟨y, hy⟩ := hD
  (EReal.bot_lt_coe (inner ℝ b y)).trans_le (le_conicDualOptVal_of_mem hy)

/-- The optimal solution set `𝒮(D) = {y ∈ ℱ(D) | ⟪b, y⟫_ℝ = v(D)}` of `(D)`. -/
def conicDualSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = conicDualOptVal K A b c}

/-- Definitional equality for `ConicLinearProgram.conicDualSolutions`. -/
lemma conicDualSolutions_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicDualSolutions K A b c =
      {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = conicDualOptVal K A b c} := rfl

@[simp, grind =] lemma mem_conicDualSolutions_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b y : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} :
    y ∈ conicDualSolutions K A b c ↔
      y ∈ conicDualFeasible K A c ∧ (inner ℝ b y : EReal) = conicDualOptVal K A b c := .rfl

/-- A point belongs to `conicDualSolutions K A b c` if and only if it is dual feasible and
maximizes `⟪b, y⟫_ℝ` over `conicDualFeasible K A c`. -/
theorem mem_conicDualSolutions_iff_forall_le
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b y : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)} :
    y ∈ conicDualSolutions K A b c ↔
      y ∈ conicDualFeasible K A c ∧
        ∀ y' ∈ conicDualFeasible K A c, inner ℝ b y' ≤ inner ℝ b y := by
  rw [mem_conicDualSolutions_iff]
  refine ⟨fun ⟨hy, heq⟩ ↦ ⟨hy, fun y' hy' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ le_conicDualOptVal_of_mem hy')⟩,
    fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
      (le_conicDualOptVal_of_mem hy)
      (conicDualOptVal_le_iff.mpr fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hle y' hy'))⟩⟩

/-- The dual solution set `conicDualSolutions K A b c` is closed. -/
theorem isClosed_conicDualSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    IsClosed (conicDualSolutions K A b c) :=
  (isClosed_conicDualFeasible K A c).inter
    (isClosed_eq (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id))
      continuous_const)

/-- The dual solution set `conicDualSolutions K A b c` is convex. -/
theorem convex_conicDualSolutions (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (conicDualSolutions K A b c) := by
  rintro y₁ hy₁ y₂ hy₂ u v hu hv huv
  rw [mem_conicDualSolutions_iff_forall_le] at hy₁ hy₂ ⊢
  refine ⟨convex_conicDualFeasible K A c hy₁.1 hy₂.1 hu hv huv, fun y' hy' ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc inner ℝ b y'
      = u * inner ℝ b y' + v * inner ℝ b y' := by rw [← add_mul, huv, one_mul]
    _ ≤ u * inner ℝ b y₁ + v * inner ℝ b y₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 y' hy') hu)
          (mul_le_mul_of_nonneg_left (hy₂.2 y' hy') hv)

/-- Pointwise weak conic duality: for any primal feasible `x` and dual feasible `y`,
`⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ`. -/
theorem inner_le_inner_of_feasible {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b y : EuclideanSpace ℝ (Fin m)}
    {c x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ conicPrimalFeasible K A b) (hy : y ∈ conicDualFeasible K A c) :
    inner ℝ b y ≤ inner ℝ c x := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff] at hx
  rw [mem_conicDualFeasible_iff] at hy
  have hgap : inner ℝ c x - inner ℝ b y = inner ℝ (A.toEuclideanLin x - b) y := by
    rw [← hy.1, real_inner_comm x ((Aᵀ).toEuclideanLin y),
      inner_toEuclideanLin_transpose A x y, inner_sub_left]
  exact sub_nonneg.mp (hgap.symm ▸ hy.2 hx)

/-- Unconditional weak conic duality in `EReal`:
`conicDualOptVal K A b c ≤ conicPrimalOptVal K A b c`. -/
theorem conicDualOptVal_le_conicPrimalOptVal (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicDualOptVal K A b c ≤ conicPrimalOptVal K A b c :=
  conicDualOptVal_le_iff.mpr fun _ hy ↦
    le_conicPrimalOptVal_iff.mpr fun _ hx ↦
      EReal.coe_le_coe_iff.mpr (inner_le_inner_of_feasible hx hy)

end ProgramsAndWeakDuality

/-! ### Strict feasibility, strong conic duality, and Farkas-type lemmas -/

section StrongDualityAndFarkas
variable {m n : ℕ}

/-- Primal strict feasibility of `(P)`: there exists `x₀ ∈ ℝⁿ` with `A x₀ >_K b`. -/
def IsConicPrimalStrictlyFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ x₀ : EuclideanSpace ℝ (Fin n), coneGt K (A.toEuclideanLin x₀) b

/-- Definitional equality for `ConicLinearProgram.IsConicPrimalStrictlyFeasible`. -/
lemma isConicPrimalStrictlyFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsConicPrimalStrictlyFeasible K A b =
      ∃ x₀ : EuclideanSpace ℝ (Fin n), coneGt K (A.toEuclideanLin x₀) b := rfl

@[simp, grind =] lemma isConicPrimalStrictlyFeasible_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    IsConicPrimalStrictlyFeasible K A b ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin n), coneGt K (A.toEuclideanLin x₀) b := .rfl

/-- Primal strict feasibility implies that `conicPrimalFeasible K A b` is nonempty. -/
theorem IsConicPrimalStrictlyFeasible.conicPrimalFeasible_nonempty
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (h : IsConicPrimalStrictlyFeasible K A b) :
    (conicPrimalFeasible K A b).Nonempty :=
  let ⟨x₀, hx₀⟩ := h
  ⟨x₀, coneGe_of_coneGt hx₀⟩

/-- Dual strict feasibility of `(D)`: there exists `y₀ ∈ ℝᵐ` with `Aᵀ y₀ = c` and `y₀ >_{K*} 0`. -/
def IsConicDualStrictlyFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ y₀ : EuclideanSpace ℝ (Fin m), (Aᵀ).toEuclideanLin y₀ = c ∧
    coneGt (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y₀ 0

/-- Definitional equality for `ConicLinearProgram.IsConicDualStrictlyFeasible`. -/
lemma isConicDualStrictlyFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    IsConicDualStrictlyFeasible K A c =
      (∃ y₀ : EuclideanSpace ℝ (Fin m), (Aᵀ).toEuclideanLin y₀ = c ∧
        coneGt (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y₀ 0) := rfl

@[simp, grind =] lemma isConicDualStrictlyFeasible_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} :
    IsConicDualStrictlyFeasible K A c ↔
      ∃ y₀ : EuclideanSpace ℝ (Fin m), (Aᵀ).toEuclideanLin y₀ = c ∧
        coneGt (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y₀ 0 := .rfl

/-- Dual strict feasibility implies that `conicDualFeasible K A c` is nonempty. -/
theorem IsConicDualStrictlyFeasible.conicDualFeasible_nonempty
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} (h : IsConicDualStrictlyFeasible K A c) :
    (conicDualFeasible K A c).Nonempty :=
  let ⟨y₀, hyA, hyK⟩ := h
  ⟨y₀, hyA, coneGe_of_coneGt hyK⟩

private noncomputable def dualMapCLM (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Aᵀ).toEuclideanLin.toContinuousLinearMap

private lemma dualMapCLM_adjoint_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (dualMapCLM A).adjoint z = A.toEuclideanLin z := by
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ ((Aᵀ).toEuclideanLin y) z = inner ℝ y (A.toEuclideanLin z)
  rw [real_inner_comm z ((Aᵀ).toEuclideanLin y), inner_toEuclideanLin_transpose A z y,
    real_inner_comm y (A.toEuclideanLin z)]

private lemma innerDual_primalFeasible_eq (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).primalFeasible
        (dualMapCLM A) c =
      conicDualFeasible K A c := by
  ext y
  rw [ProperCone.mem_primalFeasible_iff, mem_conicDualFeasible_iff, and_comm]
  rfl

private lemma mem_innerDual_dualFeasible_iff (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).dualFeasible
        (dualMapCLM A) (-b) ↔
      -z ∈ conicPrimalFeasible K A b := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_innerDual,
    dualMapCLM_adjoint_apply, mem_conicPrimalFeasible_iff, coneGe_iff, map_neg]
  have heq : -b - A.toEuclideanLin z = -(A.toEuclideanLin z) - b := by abel
  rw [heq]

private lemma innerDual_primalOptVal_eq_neg (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).primalOptVal
        (dualMapCLM A) c (-b) =
      -conicDualOptVal K A b c := by
  apply le_antisymm
  · rw [EReal.le_neg]
    refine conicDualOptVal_le_iff.mpr fun y hy ↦ ?_
    rw [EReal.le_neg]
    have hy' : y ∈ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).primalFeasible
        (dualMapCLM A) c := by rwa [innerDual_primalFeasible_eq]
    refine (ProperCone.primalOptVal_le_of_mem (c := -b) hy').trans_eq ?_
    rw [inner_neg_left, EReal.coe_neg]
  · rw [ProperCone.le_primalOptVal_iff, innerDual_primalFeasible_eq]
    intro y hy
    rw [inner_neg_left, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact le_conicDualOptVal_of_mem hy

private lemma innerDual_dualOptVal_eq_neg (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).dualOptVal
        (dualMapCLM A) c (-b) =
      -conicPrimalOptVal K A b c := by
  apply le_antisymm
  · refine ProperCone.dualOptVal_le_iff.mpr fun z hz ↦ ?_
    have hnz : -z ∈ conicPrimalFeasible K A b := (mem_innerDual_dualFeasible_iff K A b z).mp hz
    have hle := conicPrimalOptVal_le_of_mem (c := c) hnz
    rw [inner_neg_right, EReal.coe_neg, EReal.le_neg] at hle
    exact hle
  · rw [EReal.neg_le]
    refine le_conicPrimalOptVal_iff.mpr fun x hx ↦ ?_
    have hnx : -x ∈ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).dualFeasible
        (dualMapCLM A) (-b) := by
      rw [mem_innerDual_dualFeasible_iff, neg_neg]
      exact hx
    have hle := ProperCone.le_dualOptVal_of_mem (b := c) hnx
    rw [inner_neg_right, EReal.coe_neg, EReal.neg_le] at hle
    exact hle

/-- Strong conic duality under primal strict feasibility: if `(P)` is strictly feasible and
`⊥ < conicPrimalOptVal K A b c`, then `(D)` possesses an optimal solution and
`conicDualOptVal K A b c = conicPrimalOptVal K A b c`. -/
theorem exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    (conicDualSolutions K A b c).Nonempty ∧
      conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
  let Kstar := ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))
  have hDS : Kstar.HasDualSlater (dualMapCLM A) (-b) := by
    obtain ⟨x₀, hx₀⟩ := hP
    rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_innerDual]
    refine ⟨-x₀, ?_⟩
    rw [dualMapCLM_adjoint_apply, map_neg, sub_neg_eq_add, add_comm]
    simpa [sub_eq_add_neg] using hx₀
  have heq_neg := hDS.dualOptVal_eq_primalOptVal (b := c)
  rw [innerDual_dualOptVal_eq_neg, innerDual_primalOptVal_eq_neg, neg_inj] at heq_neg
  have hfin : Kstar.dualOptVal (dualMapCLM A) c (-b) < ⊤ := by
    rw [innerDual_dualOptVal_eq_neg, ← EReal.neg_bot]
    exact EReal.neg_lt_neg_iff.mpr hbot
  obtain ⟨y, hyOpt, hyVal⟩ := hDS.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
  have hyFeas : y ∈ conicDualFeasible K A c := by
    have hmem := hyOpt.1
    rwa [innerDual_primalFeasible_eq] at hmem
  have hyEq : (inner ℝ b y : EReal) = conicDualOptVal K A b c := by
    rw [innerDual_dualOptVal_eq_neg, inner_neg_left, EReal.coe_neg, neg_inj] at hyVal
    exact hyVal.trans heq_neg
  exact ⟨⟨y, hyFeas, hyEq⟩, heq_neg.symm⟩

/-- Strong conic duality under dual strict feasibility: if `(D)` is strictly feasible and
`conicDualOptVal K A b c < ⊤`, then `(P)` possesses an optimal solution and
`conicDualOptVal K A b c = conicPrimalOptVal K A b c`. -/
theorem exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hD : IsConicDualStrictlyFeasible K A c)
    (htop : conicDualOptVal K A b c < ⊤) :
    (conicPrimalSolutions K A b c).Nonempty ∧
      conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
  let Kstar := ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))
  have hPS : Kstar.HasPrimalSlater (dualMapCLM A) c := by
    obtain ⟨y₀, hyA, hyK⟩ := hD
    rw [ProperCone.hasPrimalSlater_iff]
    rw [coneGt_iff, sub_zero] at hyK
    exact ⟨y₀, hyK, hyA⟩
  have hfin : ⊥ < Kstar.primalOptVal (dualMapCLM A) c (-b) := by
    rw [innerDual_primalOptVal_eq_neg, ← EReal.neg_top]
    exact EReal.neg_lt_neg_iff.mpr htop
  obtain ⟨z, hzOpt, hzVal⟩ := hPS.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
  have hzDualEq : Kstar.dualOptVal (dualMapCLM A) c (-b) = (inner ℝ c z : EReal) :=
    (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hzOpt).2
  have heq : conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
    have h1 := hzDualEq.trans hzVal
    rw [innerDual_dualOptVal_eq_neg, innerDual_primalOptVal_eq_neg, neg_inj] at h1
    exact h1.symm
  have hxFeas : -z ∈ conicPrimalFeasible K A b :=
    (mem_innerDual_dualFeasible_iff K A b z).mp hzOpt.1
  have hxVal : (inner ℝ c (-z) : EReal) = conicPrimalOptVal K A b c := by
    rw [innerDual_primalOptVal_eq_neg] at hzVal
    rw [inner_neg_right, EReal.coe_neg, hzVal, neg_neg, heq]
  exact ⟨⟨-z, hxFeas, hxVal⟩, heq⟩

/-- Primal Farkas-type lemma under strict feasibility: when `∃ x₀, A x₀ >_K b`, the linear
inequality `α ≤ ⟪c, x⟫_ℝ` is a consequence of `A x ≥_K b` if and only if there exists
`y ∈ K*` satisfying `Aᵀ y = c` and `α ≤ ⟪b, y⟫_ℝ`. -/
theorem conic_farkas_primal {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hP : IsConicPrimalStrictlyFeasible K A b) :
    (∀ x : EuclideanSpace ℝ (Fin n), coneGe K (A.toEuclideanLin x) b → α ≤ inner ℝ c x) ↔
      ∃ y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))),
        (Aᵀ).toEuclideanLin y = c ∧ α ≤ inner ℝ b y := by
  refine ⟨fun hall ↦ ?_, fun ⟨y, hyK, hyA, hα⟩ x hx ↦ ?_⟩
  · have hle : (α : EReal) ≤ conicPrimalOptVal K A b c :=
      le_conicPrimalOptVal_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hall x hx)
    have hbot : ⊥ < conicPrimalOptVal K A b c := (EReal.bot_lt_coe α).trans_le hle
    obtain ⟨⟨y, hySol⟩, heq⟩ :=
      exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
    rw [mem_conicDualSolutions_iff, mem_conicDualFeasible_iff] at hySol
    refine ⟨y, hySol.1.2, hySol.1.1, EReal.coe_le_coe_iff.mp ?_⟩
    rw [hySol.2, heq]
    exact hle
  · exact hα.trans (inner_le_inner_of_feasible hx (mem_conicDualFeasible_iff.mpr ⟨hyA, hyK⟩))

/-- Dual Farkas-type lemma under strict feasibility: when `∃ y₀, Aᵀ y₀ = c ∧ y₀ >_{K*} 0`, the
linear inequality `⟪b, y⟫_ℝ ≤ α` is a consequence of `Aᵀ y = c, y ≥_{K*} 0` if and only if there
exists `x ∈ ℝⁿ` satisfying `A x ≥_K b` and `⟪c, x⟫_ℝ ≤ α`. -/
theorem conic_farkas_dual {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hD : IsConicDualStrictlyFeasible K A c) :
    (∀ y : EuclideanSpace ℝ (Fin m),
        (Aᵀ).toEuclideanLin y = c ∧
          coneGe (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) y 0 →
        inner ℝ b y ≤ α) ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        coneGe K (A.toEuclideanLin x) b ∧ inner ℝ c x ≤ α := by
  refine ⟨fun hall ↦ ?_, fun ⟨x, hx, hα⟩ y hy ↦ ?_⟩
  · have hle : conicDualOptVal K A b c ≤ (α : EReal) :=
      conicDualOptVal_le_iff.mpr fun y hy ↦ by
        rw [conicDualFeasible_def] at hy
        exact EReal.coe_le_coe_iff.mpr (hall y hy)
    have htop : conicDualOptVal K A b c < ⊤ := hle.trans_lt (EReal.coe_lt_top α)
    obtain ⟨⟨x, hxSol⟩, heq⟩ :=
      exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible hD htop
    rw [mem_conicPrimalSolutions_iff, mem_conicPrimalFeasible_iff] at hxSol
    refine ⟨x, hxSol.1, EReal.coe_le_coe_iff.mp ?_⟩
    rw [hxSol.2, ← heq]
    exact hle
  · have hyFeas : y ∈ conicDualFeasible K A c := by rwa [conicDualFeasible_def]
    exact (inner_le_inner_of_feasible hx hyFeas).trans hα

end StrongDualityAndFarkas

/-! ### Optimal value functions `φ` (`rhsValueFun`) and `ψ` (`objValueFun`) -/

section ValueFunctions
variable {m n : ℕ}

/-- The optimal value function `φ(b) = conicPrimalOptVal K A b c` of `(P)` under right-hand-side
perturbations of the constraint system. -/
noncomputable def rhsValueFun (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EReal :=
  conicPrimalOptVal K A b c

/-- Definitional equality for `ConicLinearProgram.rhsValueFun`. -/
lemma rhsValueFun_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    rhsValueFun K A c = fun b ↦ conicPrimalOptVal K A b c := rfl

@[simp, grind =] lemma rhsValueFun_apply (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    rhsValueFun K A c b = conicPrimalOptVal K A b c := rfl

private lemma combo_mem_conicPrimalFeasible {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b₁ b₂ : EuclideanSpace ℝ (Fin m)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {u v : ℝ}
    (hx₁ : x₁ ∈ conicPrimalFeasible K A b₁) (hx₂ : x₂ ∈ conicPrimalFeasible K A b₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u • x₁ + v • x₂ ∈ conicPrimalFeasible K A (u • b₁ + v • b₂) := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff] at hx₁ hx₂ ⊢
  have hlin : A.toEuclideanLin (u • x₁ + v • x₂) - (u • b₁ + v • b₂) =
      u • (A.toEuclideanLin x₁ - b₁) + v • (A.toEuclideanLin x₂ - b₂) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    abel
  rw [hlin]
  exact K.convex hx₁ hx₂ hu hv huv

/-- Convexity of `rhsValueFun K A c` on its effective domain: when `(P_{b₁})` and `(P_{b₂})` are
both feasible, `φ(u • b₁ + v • b₂) ≤ u * φ(b₁) + v * φ(b₂)` for all `u, v ≥ 0` with `u + v = 1`. -/
theorem rhsValueFun_combo_le_of_feasible_nonempty
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {b₁ b₂ : EuclideanSpace ℝ (Fin m)} {u v : ℝ}
    (hb₁ : (conicPrimalFeasible K A b₁).Nonempty)
    (hb₂ : (conicPrimalFeasible K A b₂).Nonempty)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    rhsValueFun K A c (u • b₁ + v • b₂) ≤
      (u : EReal) * rhsValueFun K A c b₁ + (v : EReal) * rhsValueFun K A c b₂ := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv
    simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [add_zero] at huv; subst huv
    simp
  have ht₁ : rhsValueFun K A c b₁ ≠ ⊤ := (conicPrimalOptVal_lt_top_of_nonempty hb₁).ne
  have ht₂ : rhsValueFun K A c b₂ ≠ ⊤ := (conicPrimalOptVal_lt_top_of_nonempty hb₂).ne
  have hbound : ∀ x₁ ∈ conicPrimalFeasible K A b₁, ∀ x₂ ∈ conicPrimalFeasible K A b₂,
      rhsValueFun K A c (u • b₁ + v • b₂) ≤
        (u : EReal) * (inner ℝ c x₁ : EReal) + (v : EReal) * (inner ℝ c x₂ : EReal) := by
    intro x₁ hx₁ x₂ hx₂
    refine (conicPrimalOptVal_le_of_mem (combo_mem_conicPrimalFeasible hx₁ hx₂ hu hv huv)).trans_eq
      ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  rcases eq_or_ne (rhsValueFun K A c b₁) ⊥ with hb₁_bot | hb₁_bot
  · obtain ⟨x₂, hx₂⟩ := hb₂
    have hlhs_bot : rhsValueFun K A c (u • b₁ + v • b₂) = ⊥ := by
      rw [EReal.eq_bot_iff_forall_lt]
      intro r
      have hlt : rhsValueFun K A c b₁ < (((r - 1 - v * inner ℝ c x₂) / u : ℝ) : EReal) := by
        rw [hb₁_bot]; exact EReal.bot_lt_coe _
      rw [rhsValueFun_apply, conicPrimalOptVal_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := hlt
      rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hu_pos] at hx₁_lt
      refine (hbound x₁ hx₁ x₂ hx₂).trans_lt ?_
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    rw [hlhs_bot, hb₁_bot, EReal.coe_mul_bot_of_pos hu_pos, EReal.bot_add]
  rcases eq_or_ne (rhsValueFun K A c b₂) ⊥ with hb₂_bot | hb₂_bot
  · obtain ⟨x₁, hx₁⟩ := hb₁
    have hlhs_bot : rhsValueFun K A c (u • b₁ + v • b₂) = ⊥ := by
      rw [EReal.eq_bot_iff_forall_lt]
      intro r
      have hlt : rhsValueFun K A c b₂ < (((r - 1 - u * inner ℝ c x₁) / v : ℝ) : EReal) := by
        rw [hb₂_bot]; exact EReal.bot_lt_coe _
      rw [rhsValueFun_apply, conicPrimalOptVal_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_lt⟩ := hlt
      rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hv_pos] at hx₂_lt
      refine (hbound x₁ hx₁ x₂ hx₂).trans_lt ?_
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    rw [hlhs_bot, hb₂_bot, EReal.coe_mul_bot_of_pos hv_pos,
      ← EReal.coe_toReal ht₁ hb₁_bot, ← EReal.coe_mul, EReal.add_bot]
  · set r₁ : ℝ := (rhsValueFun K A c b₁).toReal
    set r₂ : ℝ := (rhsValueFun K A c b₂).toReal
    have hr₁ : rhsValueFun K A c b₁ = (r₁ : EReal) := (EReal.coe_toReal ht₁ hb₁_bot).symm
    have hr₂ : rhsValueFun K A c b₂ = (r₂ : EReal) := (EReal.coe_toReal ht₂ hb₂_bot).symm
    rw [hr₁, hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hr
    set ε : ℝ := r - (u * r₁ + v * r₂)
    have hε : 0 < ε := sub_pos.mpr hr
    have hlt₁ : rhsValueFun K A c b₁ < ((r₁ + ε / (2 * u) : ℝ) : EReal) := by
      rw [hr₁, EReal.coe_lt_coe_iff]; linarith [div_pos hε (mul_pos zero_lt_two hu_pos)]
    have hlt₂ : rhsValueFun K A c b₂ < ((r₂ + ε / (2 * v) : ℝ) : EReal) := by
      rw [hr₂, EReal.coe_lt_coe_iff]; linarith [div_pos hε (mul_pos zero_lt_two hv_pos)]
    rw [rhsValueFun_apply, conicPrimalOptVal_def, sInf_lt_iff] at hlt₁ hlt₂
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := hlt₁
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_lt⟩ := hlt₂
    rw [EReal.coe_lt_coe_iff] at hx₁_lt hx₂_lt
    refine (hbound x₁ hx₁ x₂ hx₂).trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h₁ : u * inner ℝ c x₁ ≤ u * r₁ + ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hx₁_lt.le hu
      have heq : u * (r₁ + ε / (2 * u)) = u * r₁ + ε / 2 := by
        have hu_ne : u ≠ 0 := hu_pos.ne'
        field_simp
      linarith
    have h₂ : v * inner ℝ c x₂ ≤ v * r₂ + ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hx₂_lt.le hv
      have heq : v * (r₂ + ε / (2 * v)) = v * r₂ + ε / 2 := by
        have hv_ne : v ≠ 0 := hv_pos.ne'
        field_simp
      linarith
    dsimp [ε] at h₁ h₂
    linarith

/-- Convexity inequality for `rhsValueFun K A c` whenever `φ(b₁) ≠ ⊥` and `φ(b₂) ≠ ⊥`:
`φ(u • b₁ + v • b₂) ≤ u * φ(b₁) + v * φ(b₂)` for all `u, v ≥ 0` with `u + v = 1`. -/
theorem rhsValueFun_combo_le {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : EuclideanSpace ℝ (Fin m)} {u v : ℝ}
    (hb₁ : rhsValueFun K A c b₁ ≠ ⊥) (hb₂ : rhsValueFun K A c b₂ ≠ ⊥)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    rhsValueFun K A c (u • b₁ + v • b₂) ≤
      (u : EReal) * rhsValueFun K A c b₁ + (v : EReal) * rhsValueFun K A c b₂ := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv
    simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [add_zero] at huv; subst huv
    simp
  have hv_ne_bot : (v : EReal) * rhsValueFun K A c b₂ ≠ ⊥ := by
    rcases eq_or_ne (rhsValueFun K A c b₂) ⊤ with ht₂ | ht₂
    · rw [ht₂, EReal.coe_mul_top_of_pos hv_pos]; exact top_ne_bot
    · rw [← EReal.coe_toReal ht₂ hb₂, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hu_ne_bot : (u : EReal) * rhsValueFun K A c b₁ ≠ ⊥ := by
    rcases eq_or_ne (rhsValueFun K A c b₁) ⊤ with ht₁ | ht₁
    · rw [ht₁, EReal.coe_mul_top_of_pos hu_pos]; exact top_ne_bot
    · rw [← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  rcases eq_or_ne (rhsValueFun K A c b₁) ⊤ with ht₁ | ht₁
  · rw [ht₁, EReal.coe_mul_top_of_pos hu_pos, EReal.top_add_of_ne_bot hv_ne_bot]
    exact le_top
  rcases eq_or_ne (rhsValueFun K A c b₂) ⊤ with ht₂ | ht₂
  · rw [ht₂, EReal.coe_mul_top_of_pos hv_pos, add_comm ((u : EReal) * rhsValueFun K A c b₁) ⊤,
      EReal.top_add_of_ne_bot hu_ne_bot]
    exact le_top
  · have hne₁ : (conicPrimalFeasible K A b₁).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact ht₁ (conicPrimalOptVal_eq_top_of_empty hempty)
    have hne₂ : (conicPrimalFeasible K A b₂).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact ht₂ (conicPrimalOptVal_eq_top_of_empty hempty)
    exact rhsValueFun_combo_le_of_feasible_nonempty hne₁ hne₂ hu hv huv

/-- Under primal strict feasibility at `b` and `⊥ < conicPrimalOptVal K A b c`, the right-hand-side
optimal value function `rhsValueFun K A c` is a proper extended-real convex function. -/
theorem isProperERealConvex_rhsValueFun {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    IsProperERealConvex (rhsValueFun K A c) := by
  obtain ⟨⟨y, hySol⟩, -⟩ :=
    exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  have hD : (conicDualFeasible K A c).Nonempty := ⟨y, hySol.1⟩
  have hne_bot : ∀ b', rhsValueFun K A c b' ≠ ⊥ := fun b' ↦
    ((bot_lt_conicDualOptVal_of_nonempty hD).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b' c)).ne'
  refine ⟨hne_bot, ⟨b, (conicPrimalOptVal_lt_top_of_nonempty hP.conicPrimalFeasible_nonempty).ne⟩,
    fun b₁ b₂ u v hu hv huv ↦ rhsValueFun_combo_le (hne_bot b₁) (hne_bot b₂) hu hv huv⟩

/-- The optimal value function `ψ(c) = conicPrimalOptVal K A b c` of `(P)` under linear
perturbations of the objective function. -/
noncomputable def objValueFun (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) : EReal :=
  conicPrimalOptVal K A b c

/-- Definitional equality for `ConicLinearProgram.objValueFun`. -/
lemma objValueFun_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    objValueFun K A b = fun c ↦ conicPrimalOptVal K A b c := rfl

@[simp, grind =] lemma objValueFun_apply (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    objValueFun K A b c = conicPrimalOptVal K A b c := rfl

/-- Concavity inequality for `objValueFun K A b`: for any `c₁, c₂` and `u, v ≥ 0`,
`u * ψ(c₁) + v * ψ(c₂) ≤ ψ(u • c₁ + v • c₂)`. -/
theorem le_objValueFun_combo (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u : EReal) * objValueFun K A b c₁ + (v : EReal) * objValueFun K A b c₂ ≤
      objValueFun K A b (u • c₁ + v • c₂) := by
  rw [objValueFun_apply, objValueFun_apply, objValueFun_apply]
  refine le_conicPrimalOptVal_iff.mpr fun x hx ↦ ?_
  have h₁ : (u : EReal) * conicPrimalOptVal K A b c₁ ≤ (u : EReal) * (inner ℝ c₁ x : EReal) :=
    mul_le_mul_of_nonneg_left (conicPrimalOptVal_le_of_mem hx) (EReal.coe_nonneg.mpr hu)
  have h₂ : (v : EReal) * conicPrimalOptVal K A b c₂ ≤ (v : EReal) * (inner ℝ c₂ x : EReal) :=
    mul_le_mul_of_nonneg_left (conicPrimalOptVal_le_of_mem hx) (EReal.coe_nonneg.mpr hv)
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]

private lemma ereal_coe_mul_neg (a : ℝ) (z : EReal) :
    (a : EReal) * (-z) = -((a : EReal) * z) := by
  induction z with
  | bot =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [EReal.neg_bot, EReal.coe_mul_top_of_neg ha, EReal.coe_mul_bot_of_neg ha, EReal.neg_top]
    · simp
    · rw [EReal.neg_bot, EReal.coe_mul_top_of_pos ha, EReal.coe_mul_bot_of_pos ha, EReal.neg_bot]
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_neg, mul_neg]
  | top =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [EReal.neg_top, EReal.coe_mul_bot_of_neg ha, EReal.coe_mul_top_of_neg ha, EReal.neg_bot]
    · simp
    · rw [EReal.neg_top, EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha, EReal.neg_top]

/-- When `(P)` is feasible and `conicPrimalOptVal K A b c ≠ ⊥` at some `c`, the negated objective
optimal value function `c' ↦ -objValueFun K A b c'` is a proper extended-real convex function. -/
theorem isProperERealConvex_neg_objValueFun {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : (conicPrimalFeasible K A b).Nonempty)
    (hbot : conicPrimalOptVal K A b c ≠ ⊥) :
    IsProperERealConvex (fun c' ↦ -objValueFun K A b c') := by
  have hne_top : ∀ c', objValueFun K A b c' ≠ ⊤ := fun c' ↦
    (conicPrimalOptVal_lt_top_of_nonempty hP).ne
  refine ⟨fun c' ↦ ?_, ⟨c, ?_⟩, fun c₁ c₂ u v hu hv _ ↦ ?_⟩
  · rw [ne_eq, EReal.neg_eq_bot_iff]
    exact hne_top c'
  · rw [ne_eq, EReal.neg_eq_top_iff]
    exact hbot
  · have hconc := EReal.neg_le_neg_iff.mpr (le_objValueFun_combo K A b c₁ c₂ hu hv)
    have hu_top : (u : EReal) * objValueFun K A b c₁ ≠ ⊤ := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp
      · rcases eq_or_ne (objValueFun K A b c₁) ⊥ with hb₁ | hb₁
        · rw [hb₁, EReal.coe_mul_bot_of_pos hu_pos]; exact bot_ne_top
        · rw [← EReal.coe_toReal (hne_top c₁) hb₁, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    have hv_top : (v : EReal) * objValueFun K A b c₂ ≠ ⊤ := by
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · simp
      · rcases eq_or_ne (objValueFun K A b c₂) ⊥ with hb₂ | hb₂
        · rw [hb₂, EReal.coe_mul_bot_of_pos hv_pos]; exact bot_ne_top
        · rw [← EReal.coe_toReal (hne_top c₂) hb₂, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    rw [EReal.neg_add (.inr hv_top) (.inl hu_top), sub_eq_add_neg,
      ← ereal_coe_mul_neg, ← ereal_coe_mul_neg] at hconc
    exact hconc

end ValueFunctions

/-! ### Polyhedral proper cones and dual cone representation -/

section PolyhedralCones
variable {m : ℕ}

/-- A proper cone `K` in `EuclideanSpace ℝ (Fin m)` is *polyhedral* if there exist `k : ℕ` and a
matrix `B : Matrix (Fin k) (Fin m) ℝ` such that `K = {y ∈ ℝᵐ | B y ≥_{ℝᵏ_+} 0}`. -/
def IsPolyhedralProperCone (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ (k : ℕ) (B : Matrix (Fin k) (Fin m) ℝ),
    (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i}

/-- Definitional equality for `ConicLinearProgram.IsPolyhedralProperCone`. -/
lemma isPolyhedralProperCone_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) :
    IsPolyhedralProperCone K =
      (∃ (k : ℕ) (B : Matrix (Fin k) (Fin m) ℝ),
        (K : Set (EuclideanSpace ℝ (Fin m))) =
          {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i}) := rfl

@[simp, grind =] lemma isPolyhedralProperCone_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} :
    IsPolyhedralProperCone K ↔
      ∃ (k : ℕ) (B : Matrix (Fin k) (Fin m) ℝ),
        (K : Set (EuclideanSpace ℝ (Fin m))) =
          {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i} := .rfl

private lemma sum_ofLp_smul_single {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, u.ofLp i • EuclideanSpace.single i (1 : ℝ) = u := by
  ext i
  simp [Pi.single_apply]

private lemma innerDual_eq_fgSpan_of_matrix_rep {k : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i}) :
    ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) =
      ProperCone.fgSpan
        (fun i : Fin k ↦ (Bᵀ).toEuclideanLin (EuclideanSpace.single i (1 : ℝ))) := by
  let g : Fin k → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ (Bᵀ).toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
  have hdual : ProperCone.innerDual (ProperCone.fgSpan g : Set (EuclideanSpace ℝ (Fin m))) = K := by
    apply SetLike.ext'
    ext y
    simp only [SetLike.mem_coe, ProperCone.mem_innerDual_fgSpan_iff, hK, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hinner : ⟪g i, y⟫_ℝ = (B.toEuclideanLin y).ofLp i := by
      dsimp [g]
      rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      rfl
    rw [hinner]
  rw [← hdual, ProperCone.innerDual_innerDual]

/-- Dual cone representation of a polyhedrally presented proper cone: if
`K = {y ∈ ℝᵐ | ∀ i : Fin k, 0 ≤ (B y)_i}`, then the positive dual cone `K*` equals the image
`Bᵀ(ℝᵏ_+)` of the nonnegative orthant under `Bᵀ`. -/
theorem innerDual_eq_image_transpose_nonneg {k : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i}) :
    (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m))) =
      (Bᵀ).toEuclideanLin ''
        (ProperCone.nonnegOrthant (Fin k) : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [innerDual_eq_fgSpan_of_matrix_rep hK]
  ext z
  simp only [SetLike.mem_coe, ProperCone.mem_fgSpan_iff, Set.mem_image,
    ProperCone.mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨WithLp.toLp 2 lam, hlam, ?_⟩
    simp_rw [← map_smul, ← map_sum]
    exact congrArg (Bᵀ).toEuclideanLin (sum_ofLp_smul_single (WithLp.toLp 2 lam)).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i ↦ u.ofLp i, hu, ?_⟩
    simp_rw [← map_smul, ← map_sum]
    exact congrArg (Bᵀ).toEuclideanLin (sum_ofLp_smul_single u)

/-- Minkowski–Weyl equivalence for proper cones in `EuclideanSpace ℝ (Fin m)`: `K` is polyhedral
if and only if its underlying pointed cone `K.toPointedCone` is finitely generated. -/
theorem isPolyhedralProperCone_iff_fg {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} :
    IsPolyhedralProperCone K ↔ K.toPointedCone.FG := by
  classical
  rw [PointedCone.fg_iff_dualFG]
  constructor
  · rintro ⟨k, B, hK⟩
    let φ : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin m)) :=
      fun i ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin k ↦ ℝ) i).toLinearMap.comp
        B.toEuclideanLin
    refine ⟨Finset.univ.image φ, ?_⟩
    ext y
    simp only [PointedCone.mem_dual, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      LinearMap.id_apply, forall_exists_index, forall_apply_eq_imp_iff,
      ProperCone.mem_toPointedCone]
    change (∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i) ↔
      y ∈ (K : Set (EuclideanSpace ℝ (Fin m)))
    rw [hK]
    rfl
  · rintro ⟨s, hs⟩
    let e : Fin s.card ≃ s := s.equivFin.symm
    let v : Fin s.card → EuclideanSpace ℝ (Fin m) := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (e i).1.toContinuousLinearMap
    let B : Matrix (Fin s.card) (Fin m) ℝ := Matrix.of fun i j ↦ (v i).ofLp j
    have hBy : ∀ (y : EuclideanSpace ℝ (Fin m)) (i : Fin s.card),
        (B.toEuclideanLin y).ofLp i = (e i).1 y := by
      intro y i
      have hlhs : (B.toEuclideanLin y).ofLp i = inner ℝ (v i) y := by
        change (B *ᵥ y.ofLp) i = inner ℝ (v i) y
        simp [B, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
      have hrhs : inner ℝ (v i) y = (e i).1 y := by
        change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (v i)) y = (e i).1 y
        simp [v]
      exact hlhs.trans hrhs
    refine ⟨s.card, B, ?_⟩
    ext y
    change y ∈ K.toPointedCone ↔ ∀ i : Fin s.card, 0 ≤ (B.toEuclideanLin y).ofLp i
    rw [← hs, PointedCone.mem_dual]
    simp only [Finset.mem_coe, LinearMap.id_apply, hBy]
    exact ⟨fun hy i ↦ hy (e i).2, fun hy f hf ↦ by simpa using hy (e.symm ⟨f, hf⟩)⟩

/-- A proper cone `K` in `EuclideanSpace ℝ (Fin m)` has polyhedral inner dual if and only if `K`
itself is polyhedral. -/
theorem isPolyhedralProperCone_innerDual_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} :
    IsPolyhedralProperCone (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) ↔
      IsPolyhedralProperCone K := by
  have haux : ∀ C : ProperCone ℝ (EuclideanSpace ℝ (Fin m)),
      IsPolyhedralProperCone C →
        IsPolyhedralProperCone (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m)))) := by
    rintro C ⟨k, B, hC⟩
    rw [innerDual_eq_fgSpan_of_matrix_rep hC, isPolyhedralProperCone_iff_fg]
    let g : Fin k → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ (Bᵀ).toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
    have hcoe : (ProperCone.fgSpan g).toPointedCone = PointedCone.hull ℝ (Set.range g) := by
      ext z
      simp [ProperCone.fgSpan_def]
    rw [hcoe]
    exact Submodule.fg_span (Set.finite_range g)
  refine ⟨fun h ↦ ?_, haux K⟩
  have h' := haux (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) h
  rwa [ProperCone.innerDual_innerDual] at h'

/-- The nonnegative orthant `ProperCone.nonnegOrthant (Fin m)` is a polyhedral proper cone. -/
theorem isPolyhedralProperCone_nonnegOrthant (m : ℕ) :
    IsPolyhedralProperCone (ProperCone.nonnegOrthant (Fin m)) := by
  refine ⟨m, (1 : Matrix (Fin m) (Fin m) ℝ), ?_⟩
  ext y
  simp [ProperCone.mem_nonnegOrthant_iff]

end PolyhedralCones

end Papers.arxiv_2012_09330.ConicLinearProgram
