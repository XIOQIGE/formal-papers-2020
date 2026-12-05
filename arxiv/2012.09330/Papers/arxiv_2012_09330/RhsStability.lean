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

public import Papers.arxiv_2012_09330.Preliminaries

import Mathlib.Analysis.Convex.Continuous

/-!
# Local Lipschitz Continuity and Differentiability of the Right-Hand-Side Optimal Value Function

This module formalizes the convex-analytic multifunction tools from Section 2, the local Lipschitz
continuity of the right-hand-side optimal value function `φ` (`ConicLinearProgram.rhsValueFun`)
from Section 3, and the dual-solution compactness, primal unboundedness counterexample,
directional derivative formula, and subdifferential formula from Section 4 of `arXiv:2012.09330v1`:

1. **Normal cones, multifunctions, and convex coderivatives** (Section 2, lines 92–98):
   the convex normal cone `ConicLinearProgram.convexSetNormalCone`, multifunction domain
   `ConicLinearProgram.multifunctionDom`, $L^2$-product graph
   `ConicLinearProgram.multifunctionGraph`, convex multifunctions
   `ConicLinearProgram.IsConvexMultifunction`, and the coderivative
   `ConicLinearProgram.convexCoderivative`.
2. **One-dimensional Rockafellar directional-derivative/subdifferential duality**:
   for a proper extended-real convex function `g : ℝ → EReal` finite on a symmetric neighborhood
   of `0`, `ConicLinearProgram.erealDirDeriv_one_mem_and_isGreatest_subdifferential` and
   `ConicLinearProgram.erealDirDeriv_one_eq_sSup_subdifferential` show that `g'(0; 1)` is finite
   and equals `max ∂g(0)`.
3. **Local Lipschitz continuity of `φ`** (Theorem 3.1):
   `ConicLinearProgram.exists_closedBall_finite_and_lipschitzOnWith_rhsValueFun` shows that under
   primal strict feasibility and `v(P) > -∞`, `rhsValueFun K A c` is finite and Lipschitz on a
   closed ball around `b`.
4. **Compactness of perturbed dual solution sets and primal counterexample** (Proposition 4.1,
and Example 4.2):
   `ConicLinearProgram.nonempty_and_isCompact_conicDualSolutions` and
   `ConicLinearProgram.exists_ball_nonempty_and_isCompact_conicDualSolutions`, contrasted with the
   planar primal-unboundedness witness `ConicLinearProgram.unboundedPrimalExampleMatrix`.
5. **Directional derivative and subdifferential of `φ`** (Theorem 4.3, and Proposition 4.4):
   coderivative representation via conic Farkas duality on `Fin (n + 1)`, the max-formula
   `φ'(b; d) = max_{y ∈ 𝒮(D)} ⟪y, d⟫_ℝ`, and `∂φ(b) = 𝒮(D)`.

## Main declarations

- `ConicLinearProgram.convexSetNormalCone`, `ConicLinearProgram.multifunctionDom`,
  `ConicLinearProgram.multifunctionGraph`, `ConicLinearProgram.IsConvexMultifunction`,
  `ConicLinearProgram.convexCoderivative`, `ConicLinearProgram.mem_convexCoderivative_iff_forall`.
- `ConicLinearProgram.erealDirDeriv_one_mem_and_isGreatest_subdifferential`,
  `ConicLinearProgram.erealDirDeriv_one_eq_sSup_subdifferential`.
- `ConicLinearProgram.exists_closedBall_finite_and_lipschitzOnWith_rhsValueFun`.
- `ConicLinearProgram.nonempty_and_isCompact_conicDualSolutions`,
  `ConicLinearProgram.exists_ball_nonempty_and_isCompact_conicDualSolutions`.
- `ConicLinearProgram.unboundedPrimalExampleMatrix`,
  `ConicLinearProgram.unboundedPrimalExampleRhs`,
  `ConicLinearProgram.unboundedPrimalExampleObj`,
  `ConicLinearProgram.isConicDualStrictlyFeasible_unboundedPrimalExample`,
  `ConicLinearProgram.conicPrimalOptVal_unboundedPrimalExample`,
  `ConicLinearProgram.conicDualOptVal_unboundedPrimalExample`,
  `ConicLinearProgram.conicPrimalSolutions_unboundedPrimalExample`,
  `ConicLinearProgram.not_isBounded_conicPrimalSolutions_unboundedPrimalExample`,
  `ConicLinearProgram.not_isCompact_conicPrimalSolutions_unboundedPrimalExample`.
- `ConicLinearProgram.rhsRayFeasible`,
  `ConicLinearProgram.isConvexMultifunction_rhsRayFeasible`,
  `ConicLinearProgram.subdifferential_rhsValueFun_ray_eq_convexCoderivative`,
  `ConicLinearProgram.convexCoderivative_rhsRayFeasible_eq_image_conicDualSolutions`,
  `ConicLinearProgram.subdifferential_rhsValueFun_ray_eq_image_conicDualSolutions`,
  `ConicLinearProgram.isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun`,
  `ConicLinearProgram.exists_mem_conicDualSolutions_hasERealDirDerivAt_rhsValueFun`,
  `ConicLinearProgram.erealDirDeriv_rhsValueFun_eq_sSup`.
- `ConicLinearProgram.subdifferential_rhsValueFun_eq_conicDualSolutions`.

## Source correspondence

In `LuanKimYen_201215.tex`:
- Section 2, line 92 (convex normal cone `N(x̄; C)`):
  `ConicLinearProgram.convexSetNormalCone`, `ConicLinearProgram.convexSetNormalCone_def`,
  `ConicLinearProgram.mem_convexSetNormalCone_iff`.
- Section 2, lines 95–98 (multifunction domain, graph, convexity, and coderivative `D*F`):
  `ConicLinearProgram.multifunctionDom`, `ConicLinearProgram.multifunctionDom_def`,
  `ConicLinearProgram.mem_multifunctionDom_iff`, `ConicLinearProgram.multifunctionGraph`,
  `ConicLinearProgram.multifunctionGraph_def`, `ConicLinearProgram.mem_multifunctionGraph_iff`,
  `ConicLinearProgram.IsConvexMultifunction`, `ConicLinearProgram.isConvexMultifunction_def`,
  `ConicLinearProgram.isConvexMultifunction_iff`, `ConicLinearProgram.convexCoderivative`,
  `ConicLinearProgram.convexCoderivative_def`, `ConicLinearProgram.mem_convexCoderivative_iff`,
  `ConicLinearProgram.mem_convexCoderivative_iff_forall`.
- Section 4, lines 300–303 (`\label{three_equalities}`, 1D Rockafellar Theorem 23.4 step):
  `ConicLinearProgram.erealDirDeriv_one_mem_and_isGreatest_subdifferential`,
  `ConicLinearProgram.erealDirDeriv_one_eq_sSup_subdifferential`.
- Theorem 3.1, `\label{Lipschitz_continuity}` (lines 163–186):
  `ConicLinearProgram.exists_closedBall_finite_and_lipschitzOnWith_rhsValueFun`.
- Proposition 4.1, `\label{compact_solution}` (lines 193–216):
  `ConicLinearProgram.nonempty_and_isCompact_conicDualSolutions`,
  `ConicLinearProgram.exists_ball_nonempty_and_isCompact_conicDualSolutions`.
- Example 4.2 (lines 220–225):
  `ConicLinearProgram.unboundedPrimalExampleMatrix`,
  `ConicLinearProgram.unboundedPrimalExampleMatrix_def`,
  `ConicLinearProgram.unboundedPrimalExampleRhs`,
  `ConicLinearProgram.unboundedPrimalExampleRhs_def`,
  `ConicLinearProgram.unboundedPrimalExampleObj`,
  `ConicLinearProgram.unboundedPrimalExampleObj_def`,
  `ConicLinearProgram.isConicDualStrictlyFeasible_unboundedPrimalExample`,
  `ConicLinearProgram.conicPrimalOptVal_unboundedPrimalExample`,
  `ConicLinearProgram.conicDualOptVal_unboundedPrimalExample`,
  `ConicLinearProgram.conicPrimalSolutions_unboundedPrimalExample`,
  `ConicLinearProgram.not_isBounded_conicPrimalSolutions_unboundedPrimalExample`,
  `ConicLinearProgram.not_isCompact_conicPrimalSolutions_unboundedPrimalExample`.
- Theorem 4.3,
  `\label{co_diff_G1}` (lines 229–304):
  `ConicLinearProgram.rhsRayFeasible`, `ConicLinearProgram.rhsRayFeasible_def`,
  `ConicLinearProgram.rhsRayFeasible_apply`,
  `ConicLinearProgram.isConvexMultifunction_rhsRayFeasible`,
  `ConicLinearProgram.subdifferential_rhsValueFun_ray_eq_convexCoderivative`,
  `ConicLinearProgram.convexCoderivative_rhsRayFeasible_eq_image_conicDualSolutions`,
  `ConicLinearProgram.subdifferential_rhsValueFun_ray_eq_image_conicDualSolutions`,
  `ConicLinearProgram.isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun`,
  `ConicLinearProgram.exists_mem_conicDualSolutions_hasERealDirDerivAt_rhsValueFun`,
  `ConicLinearProgram.erealDirDeriv_rhsValueFun_eq_sSup`.
- Proposition 4.4, `\label{subdifferential}` (lines 307–322):
  `ConicLinearProgram.subdifferential_rhsValueFun_eq_conicDualSolutions`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_09330.ConicLinearProgram

/-! ### Normal cones, multifunctions, and convex coderivatives -/

section NormalCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal cone `N(x₀; C) = {p ∈ E | x₀ ∈ C ∧ ∀ x ∈ C, ⟪p, x - x₀⟫_ℝ ≤ 0}` to a subset
`C` of a real inner product space `E` at `x₀` (empty when `x₀ ∉ C`). -/
def convexSetNormalCone (C : Set E) (x₀ : E) : Set E :=
  {p | x₀ ∈ C ∧ ∀ x ∈ C, inner ℝ p (x - x₀) ≤ 0}

/-- Definitional equality for `ConicLinearProgram.convexSetNormalCone`. -/
lemma convexSetNormalCone_def (C : Set E) (x₀ : E) :
    convexSetNormalCone C x₀ = {p | x₀ ∈ C ∧ ∀ x ∈ C, inner ℝ p (x - x₀) ≤ 0} := rfl

/-- Membership characterization for `ConicLinearProgram.convexSetNormalCone`. -/
@[simp, grind =] lemma mem_convexSetNormalCone_iff {C : Set E} {x₀ p : E} :
    p ∈ convexSetNormalCone C x₀ ↔ x₀ ∈ C ∧ ∀ x ∈ C, inner ℝ p (x - x₀) ≤ 0 := .rfl

end NormalCone

section MultifunctionBasic
variable {E G : Type*}

/-- The effective domain `dom F = {x ∈ E | (F x).Nonempty}` of a set-valued map `F : E → Set G`. -/
def multifunctionDom (F : E → Set G) : Set E :=
  {x | (F x).Nonempty}

/-- Definitional equality for `ConicLinearProgram.multifunctionDom`. -/
lemma multifunctionDom_def (F : E → Set G) :
    multifunctionDom F = {x | (F x).Nonempty} := rfl

/-- Membership characterization for `ConicLinearProgram.multifunctionDom`. -/
@[simp, grind =] lemma mem_multifunctionDom_iff {F : E → Set G} {x : E} :
    x ∈ multifunctionDom F ↔ (F x).Nonempty := .rfl

/-- The graph `gph F = {(x, y) ∈ E ×₂ G | y ∈ F x}` of a multifunction `F : E → Set G` inside
the $L^2$ product space `WithLp 2 (E × G)`. -/
def multifunctionGraph (F : E → Set G) : Set (WithLp 2 (E × G)) :=
  {z | z.snd ∈ F z.fst}

/-- Definitional equality for `ConicLinearProgram.multifunctionGraph`. -/
lemma multifunctionGraph_def (F : E → Set G) :
    multifunctionGraph F = {z | z.snd ∈ F z.fst} := rfl

/-- Membership characterization for `ConicLinearProgram.multifunctionGraph`. -/
@[simp, grind =] lemma mem_multifunctionGraph_iff {F : E → Set G} {z : WithLp 2 (E × G)} :
    z ∈ multifunctionGraph F ↔ z.snd ∈ F z.fst := .rfl

end MultifunctionBasic

section Coderivative
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A multifunction `F : E → Set G` between real inner product spaces is a *convex multifunction*
if its graph `multifunctionGraph F` is a convex subset of `WithLp 2 (E × G)`. -/
def IsConvexMultifunction (F : E → Set G) : Prop :=
  Convex ℝ (multifunctionGraph F)

/-- Definitional equality for `ConicLinearProgram.IsConvexMultifunction`. -/
lemma isConvexMultifunction_def (F : E → Set G) :
    IsConvexMultifunction F = Convex ℝ (multifunctionGraph F) := rfl

/-- Unfolding equivalence for `ConicLinearProgram.IsConvexMultifunction`. -/
@[simp, grind =] lemma isConvexMultifunction_iff {F : E → Set G} :
    IsConvexMultifunction F ↔ Convex ℝ (multifunctionGraph F) := .rfl

/-- The coderivative `D*F(x₀, y₀)(v) = {u ∈ E | (u, -v) ∈ N((x₀, y₀); gph F)}` of a
multifunction `F : E → Set G` between real inner product spaces at `(x₀, y₀)` in direction `v`. -/
def convexCoderivative (F : E → Set G) (x₀ : E) (y₀ v : G) : Set E :=
  {u | WithLp.toLp 2 (u, -v) ∈
    convexSetNormalCone (multifunctionGraph F) (WithLp.toLp 2 (x₀, y₀))}

/-- Definitional equality for `ConicLinearProgram.convexCoderivative`. -/
lemma convexCoderivative_def (F : E → Set G) (x₀ : E) (y₀ v : G) :
    convexCoderivative F x₀ y₀ v =
      {u | WithLp.toLp 2 (u, -v) ∈
        convexSetNormalCone (multifunctionGraph F) (WithLp.toLp 2 (x₀, y₀))} := rfl

/-- Membership characterization for `ConicLinearProgram.convexCoderivative` in terms of
`convexSetNormalCone`. -/
@[simp, grind =] lemma mem_convexCoderivative_iff {F : E → Set G} {x₀ u : E} {y₀ v : G} :
    u ∈ convexCoderivative F x₀ y₀ v ↔
      WithLp.toLp 2 (u, -v) ∈
        convexSetNormalCone (multifunctionGraph F) (WithLp.toLp 2 (x₀, y₀)) := .rfl

/-- Explicit inner-product characterization of `ConicLinearProgram.convexCoderivative`:
`u ∈ convexCoderivative F x₀ y₀ v` if and only if `y₀ ∈ F x₀` and
`⟪u, x - x₀⟫_ℝ - ⟪v, y - y₀⟫_ℝ ≤ 0` for all `x : E` and `y ∈ F x`. -/
theorem mem_convexCoderivative_iff_forall {F : E → Set G} {x₀ u : E} {y₀ v : G} :
    u ∈ convexCoderivative F x₀ y₀ v ↔
      y₀ ∈ F x₀ ∧ ∀ x : E, ∀ y ∈ F x, inner ℝ u (x - x₀) - inner ℝ v (y - y₀) ≤ 0 := by
  rw [mem_convexCoderivative_iff, mem_convexSetNormalCone_iff, mem_multifunctionGraph_iff,
    WithLp.toLp_fst, WithLp.toLp_snd]
  refine and_congr_right' ⟨fun h x y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz : WithLp.toLp 2 (x, y) ∈ multifunctionGraph F := by
      rw [mem_multifunctionGraph_iff, WithLp.toLp_fst, WithLp.toLp_snd]
      exact hy
    have hle := h (WithLp.toLp 2 (x, y)) hz
    rw [WithLp.prod_inner_apply] at hle
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_neg_left,
      ← sub_eq_add_neg] using hle
  · rw [mem_multifunctionGraph_iff] at hz
    have hle := h z.ofLp.1 z.ofLp.2 hz
    rw [WithLp.prod_inner_apply]
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_neg_left,
      ← sub_eq_add_neg] using hle

end Coderivative

/-! ### One-dimensional Rockafellar Theorem 23.4 helper -/

section Rockafellar1D

private lemma ereal_sub_coe_div_coe {z : EReal} {r t : ℝ} (hz_bot : z ≠ ⊥) (hz_top : z ≠ ⊤) :
    (z - (r : EReal)) / (t : EReal) = (((z.toReal - r) / t : ℝ) : EReal) := by
  have hz : z = (z.toReal : EReal) := (EReal.coe_toReal hz_top hz_bot).symm
  conv_lhs => rw [hz]
  rw [div_eq_mul_inv, ← EReal.coe_sub, ← EReal.coe_inv, ← EReal.coe_mul, ← div_eq_mul_inv]

private lemma chord_quotient_le_of_isProperERealConvex {g : ℝ → EReal}
    (hg : IsProperERealConvex g) (h0 : g 0 ≠ ⊤) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hkv : g (-v) ≠ ⊤) :
    (((g 0).toReal - (g (-v)).toReal) / v : ℝ) ≤
      (g (0 + u • (1 : ℝ)) - g 0) / (u : EReal) := by
  obtain ⟨hg_bot, -, hg_conv⟩ := isProperERealConvex_iff.mp hg
  set r₀ : ℝ := (g 0).toReal
  have hr₀ : g 0 = (r₀ : EReal) := (EReal.coe_toReal h0 (hg_bot 0)).symm
  have hu1 : (0 : ℝ) + u • (1 : ℝ) = u := by simp
  rw [hu1]
  rcases eq_or_ne (g u) ⊤ with hgu | hgu
  · have htop : (⊤ : EReal) / (u : EReal) = ⊤ := by
      rw [div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_coe_of_pos (inv_pos.mpr hu)]
    rw [hgu, hr₀, EReal.top_sub_coe, htop]
    exact le_top
  · set su : ℝ := (g u).toReal
    set sv : ℝ := (g (-v)).toReal
    have hsu : g u = (su : EReal) := (EReal.coe_toReal hgu (hg_bot u)).symm
    have hsv : g (-v) = (sv : EReal) := (EReal.coe_toReal hkv (hg_bot (-v))).symm
    have huv_pos : 0 < u + v := add_pos hu hv
    let a : ℝ := v / (u + v)
    let b : ℝ := u / (u + v)
    have ha : 0 ≤ a := div_nonneg hv.le huv_pos.le
    have hb : 0 ≤ b := div_nonneg hu.le huv_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, add_comm v u, div_self huv_pos.ne']
    have hzero : a • u + b • (-v) = 0 := by
      change a * u + b * (-v) = 0
      dsimp [a, b]
      field_simp [huv_pos.ne']
      ring
    have hle := hg_conv u (-v) a b ha hb hab
    rw [hzero, hr₀, hsu, hsv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hmul : (u + v) * r₀ ≤ v * su + u * sv := by
      have h1 := mul_le_mul_of_nonneg_left hle huv_pos.le
      have h2 : (u + v) * (a * su + b * sv) = v * su + u * sv := by
        dsimp [a, b]
        field_simp [huv_pos.ne']
      linarith
    have hreal : (r₀ - sv) / v ≤ (su - r₀) / u := by
      rw [div_le_div_iff₀ hv hu]
      linarith
    rw [hr₀, ereal_sub_coe_div_coe (hg_bot u) hgu]
    exact EReal.coe_le_coe_iff.mpr hreal

/-- One-dimensional Rockafellar Theorem 23.4: for a proper extended-real convex function
`g : ℝ → EReal` with `g 0 ≠ ⊤` and `g τ ≠ ⊤`, `g (-τ) ≠ ⊤` for some `τ > 0`, the right-hand
directional derivative `erealDirDeriv g 0 1` is finite (`≠ ⊥` and `≠ ⊤`), its real value belongs
to `TauCeti.subdifferential (innerₗ ℝ) g 0`, and it is the greatest element of that
subdifferential. -/
theorem erealDirDeriv_one_mem_and_isGreatest_subdifferential {g : ℝ → EReal}
    (hg : IsProperERealConvex g) (h0 : g 0 ≠ ⊤)
    (hdom : ∃ τ > 0, g τ ≠ ⊤ ∧ g (-τ) ≠ ⊤) :
    erealDirDeriv g 0 1 ≠ ⊥ ∧ erealDirDeriv g 0 1 ≠ ⊤ ∧
      IsGreatest (TauCeti.subdifferential (innerₗ ℝ) g 0) (erealDirDeriv g 0 1).toReal := by
  obtain ⟨hg_bot, -, -⟩ := isProperERealConvex_iff.mp hg
  obtain ⟨τ, hτ_pos, hτ_top, hmτ_top⟩ := hdom
  set r₀ : ℝ := (g 0).toReal
  have hr₀ : g 0 = (r₀ : EReal) := (EReal.coe_toReal h0 (hg_bot 0)).symm
  have hsInf := erealDirDeriv_eq_sInf_of_isProperERealConvex hg h0 1
  have hne_bot : erealDirDeriv g 0 1 ≠ ⊥ := by
    have hlow : ((((g 0).toReal - (g (-τ)).toReal) / τ : ℝ) : EReal) ≤ erealDirDeriv g 0 1 := by
      rw [hsInf, le_sInf_iff, Set.forall_mem_image]
      intro u hu
      exact chord_quotient_le_of_isProperERealConvex hg h0 hu hτ_pos hmτ_top
    exact ((EReal.bot_lt_coe _).trans_le hlow).ne'
  have hne_top : erealDirDeriv g 0 1 ≠ ⊤ := by
    have hup : erealDirDeriv g 0 1 ≤ (g (0 + τ • (1 : ℝ)) - g 0) / (τ : EReal) := by
      rw [hsInf]
      exact sInf_le ⟨τ, hτ_pos, rfl⟩
    have hτ1 : (0 : ℝ) + τ • (1 : ℝ) = τ := by simp
    rw [hτ1, hr₀, ereal_sub_coe_div_coe (hg_bot τ) hτ_top] at hup
    exact (hup.trans_lt (EReal.coe_lt_top _)).ne
  set m : ℝ := (erealDirDeriv g 0 1).toReal
  have hm_eq : erealDirDeriv g 0 1 = (m : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  refine ⟨hne_bot, hne_top, ?_, ?_⟩
  · rw [mem_subdifferential_inner_iff (hg_bot 0) h0]
    intro t
    have hinner : inner ℝ m (t - 0) = m * t := by
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · set v : ℝ := -t
      have hv_pos : 0 < v := neg_pos.mpr ht_neg
      have htv : t = -v := (neg_neg t).symm
      rw [htv]
      rcases eq_or_ne (g (-v)) ⊤ with hgv | hgv
      · rw [hgv, hr₀, EReal.top_sub_coe]
        exact le_top
      · have hchord : ((((g 0).toReal - (g (-v)).toReal) / v : ℝ) : EReal) ≤ (m : EReal) := by
          rw [← hm_eq, hsInf, le_sInf_iff, Set.forall_mem_image]
          intro u hu
          exact chord_quotient_le_of_isProperERealConvex hg h0 hu hv_pos hgv
        rw [EReal.coe_le_coe_iff, div_le_iff₀ hv_pos] at hchord
        have hgv_eq : g (-v) = ((g (-v)).toReal : EReal) :=
          (EReal.coe_toReal hgv (hg_bot (-v))).symm
        rw [hgv_eq, hr₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · rw [mul_zero, EReal.coe_zero, EReal.sub_self h0 (hg_bot 0)]
    · rcases eq_or_ne (g t) ⊤ with hgt | hgt
      · rw [hgt, hr₀, EReal.top_sub_coe]
        exact le_top
      · have hquot : (m : EReal) ≤ (g (0 + t • (1 : ℝ)) - g 0) / (t : EReal) := by
          rw [← hm_eq, hsInf]
          exact sInf_le ⟨t, ht_pos, rfl⟩
        have ht1 : (0 : ℝ) + t • (1 : ℝ) = t := by simp
        rw [ht1, hr₀, ereal_sub_coe_div_coe (hg_bot t) hgt, EReal.coe_le_coe_iff,
          le_div_iff₀ ht_pos] at hquot
        have hgt_eq : g t = ((g t).toReal : EReal) := (EReal.coe_toReal hgt (hg_bot t)).symm
        rw [hgt_eq, hr₀, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hquot
  · intro s hs
    rw [mem_subdifferential_inner_iff (hg_bot 0) h0] at hs
    have hs_le : (s : EReal) ≤ (m : EReal) := by
      rw [← hm_eq, hsInf, le_sInf_iff, Set.forall_mem_image]
      intro u hu
      have hu_pos : 0 < u := hu
      have hsu := hs u
      have hinner : inner ℝ s (u - 0) = s * u := by
        simp [RCLike.inner_apply, mul_comm]
      rw [hinner] at hsu
      have hu1 : (0 : ℝ) + u • (1 : ℝ) = u := by simp
      rw [hu1]
      rcases eq_or_ne (g u) ⊤ with hgu | hgu
      · have htop : (⊤ : EReal) / (u : EReal) = ⊤ := by
          rw [div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_coe_of_pos (inv_pos.mpr hu_pos)]
        rw [hgu, hr₀, EReal.top_sub_coe, htop]
        exact le_top
      · have hgu_eq : g u = ((g u).toReal : EReal) := (EReal.coe_toReal hgu (hg_bot u)).symm
        rw [hgu_eq, hr₀, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsu
        rw [hr₀, ereal_sub_coe_div_coe (hg_bot u) hgu, EReal.coe_le_coe_iff,
          le_div_iff₀ hu_pos]
        exact hsu
    exact EReal.coe_le_coe_iff.mp hs_le

/-- Under the hypotheses of `erealDirDeriv_one_mem_and_isGreatest_subdifferential`, the
directional derivative `erealDirDeriv g 0 1` equals the supremum in `EReal` of
`TauCeti.subdifferential (innerₗ ℝ) g 0`. -/
theorem erealDirDeriv_one_eq_sSup_subdifferential {g : ℝ → EReal}
    (hg : IsProperERealConvex g) (h0 : g 0 ≠ ⊤)
    (hdom : ∃ τ > 0, g τ ≠ ⊤ ∧ g (-τ) ≠ ⊤) :
    erealDirDeriv g 0 1 =
      sSup ((fun s : ℝ ↦ (s : EReal)) '' TauCeti.subdifferential (innerₗ ℝ) g 0) := by
  obtain ⟨hne_bot, hne_top, hmem, hmax⟩ :=
    erealDirDeriv_one_mem_and_isGreatest_subdifferential hg h0 hdom
  have hm_eq : erealDirDeriv g 0 1 = ((erealDirDeriv g 0 1).toReal : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  rw [hm_eq]
  refine le_antisymm (le_sSup ⟨(erealDirDeriv g 0 1).toReal, hmem, rfl⟩) ?_
  rw [sSup_le_iff, Set.forall_mem_image]
  intro s hs
  exact EReal.coe_le_coe_iff.mpr (hmax hs)

end Rockafellar1D

/-! ### Local Lipschitz continuity of `rhsValueFun` (Section 3, Theorem 3.1) -/

section RhsLipschitz
variable {m n : ℕ}

private lemma exists_ball_coneGt_of_primalStrictlyFeasible
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hP : IsConicPrimalStrictlyFeasible K A b) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧
      ∀ b' ∈ Metric.ball b R, coneGt K (A.toEuclideanLin x₀) b' := by
  obtain ⟨x₀, hx₀⟩ := isConicPrimalStrictlyFeasible_iff.mp hP
  rw [coneGt_iff] at hx₀
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx₀
  refine ⟨x₀, R, hR, fun b' hb' ↦ coneGt_iff.mpr (hsub ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hb' ⊢
  have hdiff : (A.toEuclideanLin x₀ - b') - (A.toEuclideanLin x₀ - b) = -(b' - b) := by abel
  rwa [hdiff, norm_neg]

/-- **Theorem 3.1**: if `(P)` is strictly feasible at `b` and
`⊥ < conicPrimalOptVal K A b c`, then there exists `ε > 0` such that `rhsValueFun K A c` is finite
on `Metric.closedBall b ε` and its real value `b' ↦ (rhsValueFun K A c b').toReal` is Lipschitz on
`Metric.closedBall b ε`. -/
theorem exists_closedBall_finite_and_lipschitzOnWith_rhsValueFun
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    ∃ ε > 0,
      (∀ b' ∈ Metric.closedBall b ε,
        rhsValueFun K A c b' ≠ ⊥ ∧ rhsValueFun K A c b' ≠ ⊤) ∧
      ∃ L : NNReal,
        LipschitzOnWith L (fun b' ↦ (rhsValueFun K A c b').toReal) (Metric.closedBall b ε) := by
  obtain ⟨x₀, R, hR, hball⟩ := exists_ball_coneGt_of_primalStrictlyFeasible hP
  obtain ⟨⟨y₀, hy₀_sol⟩, -⟩ :=
    exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  have hy₀ : y₀ ∈ conicDualFeasible K A c := (mem_conicDualSolutions_iff.mp hy₀_sol).1
  have hbounds : ∀ b' ∈ Metric.ball b R,
      (inner ℝ b' y₀ : EReal) ≤ rhsValueFun K A c b' ∧
        rhsValueFun K A c b' ≤ (inner ℝ c x₀ : EReal) := by
    intro b' hb'
    rw [rhsValueFun_apply]
    refine ⟨(le_conicDualOptVal_of_mem hy₀).trans (conicDualOptVal_le_conicPrimalOptVal K A b' c),
      conicPrimalOptVal_le_of_mem
        (mem_conicPrimalFeasible_iff.mpr (coneGe_of_coneGt (hball b' hb')))⟩
  have hfin : ∀ b' ∈ Metric.ball b R, rhsValueFun K A c b' ≠ ⊥ ∧ rhsValueFun K A c b' ≠ ⊤ := by
    intro b' hb'
    obtain ⟨hlow, hup⟩ := hbounds b' hb'
    exact ⟨((EReal.bot_lt_coe _).trans_le hlow).ne', (hup.trans_lt (EReal.coe_lt_top _)).ne⟩
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun b' ↦ (rhsValueFun K A c b').toReal
  have hconv_f : ConvexOn ℝ (Metric.ball b R) f := by
    refine ⟨convex_ball b R, fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ ?_⟩
    have hb_combo : u • b₁ + v • b₂ ∈ Metric.ball b R := (convex_ball b R) hb₁ hb₂ hu hv huv
    obtain ⟨hb₁_bot, hb₁_top⟩ := hfin b₁ hb₁
    obtain ⟨hb₂_bot, hb₂_top⟩ := hfin b₂ hb₂
    obtain ⟨hcb_bot, hcb_top⟩ := hfin (u • b₁ + v • b₂) hb_combo
    have hineq := rhsValueFun_combo_le (c := c) hb₁_bot hb₂_bot hu hv huv
    have he₁ : rhsValueFun K A c b₁ = (f b₁ : EReal) := (EReal.coe_toReal hb₁_top hb₁_bot).symm
    have he₂ : rhsValueFun K A c b₂ = (f b₂ : EReal) := (EReal.coe_toReal hb₂_top hb₂_bot).symm
    have hec : rhsValueFun K A c (u • b₁ + v • b₂) = (f (u • b₁ + v • b₂) : EReal) :=
      (EReal.coe_toReal hcb_top hcb_bot).symm
    rw [hec, he₁, he₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hineq
    exact hineq
  let M : ℝ := max |inner ℝ c x₀| |inner ℝ b y₀ - R * ‖y₀‖|
  have hM : ∀ b', dist b' b < R → |f b'| ≤ M := by
    intro b' hb'
    have hb'_mem : b' ∈ Metric.ball b R := hb'
    obtain ⟨hb'_bot, hb'_top⟩ := hfin b' hb'_mem
    obtain ⟨hlow, hup⟩ := hbounds b' hb'_mem
    have heq : rhsValueFun K A c b' = (f b' : EReal) := (EReal.coe_toReal hb'_top hb'_bot).symm
    rw [heq, EReal.coe_le_coe_iff] at hlow hup
    have hcs : -(‖b' - b‖ * ‖y₀‖) ≤ inner ℝ (b' - b) y₀ :=
      neg_le_of_abs_le (abs_real_inner_le_norm (b' - b) y₀)
    have hnorm_le : ‖b' - b‖ * ‖y₀‖ ≤ R * ‖y₀‖ :=
      mul_le_mul_of_nonneg_right (dist_eq_norm b' b ▸ hb'.le) (norm_nonneg y₀)
    have hsplit : inner ℝ b' y₀ = inner ℝ b y₀ + inner ℝ (b' - b) y₀ := by
      rw [inner_sub_left]; ring
    have hlower : inner ℝ b y₀ - R * ‖y₀‖ ≤ f b' := by linarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -M ≤ -|inner ℝ b y₀ - R * ‖y₀‖| := neg_le_neg (le_max_right _ _)
      linarith [neg_abs_le (inner ℝ b y₀ - R * ‖y₀‖)]
    · exact hup.trans ((le_abs_self _).trans (le_max_left _ _))
  have hlip_ball := hconv_f.lipschitzOnWith_of_abs_le (half_pos hR) hM
  rw [sub_half] at hlip_ball
  refine ⟨R / 3, by positivity, fun b' hb' ↦ hfin b' ?_,
    (2 * M / (R / 2)).toNNReal, hlip_ball.mono ?_⟩
  · rw [Metric.mem_closedBall] at hb'
    rw [Metric.mem_ball]
    linarith
  · intro b' hb'
    rw [Metric.mem_closedBall] at hb'
    rw [Metric.mem_ball]
    linarith

end RhsLipschitz

/-! ### Compactness of perturbed dual solution sets (Section 4, Proposition 4.1) -/

section DualCompactness
variable {m n : ℕ}

private lemma inner_toEuclideanLin_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x ((Aᵀ).toEuclideanLin y) = inner ℝ (A.toEuclideanLin x) y := by
  have hadj : (Aᵀ).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_right]

/-- **Proposition 4.1** at `b`: if `(P)` is strictly feasible at `b` and
`⊥ < conicPrimalOptVal K A b c`, then the dual solution set `conicDualSolutions K A b c` is
nonempty and compact. -/
theorem nonempty_and_isCompact_conicDualSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    (conicDualSolutions K A b c).Nonempty ∧ IsCompact (conicDualSolutions K A b c) := by
  obtain ⟨hne, heq⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  obtain ⟨x₀, hx₀⟩ := isConicPrimalStrictlyFeasible_iff.mp hP
  rw [coneGt_iff] at hx₀
  have hpos : ∀ y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))),
      y ≠ 0 → 0 < inner ℝ (A.toEuclideanLin x₀ - b) y :=
    fun y hy hy0 ↦ ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hx₀ hy hy0
  obtain ⟨δ, hδ, hcoerc⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
  have htop : conicPrimalOptVal K A b c < ⊤ :=
    conicPrimalOptVal_lt_top_of_nonempty hP.conicPrimalFeasible_nonempty
  set v : ℝ := (conicDualOptVal K A b c).toReal
  have hv : conicDualOptVal K A b c = (v : EReal) :=
    (EReal.coe_toReal (heq.trans_lt htop).ne (hbot.trans_eq heq.symm).ne').symm
  refine ⟨hne, Metric.isCompact_of_isClosed_isBounded (isClosed_conicDualSolutions K A b c) ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(inner ℝ x₀ c - v) / δ, fun y hy ↦ ?_⟩
  obtain ⟨hy_feas, hy_val⟩ := mem_conicDualSolutions_iff.mp hy
  obtain ⟨hyA, hyK⟩ := mem_conicDualFeasible_iff.mp hy_feas
  have hby : inner ℝ b y = v := EReal.coe_eq_coe_iff.mp (hy_val.trans hv)
  have hwy : inner ℝ (A.toEuclideanLin x₀ - b) y = inner ℝ x₀ c - v := by
    rw [inner_sub_left, ← inner_toEuclideanLin_transpose A x₀ y, hyA, hby]
  have hle : δ * ‖y‖ ≤ inner ℝ x₀ c - v := hwy ▸ hcoerc y hyK
  rwa [le_div_iff₀' hδ]

/-- **Proposition 4.1**: if `(P)` is strictly feasible at `b` and
`⊥ < conicPrimalOptVal K A b c`, then there exists `ε > 0` such that for every
`b' ∈ Metric.ball b ε`, the perturbed dual solution set `conicDualSolutions K A b' c` is nonempty
and compact. -/
theorem exists_ball_nonempty_and_isCompact_conicDualSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    ∃ ε > 0, ∀ b' ∈ Metric.ball b ε,
      (conicDualSolutions K A b' c).Nonempty ∧ IsCompact (conicDualSolutions K A b' c) := by
  obtain ⟨x₀, ε, hε, hball⟩ := exists_ball_coneGt_of_primalStrictlyFeasible hP
  obtain ⟨⟨y₀, hy₀⟩, -⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  have hD : (conicDualFeasible K A c).Nonempty := ⟨y₀, (mem_conicDualSolutions_iff.mp hy₀).1⟩
  refine ⟨ε, hε, fun b' hb' ↦ nonempty_and_isCompact_conicDualSolutions ⟨x₀, hball b' hb'⟩ ?_⟩
  exact (bot_lt_conicDualOptVal_of_nonempty hD).trans_le
    (conicDualOptVal_le_conicPrimalOptVal K A b' c)

end DualCompactness

/-! ### Primal unboundedness counterexample under dual strict feasibility (Example 4.2) -/

section UnboundedPrimalExample

/-- The `2 × 2` constraint matrix `A = diag(1, 0)` from Example 4.2 of `arXiv:2012.09330v1`. -/
def unboundedPrimalExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional equality for `ConicLinearProgram.unboundedPrimalExampleMatrix`. -/
lemma unboundedPrimalExampleMatrix_def :
    unboundedPrimalExampleMatrix = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- The right-hand-side vector `b = (1, -1)ᵀ` from Example 4.2 of `arXiv:2012.09330v1`. -/
noncomputable def unboundedPrimalExampleRhs : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- Definitional equality for `ConicLinearProgram.unboundedPrimalExampleRhs`. -/
lemma unboundedPrimalExampleRhs_def :
    unboundedPrimalExampleRhs = WithLp.toLp 2 ![1, -1] := rfl

/-- The objective vector `c = (1, 0)ᵀ` from Example 4.2 of `arXiv:2012.09330v1`. -/
noncomputable def unboundedPrimalExampleObj : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional equality for `ConicLinearProgram.unboundedPrimalExampleObj`. -/
lemma unboundedPrimalExampleObj_def :
    unboundedPrimalExampleObj = WithLp.toLp 2 ![1, 0] := rfl

private lemma mem_primalFeasible_unboundedPrimalExample_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ conicPrimalFeasible (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs ↔ 1 ≤ x.ofLp 0 := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, ProperCone.mem_nonnegOrthant_iff]
  constructor
  · intro hx
    have h0 := hx 0
    change 0 ≤ (unboundedPrimalExampleMatrix *ᵥ x.ofLp) 0 - unboundedPrimalExampleRhs.ofLp 0 at h0
    simpa [unboundedPrimalExampleMatrix_def, unboundedPrimalExampleRhs_def, Matrix.mulVec,
      dotProduct] using h0
  · intro hx i
    change 0 ≤ (unboundedPrimalExampleMatrix *ᵥ x.ofLp) i - unboundedPrimalExampleRhs.ofLp i
    fin_cases i
    · simpa [unboundedPrimalExampleMatrix_def, unboundedPrimalExampleRhs_def, Matrix.mulVec,
        dotProduct] using hx
    · simp [unboundedPrimalExampleMatrix_def, unboundedPrimalExampleRhs_def, Matrix.mulVec,
        dotProduct]

private lemma inner_unboundedPrimalExampleObj (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ unboundedPrimalExampleObj x = x.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, unboundedPrimalExampleObj_def]
  simp

/-- In Example 4.2, the dual problem `(D)` is strictly feasible (witnessed by `y₀ = (1, 1)ᵀ`). -/
theorem isConicDualStrictlyFeasible_unboundedPrimalExample :
    IsConicDualStrictlyFeasible (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleObj := by
  rw [isConicDualStrictlyFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq]
  refine ⟨WithLp.toLp 2 ![1, 1], ?_, ?_⟩
  · ext i
    change (unboundedPrimalExampleMatrixᵀ *ᵥ ![1, 1]) i = unboundedPrimalExampleObj.ofLp i
    fin_cases i <;>
      simp [unboundedPrimalExampleMatrix_def, unboundedPrimalExampleObj_def, Matrix.mulVec,
        dotProduct]
  · rw [coneGt_iff, sub_zero, ProperCone.mem_interior_nonnegOrthant_iff]
    intro i
    fin_cases i <;> norm_num

/-- In Example 4.2, the primal optimal value `v(P)` equals `1`. -/
theorem conicPrimalOptVal_unboundedPrimalExample :
    conicPrimalOptVal (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj = 1 := by
  apply le_antisymm
  · have hfeas : WithLp.toLp 2 ![1, 0] ∈ conicPrimalFeasible (ProperCone.nonnegOrthant (Fin 2))
        unboundedPrimalExampleMatrix unboundedPrimalExampleRhs := by
      rw [mem_primalFeasible_unboundedPrimalExample_iff]
      simp
    refine (conicPrimalOptVal_le_of_mem hfeas).trans_eq ?_
    rw [inner_unboundedPrimalExampleObj]
    simp
  · rw [le_conicPrimalOptVal_iff]
    intro x hx
    rw [mem_primalFeasible_unboundedPrimalExample_iff] at hx
    rw [inner_unboundedPrimalExampleObj]
    exact EReal.coe_le_coe_iff.mpr hx

/-- In Example 4.2, the dual optimal value `v(D)` equals `1`. -/
theorem conicDualOptVal_unboundedPrimalExample :
    conicDualOptVal (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj = 1 := by
  have htop : conicDualOptVal (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj < ⊤ := by
    refine (conicDualOptVal_le_conicPrimalOptVal _ _ _ _).trans_lt ?_
    rw [conicPrimalOptVal_unboundedPrimalExample]
    exact EReal.coe_lt_top 1
  obtain ⟨-, heq⟩ := exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible
    isConicDualStrictlyFeasible_unboundedPrimalExample htop
  exact heq.trans conicPrimalOptVal_unboundedPrimalExample

/-- In Example 4.2, the primal optimal solution set `𝒮(P)` is the line `{x ∈ ℝ² | x₀ = 1}`. -/
theorem conicPrimalSolutions_unboundedPrimalExample (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ conicPrimalSolutions (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj ↔
      x.ofLp 0 = 1 := by
  rw [mem_conicPrimalSolutions_iff, mem_primalFeasible_unboundedPrimalExample_iff,
    inner_unboundedPrimalExampleObj, conicPrimalOptVal_unboundedPrimalExample]
  change 1 ≤ x.ofLp 0 ∧ (x.ofLp 0 : EReal) = ((1 : ℝ) : EReal) ↔ x.ofLp 0 = 1
  rw [EReal.coe_eq_coe_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ge, h⟩⟩

/-- In Example 4.2, `𝒮(P)` is unbounded despite dual strict feasibility and `v(D) < ⊤`. -/
theorem not_isBounded_conicPrimalSolutions_unboundedPrimalExample :
    ¬ Bornology.IsBounded (conicPrimalSolutions (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨R, hR⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, |R| + 1]
  have hx : x ∈ conicPrimalSolutions (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj := by
    rw [conicPrimalSolutions_unboundedPrimalExample]
    simp [x]
  have hnorm : |R| + 1 ≤ ‖x‖ := by
    have h1 : ‖x.ofLp 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have h2 : ‖x.ofLp 1‖ = |R| + 1 := by
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    linarith
  linarith [hR x hx, le_abs_self R]

/-- In Example 4.2, `𝒮(P)` is not compact despite dual strict feasibility and `v(D) < ⊤`. -/
theorem not_isCompact_conicPrimalSolutions_unboundedPrimalExample :
    ¬ IsCompact (conicPrimalSolutions (ProperCone.nonnegOrthant (Fin 2))
      unboundedPrimalExampleMatrix unboundedPrimalExampleRhs unboundedPrimalExampleObj) :=
  fun hcomp ↦ not_isBounded_conicPrimalSolutions_unboundedPrimalExample hcomp.isBounded

end UnboundedPrimalExample

/-! ### Directional derivative of `rhsValueFun` (Section 4, Theorem 4.3) -/

section RhsDirDeriv
variable {m n : ℕ}

/-- The ray-parametrized primal feasible multifunction `G(t) = {x ∈ ℝⁿ | A x ≥_K b + t • d}` from
the proof of Theorem 4.3. -/
def rhsRayFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b d : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  conicPrimalFeasible K A (b + t • d)

/-- Definitional equality for `ConicLinearProgram.rhsRayFeasible`. -/
lemma rhsRayFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b d : EuclideanSpace ℝ (Fin m)) :
    rhsRayFeasible K A b d = fun t ↦ conicPrimalFeasible K A (b + t • d) := rfl

/-- Pointwise evaluation rule for `ConicLinearProgram.rhsRayFeasible`. -/
@[simp, grind =] lemma rhsRayFeasible_apply (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b d : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    rhsRayFeasible K A b d t = conicPrimalFeasible K A (b + t • d) := rfl

/-- The ray-parametrized feasible set map `rhsRayFeasible K A b d` is a convex multifunction. -/
theorem isConvexMultifunction_rhsRayFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b d : EuclideanSpace ℝ (Fin m)) :
    IsConvexMultifunction (rhsRayFeasible K A b d) := by
  rw [isConvexMultifunction_iff]
  rintro z₁ hz₁ z₂ hz₂ u v hu hv huv
  rw [mem_multifunctionGraph_iff, rhsRayFeasible_apply, mem_conicPrimalFeasible_iff,
    coneGe_iff] at hz₁ hz₂ ⊢
  have hlin : A.toEuclideanLin (u • z₁ + v • z₂).snd - (b + (u • z₁ + v • z₂).fst • d) =
      u • (A.toEuclideanLin z₁.snd - (b + z₁.fst • d)) +
        v • (A.toEuclideanLin z₂.snd - (b + z₂.fst • d)) := by
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
      map_add, map_smul]
    calc u • A.toEuclideanLin z₁.snd + v • A.toEuclideanLin z₂.snd -
          (b + (u * z₁.fst + v * z₂.fst) • d)
        = u • A.toEuclideanLin z₁.snd + v • A.toEuclideanLin z₂.snd -
            ((u + v) • b + (u • z₁.fst • d + v • z₂.fst • d)) := by
              rw [huv, one_smul, add_smul, mul_smul, mul_smul]
      _ = u • (A.toEuclideanLin z₁.snd - (b + z₁.fst • d)) +
            v • (A.toEuclideanLin z₂.snd - (b + z₂.fst • d)) := by
              rw [add_smul, smul_sub, smul_sub, smul_add, smul_add]
              abel
  rw [hlin]
  exact K.convex hz₁ hz₂ hu hv huv

/-- Equation `\label{subdifferential_of_g}` in the proof of Theorem 4.3: for any primal optimal
solution `xOpt ∈ conicPrimalSolutions K A b c` and direction `d`, the subdifferential at `0` of
`t ↦ rhsValueFun K A c (b + t • d)` equals
`convexCoderivative (rhsRayFeasible K A b d) 0 xOpt c`. -/
theorem subdifferential_rhsValueFun_ray_eq_convexCoderivative
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c xOpt : EuclideanSpace ℝ (Fin n)}
    (hxOpt : xOpt ∈ conicPrimalSolutions K A b c) (d : EuclideanSpace ℝ (Fin m)) :
    TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ rhsValueFun K A c (b + t • d)) 0 =
      convexCoderivative (rhsRayFeasible K A b d) 0 xOpt c := by
  obtain ⟨hx_feas, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hxOpt
  let g : ℝ → EReal := fun t ↦ rhsValueFun K A c (b + t • d)
  have hg0 : g 0 = (inner ℝ c xOpt : EReal) := by
    simp [g, hx_val.symm]
  have hg0_bot : g 0 ≠ ⊥ := hg0 ▸ EReal.coe_ne_bot _
  have hg0_top : g 0 ≠ ⊤ := hg0 ▸ EReal.coe_ne_top _
  ext u
  change u ∈ TauCeti.subdifferential (innerₗ ℝ) g 0 ↔
    u ∈ convexCoderivative (rhsRayFeasible K A b d) 0 xOpt c
  rw [mem_subdifferential_inner_iff hg0_bot hg0_top, mem_convexCoderivative_iff_forall]
  have hx_ray : xOpt ∈ rhsRayFeasible K A b d 0 := by simpa using hx_feas
  simp only [hx_ray, true_and]
  refine forall_congr' fun t ↦ ?_
  have hinner_u : inner ℝ u (t - 0) = u * t := by simp [RCLike.inner_apply, mul_comm]
  rw [hinner_u, hg0,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  change ((u * t + inner ℝ c xOpt : ℝ) : EReal) ≤ conicPrimalOptVal K A (b + t • d) c ↔
    ∀ x ∈ rhsRayFeasible K A b d t, u * t - inner ℝ c (x - xOpt) ≤ 0
  rw [le_conicPrimalOptVal_iff]
  refine forall_congr' fun x ↦ ?_
  rw [rhsRayFeasible_apply, EReal.coe_le_coe_iff, inner_sub_right]
  exact imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private def augMatrix (A : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (-d.ofLp i) (fun k ↦ A i k) j

private def projHead (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ z.ofLp (Fin.castSucc k)

private def appendLast (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases t fun k ↦ x.ofLp k)

private lemma augMatrix_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (augMatrix A d).toEuclideanLin z =
      A.toEuclideanLin (projHead z) - z.ofLp (Fin.last n) • d := by
  ext i
  change ((augMatrix A d) *ᵥ z.ofLp) i =
    (A *ᵥ (projHead z).ofLp) i - z.ofLp (Fin.last n) * d.ofLp i
  simp only [augMatrix, projHead, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp,
    Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

private lemma projHead_appendLast (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projHead (appendLast x t) = x := by
  ext k
  simp [projHead, appendLast]

private lemma appendLast_last (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (appendLast x t).ofLp (Fin.last n) = t := by
  simp [appendLast]

private lemma inner_appendLast_left (c : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (appendLast c s) z = inner ℝ c (projHead z) + s * z.ofLp (Fin.last n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [appendLast, projHead, mul_comm]

private lemma augMatrix_transpose_eq_appendLast_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ((augMatrix A d)ᵀ).toEuclideanLin y = appendLast c (-u) ↔
      (Aᵀ).toEuclideanLin y = c ∧ inner ℝ d y = u := by
  constructor
  · intro hy
    refine ⟨?_, ?_⟩
    · ext k
      have hk := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.ofLp (Fin.castSucc k)) hy
      change (((augMatrix A d)ᵀ) *ᵥ y.ofLp) (Fin.castSucc k) =
        (appendLast c (-u)).ofLp (Fin.castSucc k) at hk
      simp only [augMatrix, appendLast, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, WithLp.ofLp_toLp, Fin.lastCases_castSucc] at hk
      exact hk
    · have hl := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.ofLp (Fin.last n)) hy
      change (((augMatrix A d)ᵀ) *ᵥ y.ofLp) (Fin.last n) =
        (appendLast c (-u)).ofLp (Fin.last n) at hl
      simp only [augMatrix, appendLast, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, WithLp.ofLp_toLp, Fin.lastCases_last, neg_mul, Finset.sum_neg_distrib,
        neg_inj] at hl
      rw [PiLp.inner_apply]
      simpa [mul_comm] using hl
  · rintro ⟨hyA, hyd⟩
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change (((augMatrix A d)ᵀ) *ᵥ y.ofLp) (Fin.last n) = (appendLast c (-u)).ofLp (Fin.last n)
      simp only [augMatrix, appendLast, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, WithLp.ofLp_toLp, Fin.lastCases_last, neg_mul, Finset.sum_neg_distrib,
        neg_inj]
      rw [PiLp.inner_apply] at hyd
      simpa [mul_comm] using hyd
    · change (((augMatrix A d)ᵀ) *ᵥ y.ofLp) (Fin.castSucc k) =
        (appendLast c (-u)).ofLp (Fin.castSucc k)
      have hk := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp k) hyA
      change ((Aᵀ) *ᵥ y.ofLp) k = c.ofLp k at hk
      simp only [augMatrix, appendLast, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, WithLp.ofLp_toLp, Fin.lastCases_castSucc]
      exact hk

/-- Equation `\label{co_diff_G1}` in the proof of Theorem 4.3: under primal strict feasibility at
`b`, for any `xOpt ∈ conicPrimalSolutions K A b c` and direction `d`, the coderivative
`convexCoderivative (rhsRayFeasible K A b d) 0 xOpt c` equals `{⟪d, y⟫_ℝ | y ∈ 𝒮(D)}`. -/
theorem convexCoderivative_rhsRayFeasible_eq_image_conicDualSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c xOpt : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hxOpt : xOpt ∈ conicPrimalSolutions K A b c) (d : EuclideanSpace ℝ (Fin m)) :
    convexCoderivative (rhsRayFeasible K A b d) 0 xOpt c =
      (fun y ↦ inner ℝ d y) '' conicDualSolutions K A b c := by
  obtain ⟨hx_feas, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hxOpt
  have hbot : ⊥ < conicPrimalOptVal K A b c :=
    hx_val ▸ EReal.bot_lt_coe (inner ℝ c xOpt)
  obtain ⟨-, heq_opt⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  have hP_aug : IsConicPrimalStrictlyFeasible K (augMatrix A d) b := by
    obtain ⟨x₀, hx₀⟩ := isConicPrimalStrictlyFeasible_iff.mp hP
    rw [isConicPrimalStrictlyFeasible_iff]
    refine ⟨appendLast x₀ 0, ?_⟩
    rw [augMatrix_toEuclideanLin_apply, projHead_appendLast, appendLast_last, zero_smul, sub_zero]
    exact hx₀
  ext u
  rw [mem_convexCoderivative_iff_forall]
  have hx_ray : xOpt ∈ rhsRayFeasible K A b d 0 := by simpa using hx_feas
  simp only [hx_ray, true_and, Set.mem_image]
  have hiff_aug :
      (∀ t : ℝ, ∀ x ∈ rhsRayFeasible K A b d t, inner ℝ u (t - 0) - inner ℝ c (x - xOpt) ≤ 0) ↔
        ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
          coneGe K ((augMatrix A d).toEuclideanLin z) b →
            inner ℝ c xOpt ≤ inner ℝ (appendLast c (-u)) z := by
    constructor
    · intro h z hz
      rw [augMatrix_toEuclideanLin_apply, coneGe_iff] at hz
      have hfeas : projHead z ∈ rhsRayFeasible K A b d (z.ofLp (Fin.last n)) := by
        rw [rhsRayFeasible_apply, mem_conicPrimalFeasible_iff, coneGe_iff]
        have hsub : A.toEuclideanLin (projHead z) - (b + z.ofLp (Fin.last n) • d) =
            (A.toEuclideanLin (projHead z) - z.ofLp (Fin.last n) • d) - b := by abel
        rwa [hsub]
      have hle := h (z.ofLp (Fin.last n)) (projHead z) hfeas
      have hinner_u : inner ℝ u (z.ofLp (Fin.last n) - 0) = u * z.ofLp (Fin.last n) := by
        simp [RCLike.inner_apply, mul_comm]
      rw [hinner_u, inner_sub_right] at hle
      rw [inner_appendLast_left]
      linarith
    · intro h t x hx
      rw [rhsRayFeasible_apply, mem_conicPrimalFeasible_iff, coneGe_iff] at hx
      have hz : coneGe K ((augMatrix A d).toEuclideanLin (appendLast x t)) b := by
        rw [augMatrix_toEuclideanLin_apply, projHead_appendLast, appendLast_last, coneGe_iff]
        have hsub : (A.toEuclideanLin x - t • d) - b = A.toEuclideanLin x - (b + t • d) := by abel
        rwa [hsub]
      have hle := h (appendLast x t) hz
      rw [inner_appendLast_left, projHead_appendLast, appendLast_last] at hle
      have hinner_u : inner ℝ u (t - 0) = u * t := by simp [RCLike.inner_apply, mul_comm]
      rw [hinner_u, inner_sub_right]
      linarith
  rw [hiff_aug, conic_farkas_primal hP_aug]
  constructor
  · rintro ⟨y, hyK, hyA_aug, hyb⟩
    obtain ⟨hyA, hyd⟩ := (augMatrix_transpose_eq_appendLast_iff A d y c u).mp hyA_aug
    have hy_feas : y ∈ conicDualFeasible K A c := mem_conicDualFeasible_iff.mpr ⟨hyA, hyK⟩
    have hy_le : inner ℝ b y ≤ inner ℝ c xOpt := inner_le_inner_of_feasible hx_feas hy_feas
    have hy_eq : inner ℝ b y = inner ℝ c xOpt := le_antisymm hy_le hyb
    refine ⟨y, mem_conicDualSolutions_iff.mpr ⟨hy_feas, ?_⟩, hyd⟩
    rw [hy_eq, hx_val, heq_opt]
  · rintro ⟨y, hy_sol, rfl⟩
    obtain ⟨hy_feas, hy_val⟩ := mem_conicDualSolutions_iff.mp hy_sol
    obtain ⟨hyA, hyK⟩ := mem_conicDualFeasible_iff.mp hy_feas
    refine ⟨y, hyK, (augMatrix_transpose_eq_appendLast_iff A d y c (inner ℝ d y)).mpr ⟨hyA, rfl⟩,
      ?_⟩
    exact EReal.coe_le_coe_iff.mp (by rw [hx_val, ← heq_opt, hy_val])

/-- Combining `\label{subdifferential_of_g}` and `\label{co_diff_G1}`: under primal strict
feasibility at `b` and `xOpt ∈ conicPrimalSolutions K A b c`, the subdifferential at `0` of
`t ↦ rhsValueFun K A c (b + t • d)` equals `{⟪d, y⟫_ℝ | y ∈ conicDualSolutions K A b c}`. -/
theorem subdifferential_rhsValueFun_ray_eq_image_conicDualSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c xOpt : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hxOpt : xOpt ∈ conicPrimalSolutions K A b c) (d : EuclideanSpace ℝ (Fin m)) :
    TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ rhsValueFun K A c (b + t • d)) 0 =
      (fun y ↦ inner ℝ d y) '' conicDualSolutions K A b c :=
  (subdifferential_rhsValueFun_ray_eq_convexCoderivative hxOpt d).trans
    (convexCoderivative_rhsRayFeasible_eq_image_conicDualSolutions hP hxOpt d)

private lemma isProperERealConvex_rhsRay {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c) (d : EuclideanSpace ℝ (Fin m)) :
    IsProperERealConvex (fun t : ℝ ↦ rhsValueFun K A c (b + t • d)) := by
  obtain ⟨hf_bot, -, hf_conv⟩ :=
    isProperERealConvex_iff.mp (isProperERealConvex_rhsValueFun hP hbot)
  rw [isProperERealConvex_iff]
  refine ⟨fun t ↦ hf_bot (b + t • d), ⟨0, ?_⟩, fun t₁ t₂ u v hu hv huv ↦ ?_⟩
  · simp [(conicPrimalOptVal_lt_top_of_nonempty hP.conicPrimalFeasible_nonempty).ne]
  · have hlin : b + (u • t₁ + v • t₂) • d = u • (b + t₁ • d) + v • (b + t₂ • d) := by
      simp only [smul_eq_mul, add_smul, mul_smul, smul_add]
      calc b + (u • t₁ • d + v • t₂ • d)
          = (u + v) • b + (u • t₁ • d + v • t₂ • d) := by rw [huv, one_smul]
        _ = u • b + u • t₁ • d + (v • b + v • t₂ • d) := by rw [add_smul]; abel
    rw [hlin]
    exact hf_conv (b + t₁ • d) (b + t₂ • d) u v hu hv huv

private lemma exists_pos_rhsRay_ne_top {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (hP : IsConicPrimalStrictlyFeasible K A b)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ : ℝ, 0 < τ ∧
      rhsValueFun K A c (b + τ • d) ≠ ⊤ ∧ rhsValueFun K A c (b + (-τ) • d) ≠ ⊤ := by
  obtain ⟨x₀, R, hR, hball⟩ := exists_ball_coneGt_of_primalStrictlyFeasible hP
  let τ : ℝ := R / (2 * (‖d‖ + 1))
  have hτ : 0 < τ := by positivity
  have hdist : ‖τ • d‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]
    have hdenom : 0 < 2 * (‖d‖ + 1) := by positivity
    dsimp [τ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    nlinarith [norm_nonneg d]
  have hmem_pos : b + τ • d ∈ Metric.ball b R := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hmem_neg : b + (-τ) • d ∈ Metric.ball b R := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [rhsValueFun_apply]
    exact (conicPrimalOptVal_lt_top_of_nonempty
      ⟨x₀, mem_conicPrimalFeasible_iff.mpr (coneGe_of_coneGt (hball _ hmem_pos))⟩).ne
  · rw [rhsValueFun_apply]
    exact (conicPrimalOptVal_lt_top_of_nonempty
      ⟨x₀, mem_conicPrimalFeasible_iff.mpr (coneGe_of_coneGt (hball _ hmem_neg))⟩).ne

private lemma erealDirDeriv_rhsValueFun_eq_ray
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    erealDirDeriv (rhsValueFun K A c) b d =
      erealDirDeriv (fun t : ℝ ↦ rhsValueFun K A c (b + t • d)) 0 1 := by
  rw [erealDirDeriv_def, erealDirDeriv_def]
  congr 1
  ext t
  simp

/-- **Theorem 4.3** (`\label{directional_derivative}`, `IsGreatest` form): if `(P)` is strictly
feasible at `b` and has an optimal solution, then for every direction `d`, the directional
derivative `erealDirDeriv (rhsValueFun K A c) b d` is the greatest element of
`{(⟪y, d⟫_ℝ : EReal) | y ∈ conicDualSolutions K A b c}`. -/
theorem isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hSol : (conicPrimalSolutions K A b c).Nonempty)
    (d : EuclideanSpace ℝ (Fin m)) :
    IsGreatest ((fun y ↦ (inner ℝ y d : EReal)) '' conicDualSolutions K A b c)
      (erealDirDeriv (rhsValueFun K A c) b d) := by
  obtain ⟨xOpt, hxOpt⟩ := hSol
  obtain ⟨-, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hxOpt
  have hbot : ⊥ < conicPrimalOptVal K A b c := hx_val ▸ EReal.bot_lt_coe _
  let g : ℝ → EReal := fun t ↦ rhsValueFun K A c (b + t • d)
  have hg : IsProperERealConvex g := isProperERealConvex_rhsRay hP hbot d
  have hg0 : g 0 ≠ ⊤ := by
    simp [g, hx_val.symm]
  obtain ⟨hne_bot, hne_top, hmem, hmax⟩ :=
    erealDirDeriv_one_mem_and_isGreatest_subdifferential hg hg0 (exists_pos_rhsRay_ne_top hP d)
  have hsub := subdifferential_rhsValueFun_ray_eq_image_conicDualSolutions hP hxOpt d
  rw [erealDirDeriv_rhsValueFun_eq_ray]
  have hm_eq : erealDirDeriv g 0 1 = ((erealDirDeriv g 0 1).toReal : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  change IsGreatest ((fun y ↦ (inner ℝ y d : EReal)) '' conicDualSolutions K A b c)
    (erealDirDeriv g 0 1)
  rw [hm_eq]
  rw [hsub] at hmem hmax
  obtain ⟨y₀, hy₀_sol, hy₀_eq⟩ := hmem
  dsimp only at hy₀_eq
  refine ⟨⟨y₀, hy₀_sol, ?_⟩, ?_⟩
  · dsimp only
    rw [real_inner_comm d y₀, hy₀_eq]
  · rintro _ ⟨y, hy_sol, rfl⟩
    rw [EReal.coe_le_coe_iff, real_inner_comm d y]
    exact hmax ⟨y, hy_sol, rfl⟩

/-- **Theorem 4.3** (`HasERealDirDerivAt` attainment form): if `(P)` is strictly feasible at `b`
and has an optimal solution, then for every direction `d`, there exists a dual optimal solution
`y ∈ conicDualSolutions K A b c` maximizing `y' ↦ ⟪y', d⟫_ℝ` over `conicDualSolutions K A b c`
such that `HasERealDirDerivAt (rhsValueFun K A c) b d (⟪y, d⟫_ℝ : EReal)`. -/
theorem exists_mem_conicDualSolutions_hasERealDirDerivAt_rhsValueFun
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hSol : (conicPrimalSolutions K A b c).Nonempty)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ y ∈ conicDualSolutions K A b c,
      (∀ y' ∈ conicDualSolutions K A b c, inner ℝ y' d ≤ inner ℝ y d) ∧
        HasERealDirDerivAt (rhsValueFun K A c) b d (inner ℝ y d : EReal) := by
  obtain ⟨xOpt, hxOpt⟩ := hSol
  have hx_val := (mem_conicPrimalSolutions_iff.mp hxOpt).2
  have hbot : ⊥ < conicPrimalOptVal K A b c := hx_val ▸ EReal.bot_lt_coe _
  have hf_conv : IsProperERealConvex (rhsValueFun K A c) :=
    isProperERealConvex_rhsValueFun hP hbot
  have hb_top : rhsValueFun K A c b ≠ ⊤ := by
    rw [rhsValueFun_apply, ← hx_val]
    exact EReal.coe_ne_top _
  have hhas : HasERealDirDerivAt (rhsValueFun K A c) b d
      (erealDirDeriv (rhsValueFun K A c) b d) := by
    rw [erealDirDeriv_eq_sInf_of_isProperERealConvex hf_conv hb_top d]
    exact hasERealDirDerivAt_sInf_of_isProperERealConvex hf_conv hb_top d
  obtain ⟨⟨y, hy_sol, hy_eq⟩, hmax⟩ :=
    isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun hP ⟨xOpt, hxOpt⟩ d
  dsimp only at hy_eq
  refine ⟨y, hy_sol, fun y' hy' ↦ ?_, hy_eq ▸ hhas⟩
  exact EReal.coe_le_coe_iff.mp (hy_eq ▸ hmax ⟨y', hy', rfl⟩)

/-- **Theorem 4.3** (`sSup` form): if `(P)` is strictly feasible at `b` and has an optimal
solution, then `erealDirDeriv (rhsValueFun K A c) b d` equals the supremum of `(⟪y, d⟫_ℝ : EReal)`
over `y ∈ conicDualSolutions K A b c`. -/
theorem erealDirDeriv_rhsValueFun_eq_sSup
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hSol : (conicPrimalSolutions K A b c).Nonempty)
    (d : EuclideanSpace ℝ (Fin m)) :
    erealDirDeriv (rhsValueFun K A c) b d =
      sSup ((fun y ↦ (inner ℝ y d : EReal)) '' conicDualSolutions K A b c) := by
  obtain ⟨hmem, hmax⟩ :=
    isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun hP hSol d
  refine le_antisymm (le_sSup hmem) ?_
  rw [sSup_le_iff]
  exact fun z hz ↦ hmax hz

end RhsDirDeriv

/-! ### Subdifferential of `rhsValueFun` (Section 4, Proposition 4.4) -/

section RhsSubdifferential
variable {m n : ℕ}

/-- **Proposition 4.4**: if `(P)` is strictly feasible at `b` and
possesses an optimal solution, then `∂φ(b) = 𝒮(D)`, i.e.,
`TauCeti.subdifferential (innerₗ _) (rhsValueFun K A c) b = conicDualSolutions K A b c`. -/
theorem subdifferential_rhsValueFun_eq_conicDualSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hSol : (conicPrimalSolutions K A b c).Nonempty) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (rhsValueFun K A c) b =
      conicDualSolutions K A b c := by
  obtain ⟨xOpt, hxOpt⟩ := hSol
  have hx_val := (mem_conicPrimalSolutions_iff.mp hxOpt).2
  have hbot : ⊥ < conicPrimalOptVal K A b c := hx_val ▸ EReal.bot_lt_coe _
  have hf_conv : IsProperERealConvex (rhsValueFun K A c) :=
    isProperERealConvex_rhsValueFun hP hbot
  obtain ⟨hf_bot, -, -⟩ := isProperERealConvex_iff.mp hf_conv
  have hb_bot : rhsValueFun K A c b ≠ ⊥ := hf_bot b
  have hb_top : rhsValueFun K A c b ≠ ⊤ := by
    rw [rhsValueFun_apply, ← hx_val]
    exact EReal.coe_ne_top _
  set r₀ : ℝ := (rhsValueFun K A c b).toReal
  have hr₀ : rhsValueFun K A c b = (r₀ : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
  ext p
  rw [mem_subdifferential_inner_iff hb_bot hb_top]
  constructor
  · intro hp
    have hp_le_dir : ∀ d : EuclideanSpace ℝ (Fin m),
        (inner ℝ p d : EReal) ≤ erealDirDeriv (rhsValueFun K A c) b d := by
      intro d
      rw [erealDirDeriv_eq_sInf_of_isProperERealConvex hf_conv hb_top d, le_sInf_iff,
        Set.forall_mem_image]
      intro t ht
      have ht_pos : 0 < t := ht
      have hsub := hp (b + t • d)
      rw [add_sub_cancel_left, inner_smul_right] at hsub
      rcases eq_or_ne (rhsValueFun K A c (b + t • d)) ⊤ with htop_t | htop_t
      · have htop_div : (⊤ : EReal) / (t : EReal) = ⊤ := by
          rw [div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_coe_of_pos (inv_pos.mpr ht_pos)]
        rw [htop_t, hr₀, EReal.top_sub_coe, htop_div]
        exact le_top
      · set rt : ℝ := (rhsValueFun K A c (b + t • d)).toReal
        have hrt : rhsValueFun K A c (b + t • d) = (rt : EReal) :=
          (EReal.coe_toReal htop_t (hf_bot _)).symm
        rw [hrt, hr₀, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
        rw [hr₀, ereal_sub_coe_div_coe (hf_bot _) htop_t, EReal.coe_le_coe_iff,
          le_div_iff₀' ht_pos]
        exact hsub
    by_contra hp_notMem
    set S : Set (EuclideanSpace ℝ (Fin m)) := conicDualSolutions K A b c
    have hS_ne : S.Nonempty := (nonempty_and_isCompact_conicDualSolutions hP hbot).1
    have hS_closed : IsClosed S := isClosed_conicDualSolutions K A b c
    have hS_conv : Convex ℝ S := convex_conicDualSolutions K A b c
    obtain ⟨q, hq, hq_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete hS_conv p
    have hproj : ∀ y ∈ S, inner ℝ (p - q) (y - q) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hS_conv hq).mp hq_min
    let d : EuclideanSpace ℝ (Fin m) := p - q
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun hpq ↦ hp_notMem (hpq ▸ hq)
    have hd_pos : 0 < inner ℝ d d := real_inner_self_pos.mpr hd_ne
    obtain ⟨y, hy_sol, -, hy_has⟩ :=
      exists_mem_conicDualSolutions_hasERealDirDerivAt_rhsValueFun hP ⟨xOpt, hxOpt⟩ d
    have hpy : inner ℝ p d ≤ inner ℝ y d := by
      have h1 := hp_le_dir d
      rw [hy_has.erealDirDeriv_eq, EReal.coe_le_coe_iff] at h1
      exact h1
    have hyq : inner ℝ y d ≤ inner ℝ q d := by
      have h2 : inner ℝ d (y - q) ≤ 0 := hproj y hy_sol
      rw [real_inner_comm (y - q) d, inner_sub_left] at h2
      linarith
    have hpq : inner ℝ p d - inner ℝ q d = inner ℝ d d := by
      rw [← inner_sub_left]
    linarith
  · intro hp b'
    let d : EuclideanSpace ℝ (Fin m) := b' - b
    obtain ⟨-, hmax⟩ :=
      isGreatest_image_conicDualSolutions_erealDirDeriv_rhsValueFun hP ⟨xOpt, hxOpt⟩ d
    have hle₁ : (inner ℝ p d : EReal) ≤ erealDirDeriv (rhsValueFun K A c) b d :=
      hmax ⟨p, hp, rfl⟩
    have hle₂ : erealDirDeriv (rhsValueFun K A c) b d ≤
        rhsValueFun K A c (b + d) - rhsValueFun K A c b :=
      erealDirDeriv_le_sub hf_conv hb_top d
    have hbd : b + d = b' := add_sub_cancel b b'
    exact hle₁.trans (hbd ▸ hle₂)

end RhsSubdifferential

end Papers.arxiv_2012_09330.ConicLinearProgram
