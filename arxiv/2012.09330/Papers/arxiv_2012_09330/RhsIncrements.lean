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

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Increment Estimates for the Right-Hand-Side Optimal Value Function `φ`

This module formalizes Section 5 (lines 325–423) of `arXiv:2012.09330v1`, establishing global lower
and local upper directional increment bounds for the right-hand-side optimal value function
`φ(b) = rhsValueFun K A c b` of a conic linear program under primal strict feasibility, together
with exact small-step directional increment formulas when the underlying proper cone `K` is
polyhedral:

1. **Conic increment bounds under primal strict feasibility (Theorem 5.1)**: for every direction
   `d ∈ ℝᵐ` and `t > 0`, weak duality and strong duality at `b` yield the global lower estimate
   `φ(b) + t sup {⟪d, y⟫_ℝ | y ∈ ℱ(D), ⟪b, y⟫_ℝ = φ(b)} ≤ φ(b + t d)`
   (`ConicLinearProgram.le_rhsValueFun_add_smul` and
   `ConicLinearProgram.le_rhsValueFun_add_smul_conicDualSolutions`), while openness of strict
   primal feasibility yields `τ > 0` such that
   `φ(b + t d) ≤ φ(b) + t sup {⟪d, y⟫_ℝ | y ∈ ℱ(D)}` for all `t ∈ (0, τ]`
   (`ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_le` and
   `ConicLinearProgram.rhsValueFun_increment_bounds`).
2. **Polyhedral strong duality, Gauvin's linear programming increment formula (Remark 5.3), and
   polyhedral conic exact increments (Theorem 5.2)**: unconditional zero duality gap and
   primal-dual attainment for polyhedral proper cones
   (`ConicLinearProgram.conicDualOptVal_eq_conicPrimalOptVal_of_isPolyhedralProperCone`,
   `ConicLinearProgram.exists_solutions_and_optVal_eq_of_isPolyhedralProperCone`), Gauvin's
   exact small-step increment formula on `ProperCone.nonnegOrthant (Fin k)`
   (`ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq`), and its
   extension to arbitrary polyhedral proper cones `K` via `K* = Bᵀ(ℝ^k_+)`
   (`ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone`).

## Main declarations

- `ConicLinearProgram.IsConicPrimalStrictlyFeasible.exists_pos_forall_Icc_add_smul`,
  `ConicLinearProgram.le_rhsValueFun_add_smul`,
  `ConicLinearProgram.le_rhsValueFun_add_smul_conicDualSolutions`,
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_le`,
  `ConicLinearProgram.rhsValueFun_increment_bounds`.
- `ConicLinearProgram.conicDualOptVal_eq_conicPrimalOptVal_of_isPolyhedralProperCone`,
  `ConicLinearProgram.exists_solutions_and_optVal_eq_of_isPolyhedralProperCone`,
  `ConicLinearProgram.exists_solutions_and_optVal_eq_of_isPolyhedralProperCone_of_feasible`,
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq`,
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone`,
  `exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_conicDualSolutions_of_isPolyhedralProperCone`.

## Source correspondence

In `LuanKimYen_201215.tex`:
- Section 5, Theorem 5.1 (`\label{Thm1}`, and `\label{upper_ess}`,
  lines 329–381; note that lines 329 and 333 write `d ∈ ℝⁿ` as a typographical slip for `d ∈ ℝᵐ`,
  since `b + t d` and `dᵀ y` take `d` in the right-hand-side space `ℝᵐ`, matching line 402):
  `ConicLinearProgram.IsConicPrimalStrictlyFeasible.exists_pos_forall_Icc_add_smul`,
  `ConicLinearProgram.le_rhsValueFun_add_smul`,
  `ConicLinearProgram.le_rhsValueFun_add_smul_conicDualSolutions`,
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_le`,
  `ConicLinearProgram.rhsValueFun_increment_bounds`.
- Section 5, Theorem 5.2 proof, lines 402–403 and 415–418 (polyhedral conic strong duality and
  attainment of primal/dual solutions when `φ(b)` is finite):
  `ConicLinearProgram.conicDualOptVal_eq_conicPrimalOptVal_of_isPolyhedralProperCone`,
  `ConicLinearProgram.exists_solutions_and_optVal_eq_of_isPolyhedralProperCone`,
  `ConicLinearProgram.exists_solutions_and_optVal_eq_of_isPolyhedralProperCone_of_feasible`.
- Section 5, Remark 5.3, lines 421–422 (Gauvin's Theorem 1 for `K = ℝ^k_+`):
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq`.
- Section 5, Theorem 5.2 (`\label{PCC_Case}` and `\label{eq_ess}`, lines 386–419; line 386
  likewise writes `d ∈ ℝⁿ` for `d ∈ ℝᵐ`, as used explicitly on line 402):
  `ConicLinearProgram.exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone`,
  `exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_conicDualSolutions_of_isPolyhedralProperCone`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_09330.ConicLinearProgram

/-! ### Private `EReal` and Euclidean linear-algebra helpers -/

private lemma coe_add_coe_mul_sSup_le {r t : ℝ} (ht : 0 < t) {s : Set EReal} {v : EReal}
    (h : ∀ z ∈ s, (r : EReal) + (t : EReal) * z ≤ v) :
    (r : EReal) + (t : EReal) * sSup s ≤ v := by
  induction v with
  | top => exact le_top
  | bot =>
    have hs_bot : sSup s = ⊥ := by
      refine eq_bot_iff.mpr (sSup_le fun z hz ↦ ?_)
      induction z with
      | bot => exact le_rfl
      | coe x =>
        have hzx := h (x : EReal) hz
        rw [← EReal.coe_mul, ← EReal.coe_add] at hzx
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) hzx)
      | top =>
        have hzt := h ⊤ hz
        rw [EReal.coe_mul_top_of_pos ht, EReal.coe_add_top] at hzt
        exact hzt
    rw [hs_bot, EReal.coe_mul_bot_of_pos ht, EReal.add_bot]
  | coe u =>
    have hs_le : sSup s ≤ (((u - r) / t : ℝ) : EReal) := by
      refine sSup_le fun z hz ↦ ?_
      induction z with
      | bot => exact bot_le
      | coe x =>
        have hzx := h (x : EReal) hz
        rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzx
        exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ ht).mpr (by linarith))
      | top =>
        have hzt := h ⊤ hz
        rw [EReal.coe_mul_top_of_pos ht, EReal.coe_add_top] at hzt
        exact False.elim (not_le_of_gt (EReal.coe_lt_top u) hzt)
    have hmul :
        (t : EReal) * sSup s ≤ (t : EReal) * (((u - r) / t : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hs_le (EReal.coe_nonneg.mpr ht.le)
    refine (add_le_add le_rfl hmul).trans_eq ?_
    rw [← EReal.coe_mul, ← EReal.coe_add, mul_div_cancel₀ _ ht.ne', add_sub_cancel]

private lemma le_rhsValueFun_add_smul_of_ne_bot_of_ne_top
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hbot : rhsValueFun K A c b ≠ ⊥) (htop : rhsValueFun K A c b ≠ ⊤)
    (d : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    rhsValueFun K A c b +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
            {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b}) ≤
      rhsValueFun K A c (b + t • d) := by
  set r : ℝ := (rhsValueFun K A c b).toReal
  have hr : rhsValueFun K A c b = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hr]
  refine coe_add_coe_mul_sSup_le ht ?_
  rintro _ ⟨y, ⟨hyFeas, hyEq⟩, rfl⟩
  rw [EReal.coe_eq_coe_iff] at hyEq
  have hinner : inner ℝ (b + t • d) y = r + t * inner ℝ d y := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hyEq]
  rw [← EReal.coe_mul, ← EReal.coe_add, ← hinner, rhsValueFun_apply]
  exact (le_conicDualOptVal_of_mem hyFeas).trans
    (conicDualOptVal_le_conicPrimalOptVal K A (b + t • d) c)

private lemma dualFeasible_inter_rhsValueFun_eq_conicDualSolutions
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (heq : conicDualOptVal K A b c = conicPrimalOptVal K A b c) :
    {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b} =
      conicDualSolutions K A b c := by
  ext y
  rw [Set.mem_sep_iff, mem_conicDualSolutions_iff, rhsValueFun_apply, heq]

private lemma euclidean_inner_eq_dotProduct {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_transpose_right {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u ((Aᵀ).toEuclideanLin v) = inner ℝ (A.toEuclideanLin u) v := by
  have hadj : (Aᵀ).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma toEuclideanLin_mul_apply {k m n : ℕ}
    (B : Matrix (Fin k) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (B * A).toEuclideanLin x = B.toEuclideanLin (A.toEuclideanLin x) := by
  ext i
  change ((B * A) *ᵥ x.ofLp) i = (B *ᵥ (A *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-! ### Section 5, Theorem 5.1: Conic increment bounds under primal strict feasibility -/

/-- Stability of primal strict feasibility along a ray: if `(P)` is strictly feasible at `b`, then
for every perturbation direction `d ∈ ℝᵐ` there exists `τ > 0` such that `(P_{b + t • d})` remains
strictly feasible for all `t ∈ [0, τ]`. -/
theorem IsConicPrimalStrictlyFeasible.exists_pos_forall_Icc_add_smul
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ > 0, ∀ t ∈ Set.Icc (0 : ℝ) τ, IsConicPrimalStrictlyFeasible K A (b + t • d) := by
  rw [isConicPrimalStrictlyFeasible_iff] at hP
  obtain ⟨x₀, hx₀⟩ := hP
  rw [coneGt_iff] at hx₀
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ A.toEuclideanLin x₀ - (b + t • d)
  have hg_cont : Continuous g :=
    continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin m))) := by
    simpa [g] using hx₀
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hg0 |> hg_cont.continuousAt.preimage_mem_nhds)
  refine ⟨ε / 2, half_pos hε, fun t ht ↦ isConicPrimalStrictlyFeasible_iff.mpr ⟨x₀, ?_⟩⟩
  rw [coneGt_iff]
  change g t ∈ interior (K : Set (EuclideanSpace ℝ (Fin m)))
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2]

/-- **Theorem 5.1 (global lower increment bound, `\label{Thm1}` / `\label{lower_ineq}`)**: if `(P)`
is strictly feasible and `⊥ < conicPrimalOptVal K A b c`, then for every perturbation direction
`d ∈ ℝᵐ` (written `d ∈ ℝⁿ` by a typographical slip in line 329 of the paper) and every `t > 0`,
`φ(b) + t sup {⟪d, y⟫_ℝ | y ∈ ℱ(D), ⟪b, y⟫_ℝ = φ(b)} ≤ φ(b + t • d)`. -/
theorem le_rhsValueFun_add_smul
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c)
    (d : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    rhsValueFun K A c b +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
            {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b}) ≤
      rhsValueFun K A c (b + t • d) := by
  have htop : rhsValueFun K A c b ≠ ⊤ := by
    rw [rhsValueFun_apply]
    exact (conicPrimalOptVal_lt_top_of_nonempty hP.conicPrimalFeasible_nonempty).ne
  have hne_bot : rhsValueFun K A c b ≠ ⊥ := by
    rw [rhsValueFun_apply]
    exact hbot.ne'
  exact le_rhsValueFun_add_smul_of_ne_bot_of_ne_top hne_bot htop d ht

/-- **Theorem 5.1 (global lower increment bound in terms of `conicDualSolutions`)**: under primal
strict feasibility and `⊥ < conicPrimalOptVal K A b c`, strong duality identifies
`{y ∈ ℱ(D) | ⟪b, y⟫_ℝ = φ(b)}` with `𝒮(D) = conicDualSolutions K A b c`, yielding
`φ(b) + t sup_{y ∈ 𝒮(D)} ⟪d, y⟫_ℝ ≤ φ(b + t • d)` for all `d ∈ ℝᵐ` and `t > 0`. -/
theorem le_rhsValueFun_add_smul_conicDualSolutions
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c)
    (d : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    rhsValueFun K A c b +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ d y : EReal)) '' conicDualSolutions K A b c) ≤
      rhsValueFun K A c (b + t • d) := by
  obtain ⟨-, heq⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  rw [← dualFeasible_inter_rhsValueFun_eq_conicDualSolutions heq]
  exact le_rhsValueFun_add_smul hP hbot d ht

/-- **Theorem 5.1 (local upper increment bound)**: if `(P)` is strictly
feasible and `⊥ < conicPrimalOptVal K A b c`, then for every perturbation direction `d ∈ ℝᵐ`
(written `d ∈ ℝⁿ` by a typographical slip in line 333 of the paper) there exists `τ > 0` such that
`φ(b + t • d) ≤ φ(b) + t sup {⟪d, y⟫_ℝ | y ∈ ℱ(D)}` for all `t ∈ (0, τ]`. -/
theorem exists_pos_forall_Ioc_rhsValueFun_add_smul_le
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      rhsValueFun K A c (b + t • d) ≤
        rhsValueFun K A c b +
          (t : EReal) *
            sSup ((fun y ↦ (inner ℝ d y : EReal)) '' conicDualFeasible K A c) := by
  obtain ⟨⟨y₀, hy₀⟩, heq_b⟩ :=
    exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  rw [mem_conicDualSolutions_iff] at hy₀
  have hD_ne : (conicDualFeasible K A c).Nonempty := ⟨y₀, hy₀.1⟩
  obtain ⟨τ, hτ_pos, hP_t⟩ := hP.exists_pos_forall_Icc_add_smul d
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  have hbot_t : ⊥ < conicPrimalOptVal K A (b + t • d) c :=
    (bot_lt_conicDualOptVal_of_nonempty hD_ne).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A (b + t • d) c)
  obtain ⟨-, heq_t⟩ :=
    exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible
      (hP_t t ⟨ht.1.le, ht.2⟩) hbot_t
  rw [rhsValueFun_apply, ← heq_t, rhsValueFun_apply, ← heq_b]
  refine conicDualOptVal_le_iff.mpr fun y hy ↦ ?_
  have hinner : inner ℝ (b + t • d) y = inner ℝ b y + t * inner ℝ d y := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [hinner, EReal.coe_add, EReal.coe_mul]
  exact add_le_add (le_conicDualOptVal_of_mem hy)
    (mul_le_mul_of_nonneg_left (le_sSup ⟨y, hy, rfl⟩) (EReal.coe_nonneg.mpr ht.1.le))

/-- **Theorem 5.1 (combined two-sided increment bounds)**: if `(P)` is strictly
feasible and `⊥ < conicPrimalOptVal K A b c`, then for every `d ∈ ℝᵐ` there exists `τ > 0` such
that both the dual-solution lower estimate and the dual-feasible upper estimate hold on `(0, τ]`. -/
theorem rhsValueFun_increment_bounds
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hbot : ⊥ < conicPrimalOptVal K A b c)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      rhsValueFun K A c b +
          (t : EReal) *
            sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
              {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b}) ≤
        rhsValueFun K A c (b + t • d) ∧
      rhsValueFun K A c (b + t • d) ≤
        rhsValueFun K A c b +
          (t : EReal) *
            sSup ((fun y ↦ (inner ℝ d y : EReal)) '' conicDualFeasible K A c) := by
  obtain ⟨τ, hτ, hup⟩ := exists_pos_forall_Ioc_rhsValueFun_add_smul_le hP hbot d
  exact ⟨τ, hτ, fun t ht ↦ ⟨le_rhsValueFun_add_smul hP hbot d ht.1, hup t ht⟩⟩

/-! ### Nonnegative-orthant and polyhedral strong duality -/

private lemma mem_conicPrimalFeasible_nonnegOrthant_iff
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) M b₀ ↔
      ∀ i : Fin k, b₀.ofLp i ≤ (M *ᵥ x.ofLp) i := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, ProperCone.mem_nonnegOrthant_iff]
  refine forall_congr' fun i ↦ ?_
  change 0 ≤ (M *ᵥ x.ofLp) i - b₀.ofLp i ↔ _
  rw [sub_nonneg]

private lemma mem_conicPrimalFeasible_nonnegOrthant_iff_isDualFeasible
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) M b₀ ↔
      LinearProgramming.IsDualFeasible Mᵀ (-b₀.ofLp) (-x.ofLp) := by
  rw [mem_conicPrimalFeasible_nonnegOrthant_iff, LinearProgramming.isDualFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.transpose_transpose, Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]

private lemma mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin k)} :
    z ∈ conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c ↔
      LinearProgramming.IsPrimalFeasible Mᵀ c.ofLp z.ofLp := by
  rw [mem_conicDualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin k)).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff, LinearProgramming.isPrimalFeasible_iff]
  refine and_congr ?_ .rfl
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

private lemma exists_solutions_and_optVal_eq_of_nonnegOrthant_feasible
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin n)}
    (hP : (conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) M b₀).Nonempty)
    (hD : (conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c).Nonempty) :
    (conicPrimalSolutions (ProperCone.nonnegOrthant (Fin k)) M b₀ c).Nonempty ∧
      (conicDualSolutions (ProperCone.nonnegOrthant (Fin k)) M b₀ c).Nonempty ∧
      conicDualOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c =
        conicPrimalOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c := by
  obtain ⟨x₁, hx₁⟩ := hP
  obtain ⟨z₁, hz₁⟩ := hD
  have hz₁_lp : LinearProgramming.IsPrimalFeasible Mᵀ c.ofLp z₁.ofLp :=
    mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible.mp hz₁
  have hx₁_lp : LinearProgramming.IsDualFeasible Mᵀ (-b₀.ofLp) (-x₁.ofLp) :=
    mem_conicPrimalFeasible_nonnegOrthant_iff_isDualFeasible.mp hx₁
  obtain ⟨z_vec, y_vec, hz_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨z₁.ofLp, hz₁_lp⟩ ⟨-x₁.ofLp, hx₁_lp⟩
  let xBar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-y_vec)
  let zBar : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 z_vec
  have hxBar_feas : xBar ∈ conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) M b₀ := by
    rw [mem_conicPrimalFeasible_nonnegOrthant_iff_isDualFeasible]
    simpa [xBar] using hy_opt.isDualFeasible
  have hzBar_feas : zBar ∈ conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c :=
    mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible.mpr hz_opt.isPrimalFeasible
  have hinner_eq : inner ℝ b₀ zBar = inner ℝ c xBar := by
    rw [euclidean_inner_eq_dotProduct, euclidean_inner_eq_dotProduct]
    change b₀.ofLp ⬝ᵥ z_vec = c.ofLp ⬝ᵥ (-y_vec)
    rw [neg_dotProduct] at hEq
    rw [dotProduct_neg]
    linarith
  have hxBar_sol : xBar ∈ conicPrimalSolutions (ProperCone.nonnegOrthant (Fin k)) M b₀ c := by
    rw [mem_conicPrimalSolutions_iff_forall_le]
    exact ⟨hxBar_feas, fun x' hx' ↦
      hinner_eq ▸ inner_le_inner_of_feasible hx' hzBar_feas⟩
  have hzBar_sol : zBar ∈ conicDualSolutions (ProperCone.nonnegOrthant (Fin k)) M b₀ c := by
    rw [mem_conicDualSolutions_iff_forall_le]
    exact ⟨hzBar_feas, fun z' hz' ↦
      hinner_eq.symm ▸ inner_le_inner_of_feasible hxBar_feas hz'⟩
  have hval_eq :
      conicDualOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c =
        conicPrimalOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c := by
    rw [← (mem_conicDualSolutions_iff.mp hzBar_sol).2,
      ← (mem_conicPrimalSolutions_iff.mp hxBar_sol).2, hinner_eq]
  exact ⟨⟨xBar, hxBar_sol⟩, ⟨zBar, hzBar_sol⟩, hval_eq⟩

private lemma conicDualOptVal_eq_conicPrimalOptVal_nonnegOrthant
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin n)}
    (hfeas : (conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) M b₀).Nonempty ∨
      (conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c).Nonempty) :
    conicDualOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c =
      conicPrimalOptVal (ProperCone.nonnegOrthant (Fin k)) M b₀ c := by
  let K₀ := ProperCone.nonnegOrthant (Fin k)
  rcases hfeas with hP | hD
  · rcases eq_or_ne (conicPrimalOptVal K₀ M b₀ c) ⊥ with hbot | hbot
    · exact le_antisymm (conicDualOptVal_le_conicPrimalOptVal K₀ M b₀ c) (hbot ▸ bot_le)
    · have htop : conicPrimalOptVal K₀ M b₀ c ≠ ⊤ :=
        (conicPrimalOptVal_lt_top_of_nonempty hP).ne
      set r : ℝ := (conicPrimalOptVal K₀ M b₀ c).toReal
      have hr : conicPrimalOptVal K₀ M b₀ c = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      obtain ⟨x₁, hx₁⟩ := hP
      let A_sp : Matrix (Fin k) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i col ↦
        match col with
        | .inl j => M i j
        | .inr j => -M i j
      let c_sp : Fin n ⊕ Fin n → ℝ := Sum.elim c.ofLp (-c.ofLp)
      have hsp_mulVec : ∀ w : Fin n ⊕ Fin n → ℝ,
          A_sp *ᵥ w = M *ᵥ (fun j ↦ w (.inl j) - w (.inr j)) := fun w ↦ by
        ext i
        simp only [A_sp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
        ring
      have hsp_feas : ∃ w : Fin n ⊕ Fin n → ℝ,
          LinearProgramming.IsIneqPrimalFeasible A_sp b₀.ofLp w := by
        let w₁ : Fin n ⊕ Fin n → ℝ :=
          Sum.elim (fun j ↦ max (x₁.ofLp j) 0) (fun j ↦ max (-x₁.ofLp j) 0)
        have hw₁_diff : (fun j ↦ w₁ (.inl j) - w₁ (.inr j)) = x₁.ofLp := by
          ext j
          dsimp [w₁]
          rcases le_total 0 (x₁.ofLp j) with hj | hj
          · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
          · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
        refine ⟨w₁, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
        · rw [hsp_mulVec, hw₁_diff]
          exact mem_conicPrimalFeasible_nonnegOrthant_iff.mp hx₁ i
        · rintro (j | j) <;> exact le_max_right _ _
      have hsp_bdd :
          BddBelow
            ((c_sp ⬝ᵥ ·) '' {w | LinearProgramming.IsIneqPrimalFeasible A_sp b₀.ofLp w}) := by
        refine ⟨r, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        rw [Set.mem_ofPred_eq, LinearProgramming.isIneqPrimalFeasible_iff] at hw
        have hx_feas :
            WithLp.toLp 2 (fun j ↦ w (.inl j) - w (.inr j)) ∈
              conicPrimalFeasible K₀ M b₀ := by
          rw [mem_conicPrimalFeasible_nonnegOrthant_iff]
          intro i
          simpa [hsp_mulVec] using hw.1 i
        have hle := conicPrimalOptVal_le_of_mem (c := c) hx_feas
        rw [hr, EReal.coe_le_coe_iff, euclidean_inner_eq_dotProduct] at hle
        refine hle.trans_eq ?_
        simp only [c_sp, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
        ring
      obtain ⟨_, z_vec, -, hz_opt, -⟩ :=
        LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
          hsp_feas hsp_bdd
      have hz_dual := hz_opt.isIneqDualFeasible
      rw [LinearProgramming.isIneqDualFeasible_iff] at hz_dual
      have hz_feas : WithLp.toLp 2 z_vec ∈ conicDualFeasible K₀ M c := by
        rw [mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible,
          LinearProgramming.isPrimalFeasible_iff]
        refine ⟨funext fun j ↦ le_antisymm ?_ ?_, hz_dual.2⟩
        · simpa [A_sp, c_sp, Matrix.mulVec, dotProduct] using hz_dual.1 (.inl j)
        · have hj := hz_dual.1 (.inr j)
          simp only [A_sp, c_sp, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.of_apply, Sum.elim_inr, Pi.neg_apply, neg_mul,
            Finset.sum_neg_distrib] at hj
          exact neg_le_neg_iff.mp hj
      exact (exists_solutions_and_optVal_eq_of_nonnegOrthant_feasible ⟨x₁, hx₁⟩ ⟨_, hz_feas⟩).2.2
  · rcases eq_or_ne (conicDualOptVal K₀ M b₀ c) ⊤ with htop | htop
    · exact le_antisymm (conicDualOptVal_le_conicPrimalOptVal K₀ M b₀ c) (htop.symm ▸ le_top)
    · have hbot : conicDualOptVal K₀ M b₀ c ≠ ⊥ :=
        (bot_lt_conicDualOptVal_of_nonempty hD).ne'
      set r : ℝ := (conicDualOptVal K₀ M b₀ c).toReal
      have hr : conicDualOptVal K₀ M b₀ c = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      obtain ⟨z₁, hz₁⟩ := hD
      have hlp_feas : ∃ z_vec : Fin k → ℝ, LinearProgramming.IsPrimalFeasible Mᵀ c.ofLp z_vec :=
        ⟨z₁.ofLp, mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible.mp hz₁⟩
      have hlp_bound :
          ∀ z_vec : Fin k → ℝ, LinearProgramming.IsPrimalFeasible Mᵀ c.ofLp z_vec →
            -r ≤ (-b₀.ofLp) ⬝ᵥ z_vec := by
        intro z_vec hz_vec
        have hz' : WithLp.toLp 2 z_vec ∈ conicDualFeasible K₀ M c :=
          mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible.mpr hz_vec
        have hle := le_conicDualOptVal_of_mem (b := b₀) hz'
        rw [hr, EReal.coe_le_coe_iff, euclidean_inner_eq_dotProduct] at hle
        rw [neg_dotProduct, neg_le_neg_iff]
        exact hle
      obtain ⟨y_vec, hy_dual, -⟩ :=
        LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hlp_feas hlp_bound
      have hx_feas : WithLp.toLp 2 (-y_vec) ∈ conicPrimalFeasible K₀ M b₀ := by
        rw [mem_conicPrimalFeasible_nonnegOrthant_iff_isDualFeasible]
        simpa using hy_dual
      exact (exists_solutions_and_optVal_eq_of_nonnegOrthant_feasible ⟨_, hx_feas⟩ ⟨z₁, hz₁⟩).2.2

private lemma conicPrimalFeasible_eq_of_matrix_rep
    {k m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i})
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    conicPrimalFeasible K A b =
      conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k)) (B * A) (B.toEuclideanLin b) := by
  ext x
  rw [mem_conicPrimalFeasible_iff, mem_conicPrimalFeasible_iff, coneGe_iff, coneGe_iff,
    ProperCone.mem_nonnegOrthant_iff, toEuclideanLin_mul_apply, ← map_sub]
  change x ∈ {x' | A.toEuclideanLin x' - b ∈ (K : Set (EuclideanSpace ℝ (Fin m)))} ↔ _
  rw [Set.mem_ofPred_eq, hK, Set.mem_ofPred_eq]

private lemma conicPrimalOptVal_eq_of_matrix_rep
    {k m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i})
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicPrimalOptVal K A b c =
      conicPrimalOptVal (ProperCone.nonnegOrthant (Fin k)) (B * A) (B.toEuclideanLin b) c := by
  rw [conicPrimalOptVal_def, conicPrimalOptVal_def, conicPrimalFeasible_eq_of_matrix_rep hK]

private lemma conicDualFeasible_eq_image_of_matrix_rep
    {k m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i})
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    conicDualFeasible K A c =
      (Bᵀ).toEuclideanLin ''
        conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) (B * A) c := by
  ext y
  rw [mem_conicDualFeasible_iff, Set.mem_image]
  change ((Aᵀ).toEuclideanLin y = c ∧
      y ∈ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m)))) ↔ _
  rw [innerDual_eq_image_transpose_nonneg hK, Set.mem_image]
  constructor
  · rintro ⟨hyA, z, hzK, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_conicDualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin k)).innerDual_eq]
    refine ⟨?_, hzK⟩
    rw [Matrix.transpose_mul, toEuclideanLin_mul_apply]
    exact hyA
  · rintro ⟨z, hz, rfl⟩
    rw [mem_conicDualFeasible_iff, (ProperCone.isSelfDual_nonnegOrthant (Fin k)).innerDual_eq] at hz
    refine ⟨?_, z, hz.2, rfl⟩
    rw [← toEuclideanLin_mul_apply, ← Matrix.transpose_mul]
    exact hz.1

private lemma conicDualOptVal_eq_of_matrix_rep
    {k m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {B : Matrix (Fin k) (Fin m) ℝ}
    (hK : (K : Set (EuclideanSpace ℝ (Fin m))) =
      {y | ∀ i : Fin k, 0 ≤ (B.toEuclideanLin y).ofLp i})
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    conicDualOptVal K A b c =
      conicDualOptVal (ProperCone.nonnegOrthant (Fin k)) (B * A) (B.toEuclideanLin b) c := by
  rw [conicDualOptVal_def, conicDualOptVal_def, conicDualFeasible_eq_image_of_matrix_rep hK,
    ← Set.image_comp]
  congr 1
  ext z
  simp [Function.comp_apply, inner_toEuclideanLin_transpose_right]

/-- **Polyhedral conic strong duality**: if `K` is a polyhedral proper cone and either `(P)` or
`(D)` is feasible, then `conicDualOptVal K A b c = conicPrimalOptVal K A b c` with no Slater
interiority assumption. -/
theorem conicDualOptVal_eq_conicPrimalOptVal_of_isPolyhedralProperCone
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hfeas : (conicPrimalFeasible K A b).Nonempty ∨
      (conicDualFeasible K A c).Nonempty) :
    conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
  rw [isPolyhedralProperCone_iff] at hK
  obtain ⟨k, B, hKB⟩ := hK
  rw [conicDualOptVal_eq_of_matrix_rep hKB, conicPrimalOptVal_eq_of_matrix_rep hKB]
  apply conicDualOptVal_eq_conicPrimalOptVal_nonnegOrthant
  rcases hfeas with hP | hD
  · rw [conicPrimalFeasible_eq_of_matrix_rep hKB] at hP
    exact Or.inl hP
  · rw [conicDualFeasible_eq_image_of_matrix_rep hKB] at hD
    exact Or.inr hD.of_image

/-- **Polyhedral conic strong duality and primal-dual attainment under mutual feasibility**: if `K`
is a polyhedral proper cone and both `(P)` and `(D)` are feasible, then both `𝒮(P)` and `𝒮(D)` are
nonempty and `conicDualOptVal K A b c = conicPrimalOptVal K A b c`. -/
theorem exists_solutions_and_optVal_eq_of_isPolyhedralProperCone_of_feasible
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hP : (conicPrimalFeasible K A b).Nonempty)
    (hD : (conicDualFeasible K A c).Nonempty) :
    (conicPrimalSolutions K A b c).Nonempty ∧
      (conicDualSolutions K A b c).Nonempty ∧
      conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
  rw [isPolyhedralProperCone_iff] at hK
  obtain ⟨k, B, hKB⟩ := hK
  have hP' :
      (conicPrimalFeasible (ProperCone.nonnegOrthant (Fin k))
        (B * A) (B.toEuclideanLin b)).Nonempty := by
    rwa [← conicPrimalFeasible_eq_of_matrix_rep hKB]
  have hD' :
      (conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) (B * A) c).Nonempty := by
    rw [conicDualFeasible_eq_image_of_matrix_rep hKB] at hD
    exact hD.of_image
  obtain ⟨⟨xBar, hxBar⟩, ⟨zBar, hzBar⟩, hval⟩ :=
    exists_solutions_and_optVal_eq_of_nonnegOrthant_feasible hP' hD'
  have hxBar_sol : xBar ∈ conicPrimalSolutions K A b c := by
    rw [mem_conicPrimalSolutions_iff, conicPrimalFeasible_eq_of_matrix_rep hKB,
      conicPrimalOptVal_eq_of_matrix_rep hKB]
    exact mem_conicPrimalSolutions_iff.mp hxBar
  have hyBar_sol : (Bᵀ).toEuclideanLin zBar ∈ conicDualSolutions K A b c := by
    rw [mem_conicDualSolutions_iff, conicDualFeasible_eq_image_of_matrix_rep hKB,
      conicDualOptVal_eq_of_matrix_rep hKB]
    rw [mem_conicDualSolutions_iff] at hzBar
    refine ⟨⟨zBar, hzBar.1, rfl⟩, ?_⟩
    rw [inner_toEuclideanLin_transpose_right]
    exact hzBar.2
  have hval_K : conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
    rw [conicDualOptVal_eq_of_matrix_rep hKB, conicPrimalOptVal_eq_of_matrix_rep hKB, hval]
  exact ⟨⟨xBar, hxBar_sol⟩, ⟨(Bᵀ).toEuclideanLin zBar, hyBar_sol⟩, hval_K⟩

/-- **Polyhedral conic strong duality and primal-dual attainment from finiteness of `φ(b)`**
(Section 5, Theorem 5.2 proof, lines 402–403): if `K` is a polyhedral proper cone and
`rhsValueFun K A c b` is finite (`≠ ⊥` and `≠ ⊤`), then both `(P)` and `(D)` possess optimal
solutions and `conicDualOptVal K A b c = conicPrimalOptVal K A b c`. -/
theorem exists_solutions_and_optVal_eq_of_isPolyhedralProperCone
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hbot : rhsValueFun K A c b ≠ ⊥)
    (htop : rhsValueFun K A c b ≠ ⊤) :
    (conicPrimalSolutions K A b c).Nonempty ∧
      (conicDualSolutions K A b c).Nonempty ∧
      conicDualOptVal K A b c = conicPrimalOptVal K A b c := by
  have hP : (conicPrimalFeasible K A b).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact htop (by rw [rhsValueFun_apply, conicPrimalOptVal_eq_top_of_empty hempty])
  have heq :=
    conicDualOptVal_eq_conicPrimalOptVal_of_isPolyhedralProperCone (c := c) hK (Or.inl hP)
  have hD : (conicDualFeasible K A c).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hbot (by rw [rhsValueFun_apply, ← heq, conicDualOptVal_eq_bot_of_empty hempty])
  exact exists_solutions_and_optVal_eq_of_isPolyhedralProperCone_of_feasible hK hP hD

/-! ### Section 5, Remark 5.3 & Theorem 5.2: Exact polyhedral small-step increments -/

/-- **Gauvin's linear programming right-hand-side increment formula (Section 5, Remark 5.3,
`K = ProperCone.nonnegOrthant (Fin k)`)**: if `φ(b₀)` is finite for the nonnegative-orthant linear
program `min {⟪c, x⟫_ℝ | M x ≥ b₀}`, then for every perturbation direction `d₀ ∈ ℝᵏ` there exists
`τ > 0` such that
`φ(b₀ + t • d₀) = φ(b₀) + t sup {⟪d₀, z⟫_ℝ | z ∈ ℱ(D), ⟪b₀, z⟫_ℝ = φ(b₀)}`
for all `t ∈ (0, τ]`. -/
theorem exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq
    {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {b₀ : EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin n)}
    (hbot : rhsValueFun (ProperCone.nonnegOrthant (Fin k)) M c b₀ ≠ ⊥)
    (htop : rhsValueFun (ProperCone.nonnegOrthant (Fin k)) M c b₀ ≠ ⊤)
    (d₀ : EuclideanSpace ℝ (Fin k)) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      rhsValueFun (ProperCone.nonnegOrthant (Fin k)) M c (b₀ + t • d₀) =
        rhsValueFun (ProperCone.nonnegOrthant (Fin k)) M c b₀ +
          (t : EReal) *
            sSup ((fun z ↦ (inner ℝ d₀ z : EReal)) ''
              {z ∈ conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c |
                (inner ℝ b₀ z : EReal) =
                  rhsValueFun (ProperCone.nonnegOrthant (Fin k)) M c b₀}) := by
  let K₀ := ProperCone.nonnegOrthant (Fin k)
  set r : ℝ := (rhsValueFun K₀ M c b₀).toReal
  have hr : rhsValueFun K₀ M c b₀ = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  obtain ⟨⟨xBar, hxBar_sol⟩, ⟨z₀, hz₀_sol⟩, hdualeq⟩ :=
    exists_solutions_and_optVal_eq_of_isPolyhedralProperCone
      (isPolyhedralProperCone_nonnegOrthant k) hbot htop
  rw [mem_conicPrimalSolutions_iff] at hxBar_sol
  have hxBar_obj : inner ℝ c xBar = r := by
    apply EReal.coe_eq_coe_iff.mp
    rw [hxBar_sol.2, ← rhsValueFun_apply, hr]
  let S₀ : Set (EuclideanSpace ℝ (Fin k)) :=
    {z ∈ conicDualFeasible K₀ M c | (inner ℝ b₀ z : EReal) = rhsValueFun K₀ M c b₀}
  let S : EReal := sSup ((fun z ↦ (inner ℝ d₀ z : EReal)) '' S₀)
  have hz₀_S₀ : z₀ ∈ S₀ := by
    dsimp only [S₀]
    rwa [dualFeasible_inter_rhsValueFun_eq_conicDualSolutions hdualeq]
  have hS_ne_bot : S ≠ ⊥ := by
    have hmem : ((inner ℝ d₀ z₀ : ℝ) : EReal) ∈ (fun z ↦ (inner ℝ d₀ z : EReal)) '' S₀ :=
      ⟨z₀, hz₀_S₀, rfl⟩
    exact ((EReal.bot_lt_coe (inner ℝ d₀ z₀)).trans_le (le_sSup hmem)).ne'
  rcases eq_or_ne S ⊤ with hS_top | hS_ne_top
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hlow := le_rhsValueFun_add_smul_of_ne_bot_of_ne_top hbot htop d₀ ht.1
    change rhsValueFun K₀ M c b₀ + (t : EReal) * S ≤
      rhsValueFun K₀ M c (b₀ + t • d₀) at hlow
    have hrhs_top : rhsValueFun K₀ M c b₀ + (t : EReal) * S = ⊤ := by
      rw [hr, hS_top, EReal.coe_mul_top_of_pos ht.1, EReal.coe_add_top]
    exact le_antisymm (hrhs_top ▸ le_top) hlow
  · set σ : ℝ := S.toReal
    have hS : S = (σ : EReal) := (EReal.coe_toReal hS_ne_top hS_ne_bot).symm
    let H : Matrix (Fin n ⊕ Unit) (Fin k) ℝ := Matrix.of fun row i ↦
      match row with
      | .inl j => M i j
      | .inr () => b₀.ofLp i
    let rhs : Fin n ⊕ Unit → ℝ := Sum.elim c.ofLp (fun _ ↦ r)
    have hH_iff : ∀ u : Fin k → ℝ,
        LinearProgramming.IsPrimalFeasible H rhs u ↔ WithLp.toLp 2 u ∈ S₀ := by
      intro u
      rw [LinearProgramming.isPrimalFeasible_iff]
      have hS₀_mem :
          WithLp.toLp 2 u ∈ S₀ ↔
            (Mᵀ *ᵥ u = c.ofLp ∧ ∀ i : Fin k, 0 ≤ u i) ∧ b₀.ofLp ⬝ᵥ u = r := by
        change (WithLp.toLp 2 u ∈ conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) M c ∧
            (inner ℝ b₀ (WithLp.toLp 2 u) : EReal) = rhsValueFun K₀ M c b₀) ↔ _
        rw [mem_conicDualFeasible_nonnegOrthant_iff_isPrimalFeasible,
          LinearProgramming.isPrimalFeasible_iff, hr, EReal.coe_eq_coe_iff,
          euclidean_inner_eq_dotProduct]
      rw [hS₀_mem]
      refine ⟨fun ⟨hHu, hu0⟩ ↦ ⟨⟨funext fun j ↦ ?_, hu0⟩, ?_⟩,
        fun ⟨⟨hMu, hu0⟩, hbu⟩ ↦ ⟨funext ?_, hu0⟩⟩
      · have hj := congrFun hHu (.inl j)
        simpa [H, rhs, Matrix.mulVec, dotProduct] using hj
      · have hunit := congrFun hHu (.inr ())
        simpa [H, rhs, Matrix.mulVec, dotProduct] using hunit
      · rintro (j | ⟨⟩)
        · simpa [H, rhs, Matrix.mulVec, dotProduct] using congrFun hMu j
        · simpa [H, rhs, Matrix.mulVec, dotProduct] using hbu
    have hH_feas : ∃ u : Fin k → ℝ, LinearProgramming.IsPrimalFeasible H rhs u :=
      ⟨z₀.ofLp, (hH_iff z₀.ofLp).mpr hz₀_S₀⟩
    have hH_bound : ∀ u : Fin k → ℝ,
        LinearProgramming.IsPrimalFeasible H rhs u → -σ ≤ (-d₀.ofLp) ⬝ᵥ u := by
      intro u hu
      have hu_S₀ : WithLp.toLp 2 u ∈ S₀ := (hH_iff u).mp hu
      have hmem : ((inner ℝ d₀ (WithLp.toLp 2 u) : ℝ) : EReal) ∈
          (fun z ↦ (inner ℝ d₀ z : EReal)) '' S₀ := ⟨_, hu_S₀, rfl⟩
      have hle : (inner ℝ d₀ (WithLp.toLp 2 u) : EReal) ≤ S := le_sSup hmem
      rw [hS, EReal.coe_le_coe_iff, euclidean_inner_eq_dotProduct] at hle
      rw [neg_dotProduct, neg_le_neg_iff]
      exact hle
    obtain ⟨v, hv_dual, hv_val⟩ :=
      LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hH_feas hH_bound
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ -v (.inl j))
    let μ : ℝ := -v (.inr ())
    have hd₀_le : ∀ i : Fin k, d₀.ofLp i ≤ (M *ᵥ w.ofLp) i + μ * b₀.ofLp i := by
      intro i
      have hi := hv_dual.le i
      simp only [H, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.neg_apply] at hi
      have hMw : (M *ᵥ w.ofLp) i = -(∑ j : Fin n, M i j * v (.inl j)) := by
        simp [w, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      have hμb : μ * b₀.ofLp i = -(b₀.ofLp i * v (.inr ())) := by
        dsimp [μ]; ring
      linarith
    have hw_obj : inner ℝ c w + μ * r ≤ σ := by
      simp only [rhs, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr] at hv_val
      have hcw : inner ℝ c w = -(∑ j : Fin n, c.ofLp j * v (.inl j)) := by
        rw [euclidean_inner_eq_dotProduct]
        simp [w, dotProduct, mul_neg, Finset.sum_neg_distrib]
      have hμr : μ * r = -(r * v (.inr ())) := by
        dsimp [μ]; ring
      linarith
    have hden_pos : 0 < |μ| + 1 := by positivity
    refine ⟨1 / (|μ| + 1), div_pos one_pos hden_pos, fun t ht ↦ ?_⟩
    apply le_antisymm
    · have ht_mul : t * (|μ| + 1) ≤ 1 := (le_div_iff₀ hden_pos).mp ht.2
      have h1tμ : 0 ≤ 1 + t * μ := by
        have hneg : t * (-μ) ≤ t * |μ| :=
          mul_le_mul_of_nonneg_left (neg_le_abs μ) ht.1.le
        linarith [ht.1]
      let xt : EuclideanSpace ℝ (Fin n) := (1 + t * μ) • xBar + t • w
      have hxt_feas : xt ∈ conicPrimalFeasible K₀ M (b₀ + t • d₀) := by
        rw [mem_conicPrimalFeasible_nonnegOrthant_iff]
        intro i
        have hxBar_i := mem_conicPrimalFeasible_nonnegOrthant_iff.mp hxBar_sol.1 i
        have h1 : (1 + t * μ) * b₀.ofLp i ≤ (1 + t * μ) * (M *ᵥ xBar.ofLp) i :=
          mul_le_mul_of_nonneg_left hxBar_i h1tμ
        have h2 : t * d₀.ofLp i ≤ t * ((M *ᵥ w.ofLp) i + μ * b₀.ofLp i) :=
          mul_le_mul_of_nonneg_left (hd₀_le i) ht.1.le
        have hMxt :
            (M *ᵥ xt.ofLp) i = (1 + t * μ) * (M *ᵥ xBar.ofLp) i + t * (M *ᵥ w.ofLp) i := by
          change (M *ᵥ ((1 + t * μ) • xBar.ofLp + t • w.ofLp)) i = _
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hbd : (b₀ + t • d₀).ofLp i = b₀.ofLp i + t * d₀.ofLp i := by simp
        linarith
      have hxt_obj : inner ℝ c xt ≤ r + t * σ := by
        have hlin : inner ℝ c xt = r + t * (inner ℝ c w + μ * r) := by
          dsimp [xt]
          rw [inner_add_right, inner_smul_right, inner_smul_right, hxBar_obj]
          ring
        have hmul : t * (inner ℝ c w + μ * r) ≤ t * σ :=
          mul_le_mul_of_nonneg_left hw_obj ht.1.le
        linarith
      rw [rhsValueFun_apply]
      refine (conicPrimalOptVal_le_of_mem hxt_feas).trans ?_
      change (inner ℝ c xt : EReal) ≤ rhsValueFun K₀ M c b₀ + (t : EReal) * S
      rw [hr, hS, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hxt_obj
    · exact le_rhsValueFun_add_smul_of_ne_bot_of_ne_top hbot htop d₀ ht.1

/-- **Theorem 5.2 (`\label{PCC_Case}` / `\label{eq_ess}`)**: if `K` is a polyhedral proper cone and
`φ(b) = rhsValueFun K A c b` is finite (`≠ ⊥` and `≠ ⊤`), then for every perturbation direction
`d ∈ ℝᵐ` (written `d ∈ ℝⁿ` by a typographical slip in line 386 of the paper, and `d ∈ ℝᵐ` on
line 402) there exists `τ > 0` such that
`φ(b + t • d) = φ(b) + t sup {⟪d, y⟫_ℝ | y ∈ ℱ(D), ⟪b, y⟫_ℝ = φ(b)}`
for all `t ∈ (0, τ]`. -/
theorem exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hbot : rhsValueFun K A c b ≠ ⊥)
    (htop : rhsValueFun K A c b ≠ ⊤)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      rhsValueFun K A c (b + t • d) =
        rhsValueFun K A c b +
          (t : EReal) *
            sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
              {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b}) := by
  rw [isPolyhedralProperCone_iff] at hK
  obtain ⟨k, B, hKB⟩ := hK
  have hval_eq : ∀ b' : EuclideanSpace ℝ (Fin m),
      rhsValueFun K A c b' =
        rhsValueFun (ProperCone.nonnegOrthant (Fin k)) (B * A) c (B.toEuclideanLin b') := by
    intro b'
    rw [rhsValueFun_apply, rhsValueFun_apply, conicPrimalOptVal_eq_of_matrix_rep hKB]
  have hbot' :
      rhsValueFun (ProperCone.nonnegOrthant (Fin k)) (B * A) c (B.toEuclideanLin b) ≠ ⊥ := by
    rwa [← hval_eq b]
  have htop' :
      rhsValueFun (ProperCone.nonnegOrthant (Fin k)) (B * A) c (B.toEuclideanLin b) ≠ ⊤ := by
    rwa [← hval_eq b]
  obtain ⟨τ, hτ_pos, hτ_eq⟩ :=
    exists_pos_forall_Ioc_rhsValueFun_nonnegOrthant_add_smul_eq
      hbot' htop' (B.toEuclideanLin d)
  have hset_eq :
      ((fun y ↦ (inner ℝ d y : EReal)) ''
          {y ∈ conicDualFeasible K A c | (inner ℝ b y : EReal) = rhsValueFun K A c b}) =
        ((fun z ↦ (inner ℝ (B.toEuclideanLin d) z : EReal)) ''
          {z ∈ conicDualFeasible (ProperCone.nonnegOrthant (Fin k)) (B * A) c |
            (inner ℝ (B.toEuclideanLin b) z : EReal) =
              rhsValueFun (ProperCone.nonnegOrthant (Fin k)) (B * A) c (B.toEuclideanLin b)}) := by
    ext α
    simp only [Set.mem_image, Set.mem_sep_iff]
    constructor
    · rintro ⟨y, ⟨hyFeas, hyVal⟩, rfl⟩
      rw [conicDualFeasible_eq_image_of_matrix_rep hKB] at hyFeas
      obtain ⟨z, hzFeas, rfl⟩ := hyFeas
      refine ⟨z, ⟨hzFeas, ?_⟩, ?_⟩
      · rw [← inner_toEuclideanLin_transpose_right, hyVal, hval_eq b]
      · rw [inner_toEuclideanLin_transpose_right]
    · rintro ⟨z, ⟨hzFeas, hzVal⟩, rfl⟩
      refine ⟨(Bᵀ).toEuclideanLin z, ⟨?_, ?_⟩, ?_⟩
      · rw [conicDualFeasible_eq_image_of_matrix_rep hKB]
        exact ⟨z, hzFeas, rfl⟩
      · rw [inner_toEuclideanLin_transpose_right, hzVal, ← hval_eq b]
      · rw [inner_toEuclideanLin_transpose_right]
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  rw [hval_eq (b + t • d), map_add, map_smul, hset_eq, hval_eq b]
  exact hτ_eq t ht

/-- **Theorem 5.2 in terms of `conicDualSolutions`**: if `K` is a polyhedral
proper cone and `φ(b) = rhsValueFun K A c b` is finite (`≠ ⊥` and `≠ ⊤`), then for every
perturbation direction `d ∈ ℝᵐ` there exists `τ > 0` such that
`φ(b + t • d) = φ(b) + t sup_{y ∈ 𝒮(D)} ⟪d, y⟫_ℝ` for all `t ∈ (0, τ]`. -/
theorem exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_conicDualSolutions_of_isPolyhedralProperCone
    {m n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hbot : rhsValueFun K A c b ≠ ⊥)
    (htop : rhsValueFun K A c b ≠ ⊤)
    (d : EuclideanSpace ℝ (Fin m)) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      rhsValueFun K A c (b + t • d) =
        rhsValueFun K A c b +
          (t : EReal) *
            sSup ((fun y ↦ (inner ℝ d y : EReal)) '' conicDualSolutions K A b c) := by
  obtain ⟨-, -, heq⟩ := exists_solutions_and_optVal_eq_of_isPolyhedralProperCone hK hbot htop
  rw [← dualFeasible_inter_rhsValueFun_eq_conicDualSolutions heq]
  exact exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone hK hbot htop d

end Papers.arxiv_2012_09330.ConicLinearProgram
