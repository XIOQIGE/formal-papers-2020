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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2012_09330.Preliminaries

/-!
# Three-Dimensional Ice Cream Cone Examples in Parametric Conic Linear Programming

This module formalizes the three-dimensional Lorentz ice cream cone `K ⊂ ℝ³` and all concrete
parametric conic linear programming examples from `arXiv:2012.09330v1`:

1. **Three-dimensional ice cream cone (`iceCreamCone3`)**: the proper cone
   `{y ∈ ℝ³ | √(y₀² + y₁²) ≤ y₂}` in `EuclideanSpace ℝ (Fin 3)`, bridged via the explicit linear
   isometric equivalence `ConicLinearProgram.iceCreamEquivSOC` to
   `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` to obtain its interior characterization,
   Hilbert self-duality `K* = K`, and non-polyhedrality
   `ConicLinearProgram.not_isPolyhedralProperCone_iceCreamCone3`.
2. **Right-hand-side perturbation with exact directional increment**: full
   primal-dual feasible sets, optimal solution singletons, perturbed optimal value formula
   `φ(b + t • d) = |1 - t d₀| + t d₂`, and comparison of the lower dual-solution increment bound
   and upper dual-feasible increment bound.
3. **Strict two-sided increment gap under right-hand-side perturbation (Section 5, second
   example)**: strict primal feasibility, closed-interval perturbed feasible sets
   `[-√(2t + 1), √(2t + 1)]`, perturbed optimal value `φ(b + t • d) = -√(2t + 1)`, dual feasible
   and optimal sets, strict inequalities `-1 - t < φ(b + t • d) < -1` for all `t > 0`, and
   refutation of the transposed increment formulas printed in the preprint.
4. **Objective perturbation with strict two-sided increment bounds**: explicit
   perturbed objective value `ψ(c + t • h) = √(1 - t²)` for `t ∈ (0, 1)`, infinite lower primal
   increment bound `⊥`, constant upper primal-solution increment bound `1`, and strict two-sided
   separation `⊥ < ψ(c + t • h) < 1` on `(0, 1)`.
5. **Joint intended-domain non-vacuity**: simultaneous verification on `(iceCreamCone3,
   exam4Matrix, exam4Rhs, exam4Obj)` of non-polyhedrality, primal and dual strict feasibility,
   nonempty primal and dual optimal solution sets, and finiteness of the common optimal value.

## Main declarations

- `ConicLinearProgram.iceCreamEquivSOC`, `ConicLinearProgram.iceCreamCone3`,
  `ConicLinearProgram.mem_iceCreamCone3_iff`,
  `ConicLinearProgram.mem_interior_iceCreamCone3_iff`,
  `ConicLinearProgram.innerDual_iceCreamCone3`,
  `ConicLinearProgram.not_isPolyhedralProperCone_iceCreamCone3`.
- `ConicLinearProgram.exam4Matrix`, `ConicLinearProgram.exam4Rhs`, `ConicLinearProgram.exam4Obj`,
  `ConicLinearProgram.mem_conicPrimalFeasible_exam4_iff`,
  `ConicLinearProgram.rhsValueFun_exam4`, `ConicLinearProgram.conicPrimalSolutions_exam4`,
  `ConicLinearProgram.mem_conicDualFeasible_exam4_iff`,
  `ConicLinearProgram.conicDualSolutions_exam4`,
  `ConicLinearProgram.rhsValueFun_exam4_add_smul`,
  `ConicLinearProgram.rhsValueFun_exam4_add_smul_of_pos`,
  `ConicLinearProgram.exam4_lower_increment_eq`,
  `ConicLinearProgram.exam4_upper_increment_eq`.
- `ConicLinearProgram.exam5Matrix`, `ConicLinearProgram.exam5Rhs`, `ConicLinearProgram.exam5Obj`,
  `ConicLinearProgram.exam5Dir`, `ConicLinearProgram.isConicPrimalStrictlyFeasible_exam5`,
  `ConicLinearProgram.rhsValueFun_exam5`,
  `ConicLinearProgram.mem_conicPrimalFeasible_exam5_add_smul_iff`,
  `ConicLinearProgram.rhsValueFun_exam5_add_smul`,
  `ConicLinearProgram.mem_conicDualFeasible_exam5_iff`,
  `ConicLinearProgram.conicDualSolutions_exam5`,
  `ConicLinearProgram.sSup_conicDualFeasible_exam5`,
  `ConicLinearProgram.exam5_upper_increment_eq`,
  `ConicLinearProgram.sSup_conicDualSolutions_exam5`,
  `ConicLinearProgram.exam5_lower_increment_eq`,
  `ConicLinearProgram.exam5_strict_increment_bounds`,
  `ConicLinearProgram.exam5_transposed_bounds_false`,
  `ConicLinearProgram.exam5_transposed_bounds_false_half`.
- `ConicLinearProgram.exam6Dir`, `ConicLinearProgram.objValueFun_exam4`,
  `ConicLinearProgram.objValueFun_exam4_add_smul_exam6Dir`,
  `ConicLinearProgram.sInf_conicPrimalFeasible_exam6Dir`,
  `ConicLinearProgram.exam6_lower_increment_eq`,
  `ConicLinearProgram.sInf_conicPrimalSolutions_exam6Dir`,
  `ConicLinearProgram.exam6_upper_increment_eq`,
  `ConicLinearProgram.exam6_strict_increment_bounds`.
- `ConicLinearProgram.exam4_joint_intended_domain_nonvacuity`.

## Source correspondence

In `LuanKimYen_201215.tex`:
- Section 5, line 427 (3D ice cream cone `K` and `K* = K`):
  `ConicLinearProgram.iceCreamEquivSOC`, `ConicLinearProgram.iceCreamCone3`,
  `ConicLinearProgram.mem_iceCreamCone3_iff`,
  `ConicLinearProgram.mem_interior_iceCreamCone3_iff`,
  `ConicLinearProgram.innerDual_iceCreamCone3`,
  `ConicLinearProgram.not_isPolyhedralProperCone_iceCreamCone3`.
- `\label{Exam4}` and `\label{exam_feasible_region}` (Section 5, lines 426–447):
  `ConicLinearProgram.exam4Matrix`, `ConicLinearProgram.exam4Rhs`, `ConicLinearProgram.exam4Obj`,
  `ConicLinearProgram.mem_conicPrimalFeasible_exam4_iff`,
  `ConicLinearProgram.isConicPrimalStrictlyFeasible_exam4`,
  `ConicLinearProgram.rhsValueFun_exam4`, `ConicLinearProgram.conicPrimalSolutions_exam4`,
  `ConicLinearProgram.mem_conicDualFeasible_exam4_iff`,
  `ConicLinearProgram.isConicDualStrictlyFeasible_exam4`,
  `ConicLinearProgram.conicDualSolutions_exam4`,
  `ConicLinearProgram.mem_conicPrimalFeasible_exam4_add_smul_iff`,
  `ConicLinearProgram.rhsValueFun_exam4_add_smul`,
  `ConicLinearProgram.rhsValueFun_exam4_add_smul_of_pos`,
  `ConicLinearProgram.sSup_conicDualSolutions_exam4`,
  `ConicLinearProgram.exam4_lower_increment_eq`,
  `ConicLinearProgram.sSup_conicDualFeasible_exam4`,
  `ConicLinearProgram.exam4_upper_increment_eq`,
  `ConicLinearProgram.exam4_joint_intended_domain_nonvacuity`.
- Section 5, lines 449–457 (second ice cream cone example):
  `ConicLinearProgram.exam5Matrix`, `ConicLinearProgram.exam5Rhs`, `ConicLinearProgram.exam5Obj`,
  `ConicLinearProgram.exam5Dir`, `ConicLinearProgram.isConicPrimalStrictlyFeasible_exam5`,
  `ConicLinearProgram.rhsValueFun_exam5`,
  `ConicLinearProgram.mem_conicPrimalFeasible_exam5_add_smul_iff`,
  `ConicLinearProgram.rhsValueFun_exam5_add_smul`,
  `ConicLinearProgram.mem_conicDualFeasible_exam5_iff`,
  `ConicLinearProgram.conicDualSolutions_exam5`,
  `ConicLinearProgram.sSup_conicDualFeasible_exam5`,
  `ConicLinearProgram.exam5_upper_increment_eq`,
  `ConicLinearProgram.sSup_conicDualSolutions_exam5`,
  `ConicLinearProgram.exam5_lower_increment_eq`,
  `ConicLinearProgram.exam5_strict_increment_bounds`,
  `ConicLinearProgram.exam5_transposed_bounds_false`,
  `ConicLinearProgram.exam5_transposed_bounds_false_half`.
- `\label{Exam6}` (Section 6, lines 592–599):
  `ConicLinearProgram.exam6Dir`, `ConicLinearProgram.objValueFun_exam4`,
  `ConicLinearProgram.objValueFun_exam4_add_smul_exam6Dir`,
  `ConicLinearProgram.sInf_conicPrimalFeasible_exam6Dir`,
  `ConicLinearProgram.exam6_lower_increment_eq`,
  `ConicLinearProgram.sInf_conicPrimalSolutions_exam6Dir`,
  `ConicLinearProgram.exam6_upper_increment_eq`,
  `ConicLinearProgram.exam6_strict_increment_bounds`.

## Formalization Notes

In `LuanKimYen_201215.tex` (`arXiv:2012.09330v1`), Section 5,
line 456 (the unlabelled example following `\label{Exam4}`), the right-hand sides `-1 - t` and
`-1` of the two increment formulas `φ(b) + t sup_{y ∈ ℱ(D)} dᵀ y` and
`φ(b) + t sup_{y ∈ 𝒮(D)} dᵀ y` are transposed: for `d = (0, 1, -1)ᵀ`,
`ℱ(D) = {(1, y₂, y₃)ᵀ ∈ ℝ³ : y₃ ≥ √(1 + y₂²)}` gives
`sup_{y ∈ ℱ(D)} dᵀ y = sup_{y₂ ∈ ℝ} (y₂ - √(1 + y₂²)) = 0` and hence
`φ(b) + t sup_{y ∈ ℱ(D)} dᵀ y = -1`, whereas `𝒮(D) = {(1, 0, 1)ᵀ}` gives
`sup_{y ∈ 𝒮(D)} dᵀ y = -1` and hence `φ(b) + t sup_{y ∈ 𝒮(D)} dᵀ y = -1 - t`. The evaluated
formulas are proved in `ConicLinearProgram.exam5_upper_increment_eq` and
`ConicLinearProgram.exam5_lower_increment_eq`, and the statement discrepancy is recorded in
`ConicLinearProgram.exam5_transposed_bounds_false` and
`ConicLinearProgram.exam5_transposed_bounds_false_half`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_09330.ConicLinearProgram

/-! ### 1. Three-dimensional ice cream cone `iceCreamCone3` -/

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma euclid1_ext {x y : EuclideanSpace ℝ (Fin 1)}
    (h₀ : x.ofLp 0 = y.ofLp 0) : x = y := by
  ext i
  fin_cases i
  exact h₀

private lemma euclid2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h₀ : x.ofLp 0 = y.ofLp 0) (h₁ : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma euclid3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h₀ : x.ofLp 0 = y.ofLp 0) (h₁ : x.ofLp 1 = y.ofLp 1)
    (h₂ : x.ofLp 2 = y.ofLp 2) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma inner_euclid1 (x y : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma inner_euclid3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y =
      x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma norm_euclid2_pair (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]

/-- Explicit linear isometric equivalence between `EuclideanSpace ℝ (Fin 3)` and
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` sending `y = (y₀, y₁, y₂)` to `(y₂, (y₀, y₁))`. -/
noncomputable def iceCreamEquivSOC :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun y := WithLp.toLp 2 (y.ofLp 2, WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1])
  invFun w := WithLp.toLp 2 ![w.snd.ofLp 0, w.snd.ofLp 1, w.fst]
  left_inv y := by exact euclid3_ext rfl rfl rfl
  right_inv w := by exact prodLp_ext rfl (euclid2_ext rfl rfl)
  map_add' y₁ y₂ := by exact prodLp_ext rfl (euclid2_ext rfl rfl)
  map_smul' r y := by exact prodLp_ext rfl (euclid2_ext rfl rfl)
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three]
    change ‖y.ofLp 2‖ ^ 2 + (‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2) =
      ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2 + ‖y.ofLp 2‖ ^ 2
    ring

/-- Evaluation formula for `ConicLinearProgram.iceCreamEquivSOC`. -/
@[simp, grind =] theorem iceCreamEquivSOC_apply (y : EuclideanSpace ℝ (Fin 3)) :
    iceCreamEquivSOC y =
      WithLp.toLp 2 (y.ofLp 2, WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1]) := rfl

/-- Evaluation formula for `ConicLinearProgram.iceCreamEquivSOC.symm`. -/
@[simp, grind =] theorem iceCreamEquivSOC_symm_apply
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    iceCreamEquivSOC.symm w =
      WithLp.toLp 2 ![w.snd.ofLp 0, w.snd.ofLp 1, w.fst] := rfl

/-- The three-dimensional ice cream cone `{y ∈ ℝ³ | √(y₀² + y₁²) ≤ y₂}` in
`EuclideanSpace ℝ (Fin 3)`, realized as the preimage of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` along `iceCreamEquivSOC`. -/
noncomputable def iceCreamCone3 : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).comap
    iceCreamEquivSOC.toLinearIsometry.toContinuousLinearMap

/-- Definitional equality for `ConicLinearProgram.iceCreamCone3`. -/
lemma iceCreamCone3_def :
    iceCreamCone3 =
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).comap
        iceCreamEquivSOC.toLinearIsometry.toContinuousLinearMap := rfl

private lemma mem_iceCreamCone3_iff_soc {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ iceCreamCone3 ↔
      iceCreamEquivSOC y ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [iceCreamCone3_def, ProperCone.mem_comap]
  rfl

/-- Coordinate membership characterization of `ConicLinearProgram.iceCreamCone3`:
`y ∈ iceCreamCone3 ↔ √(y₀² + y₁²) ≤ y₂`. -/
@[simp, grind =] theorem mem_iceCreamCone3_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ iceCreamCone3 ↔ Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) ≤ y.ofLp 2 := by
  rw [mem_iceCreamCone3_iff_soc, ProperCone.mem_secondOrderCone_iff, iceCreamEquivSOC_apply,
    WithLp.toLp_snd, WithLp.toLp_fst, norm_euclid2_pair]

/-- Topological interior of `ConicLinearProgram.iceCreamCone3`:
`y ∈ interior iceCreamCone3 ↔ √(y₀² + y₁²) < y₂`. -/
theorem mem_interior_iceCreamCone3_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ interior (iceCreamCone3 : Set (EuclideanSpace ℝ (Fin 3))) ↔
      Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) < y.ofLp 2 := by
  let e := iceCreamEquivSOC.toHomeomorph
  have hpre : (iceCreamCone3 : Set (EuclideanSpace ℝ (Fin 3))) =
      e ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
    ext w
    exact mem_iceCreamCone3_iff_soc
  rw [hpre, ← e.preimage_interior, Set.mem_preimage]
  change iceCreamEquivSOC y ∈ interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
    Set _) ↔ _
  rw [ProperCone.mem_interior_secondOrderCone_iff, iceCreamEquivSOC_apply,
    WithLp.toLp_snd, WithLp.toLp_fst, norm_euclid2_pair]

/-- Self-duality of the three-dimensional ice cream cone:
`ProperCone.innerDual iceCreamCone3 = iceCreamCone3`. -/
@[simp] theorem innerDual_iceCreamCone3 :
    ProperCone.innerDual (iceCreamCone3 : Set (EuclideanSpace ℝ (Fin 3))) = iceCreamCone3 := by
  ext y
  rw [mem_iceCreamCone3_iff_soc]
  conv_rhs => rw [← ProperCone.innerDual_secondOrderCone]
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe]
  refine ⟨fun h w hw ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := iceCreamEquivSOC.surjective w
    rw [iceCreamEquivSOC.inner_map_map]
    exact h (mem_iceCreamCone3_iff_soc.mpr hw)
  · rw [← iceCreamEquivSOC.inner_map_map]
    exact h (mem_iceCreamCone3_iff_soc.mp hx)

private noncomputable def circlePoint (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2), (2 * (n : ℝ)) / (1 + (n : ℝ) ^ 2)]

private lemma norm_circlePoint (n : ℕ) : ‖circlePoint n‖ = 1 := by
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  rw [circlePoint, norm_euclid2_pair]
  have hsq :
      ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 +
        (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) ^ 2 = 1 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_one]

private lemma circlePoint_injective : Function.Injective circlePoint := by
  intro m n hmn
  have h0 : (circlePoint m).ofLp 0 = (circlePoint n).ofLp 0 := congrArg (fun u ↦ u.ofLp 0) hmn
  simp only [circlePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  have hm_pos : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  have hn_pos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  rw [div_eq_div_iff hm_pos.ne' hn_pos.ne'] at h0
  have hsq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by linarith
  have hcast : (m : ℝ) = (n : ℝ) :=
    (sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp hsq
  exact Nat.cast_injective hcast

/-- The three-dimensional ice cream cone `iceCreamCone3` is not polyhedral, since its boundary
contains infinitely many distinct extreme rays. -/
theorem not_isPolyhedralProperCone_iceCreamCone3 :
    ¬ IsPolyhedralProperCone iceCreamCone3 := by
  classical
  rw [isPolyhedralProperCone_iff_fg]
  rintro ⟨s, hs⟩
  let projRay : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (iceCreamEquivSOC y).fst⁻¹ • (iceCreamEquivSOC y).snd
  have hsub : Set.range circlePoint ⊆ projRay '' (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨n, rfl⟩
    let zn : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, circlePoint n)
    have hzn_mem : zn ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
      rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst, norm_circlePoint]
    have hzn_ne : zn ≠ 0 := by
      intro h0
      have hc := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
      norm_num [zn] at hc
    have hface := ProperCone.isFaceOf_secondOrderCone_of_norm_eq hzn_mem hzn_ne
      (by simp only [zn, WithLp.toLp_snd, WithLp.toLp_fst, norm_circlePoint])
    let yn : EuclideanSpace ℝ (Fin 3) := iceCreamEquivSOC.symm zn
    have hyn_cone : yn ∈ iceCreamCone3.toPointedCone := by
      rw [ProperCone.mem_toPointedCone, mem_iceCreamCone3_iff_soc]
      simpa only [yn, LinearIsometryEquiv.apply_symm_apply] using hzn_mem
    rw [← hs, Submodule.mem_span_finset] at hyn_cone
    obtain ⟨c, -, hsum⟩ := hyn_cone
    have hsum_soc : ∑ y ∈ s, c y • iceCreamEquivSOC y = zn := by
      calc ∑ y ∈ s, c y • iceCreamEquivSOC y
          = ∑ y ∈ s, (c y : ℝ) • iceCreamEquivSOC y := rfl
        _ = iceCreamEquivSOC (∑ y ∈ s, (c y : ℝ) • y) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun y _ ↦ (iceCreamEquivSOC.map_smul (c y : ℝ) y).symm
        _ = iceCreamEquivSOC yn := congrArg iceCreamEquivSOC hsum
        _ = zn := iceCreamEquivSOC.apply_symm_apply zn
    have hex : ∃ y ∈ s, c y • iceCreamEquivSOC y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzn_ne (hsum_soc.symm.trans (Finset.sum_eq_zero hall))
    obtain ⟨y, hy_s, hy_ne⟩ := hex
    have hsplit : c y • iceCreamEquivSOC y + ∑ x ∈ s.erase y, c x • iceCreamEquivSOC x = zn := by
      rw [Finset.add_sum_erase s (fun x ↦ c x • iceCreamEquivSOC x) hy_s]
      exact hsum_soc
    have hmem_soc : ∀ x ∈ s, iceCreamEquivSOC x ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).toPointedCone := by
      intro x hx_s
      have hx_cone : x ∈ iceCreamCone3.toPointedCone := hs ▸ Submodule.subset_span hx_s
      exact mem_iceCreamCone3_iff_soc.mp hx_cone
    have hleft_cone : c y • iceCreamEquivSOC y ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).toPointedCone :=
      Submodule.smul_mem _ (c y) (hmem_soc y hy_s)
    have hright_cone : ∑ x ∈ s.erase y, c x • iceCreamEquivSOC x ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).toPointedCone :=
      Submodule.sum_mem _ fun x hx ↦
        Submodule.smul_mem _ (c x) (hmem_soc x (Finset.mem_of_mem_erase hx))
    have hzn_hull : zn ∈ PointedCone.hull ℝ ({zn} : Set _) :=
      PointedCone.subset_hull (Set.mem_singleton zn)
    have hcy_ray := hface.mem_of_add_mem_left hleft_cone hright_cone (hsplit.symm ▸ hzn_hull)
    rw [PointedCone.mem_hull_singleton] at hcy_ray
    obtain ⟨α, -, hα⟩ := hcy_ray
    have hα_ne : α ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hα
      exact hy_ne hα.symm
    have hfst_eq : α = (c y : ℝ) * (iceCreamEquivSOC y).fst := by
      have h₀ : (α • zn).fst = (c y • iceCreamEquivSOC y).fst := congrArg (fun w ↦ w.fst) hα
      change α * 1 = (c y : ℝ) * (iceCreamEquivSOC y).fst at h₀
      simpa only [mul_one] using h₀
    have hsnd_eq : α • circlePoint n = (c y : ℝ) • (iceCreamEquivSOC y).snd :=
      congrArg (fun w ↦ w.snd) hα
    have hcy_ne : (c y : ℝ) ≠ 0 := fun h0 ↦ hα_ne (hfst_eq.trans (by rw [h0, zero_mul]))
    refine ⟨y, hy_s, ?_⟩
    dsimp [projRay]
    calc (iceCreamEquivSOC y).fst⁻¹ • (iceCreamEquivSOC y).snd
        = (iceCreamEquivSOC y).fst⁻¹ • ((c y : ℝ)⁻¹ • ((c y : ℝ) • (iceCreamEquivSOC y).snd)) := by
            rw [inv_smul_smul₀ hcy_ne]
      _ = ((c y : ℝ) * (iceCreamEquivSOC y).fst)⁻¹ • (α • circlePoint n) := by
            rw [← hsnd_eq, smul_smul, mul_inv_rev, mul_comm]
      _ = α⁻¹ • (α • circlePoint n) := by rw [← hfst_eq]
      _ = circlePoint n := inv_smul_smul₀ hα_ne (circlePoint n)
  exact (Set.infinite_range_of_injective circlePoint_injective)
    ((s.finite_toSet.image projRay).subset hsub)

/-! ### 2. First right-hand-side perturbation example (`exam4`) -/

/-- Constraint matrix `A = [[0, 0], [0, 1], [1, 0]]` in `Matrix (Fin 3) (Fin 2) ℝ`. -/
def exam4Matrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, 1], ![1, 0]]

/-- Definitional equality for `ConicLinearProgram.exam4Matrix`. -/
lemma exam4Matrix_def : exam4Matrix = Matrix.of ![![0, 0], ![0, 1], ![1, 0]] := rfl

/-- Unperturbed right-hand-side vector `b = (-1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exam4Rhs : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1, 0, 0]

/-- Definitional equality for `ConicLinearProgram.exam4Rhs`. -/
lemma exam4Rhs_def : exam4Rhs = WithLp.toLp 2 ![-1, 0, 0] := rfl

/-- Primal objective vector `c = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exam4Obj : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional equality for `ConicLinearProgram.exam4Obj`. -/
lemma exam4Obj_def : exam4Obj = WithLp.toLp 2 ![1, 0] := rfl

private lemma exam4Matrix_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exam4Matrix.toEuclideanLin x = WithLp.toLp 2 ![0, x.ofLp 1, x.ofLp 0] := by
  refine euclid3_ext ?_ ?_ ?_
  · change (exam4Matrix *ᵥ x.ofLp) 0 = 0
    simp [exam4Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (exam4Matrix *ᵥ x.ofLp) 1 = x.ofLp 1
    simp [exam4Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (exam4Matrix *ᵥ x.ofLp) 2 = x.ofLp 0
    simp [exam4Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma exam4Matrix_transpose_toEuclideanLin_apply (y : EuclideanSpace ℝ (Fin 3)) :
    (exam4Matrixᵀ).toEuclideanLin y = WithLp.toLp 2 ![y.ofLp 2, y.ofLp 1] := by
  refine euclid2_ext ?_ ?_
  · change (exam4Matrixᵀ *ᵥ y.ofLp) 0 = y.ofLp 2
    simp [exam4Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (exam4Matrixᵀ *ᵥ y.ofLp) 1 = y.ofLp 1
    simp [exam4Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma inner_exam4Obj (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ exam4Obj x = x.ofLp 0 := by
  rw [inner_euclid2, exam4Obj_def]
  simp

private lemma inner_exam4Rhs (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ exam4Rhs y = -y.ofLp 0 := by
  rw [inner_euclid3, exam4Rhs_def]
  simp

/-- Primal feasible region of `(iceCreamCone3, exam4Matrix, exam4Rhs)`:
`x ∈ ℱ(P) ↔ √(1 + x₁²) ≤ x₀`. -/
theorem mem_conicPrimalFeasible_exam4_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs ↔
      Real.sqrt (1 + x.ofLp 1 ^ 2) ≤ x.ofLp 0 := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, exam4Matrix_toEuclideanLin_apply, exam4Rhs_def,
    mem_iceCreamCone3_iff]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_neg_eq_add, zero_add, sub_zero, one_pow]

/-- Primal strict feasibility holds for `(iceCreamCone3, exam4Matrix, exam4Rhs)`. -/
theorem isConicPrimalStrictlyFeasible_exam4 :
    IsConicPrimalStrictlyFeasible iceCreamCone3 exam4Matrix exam4Rhs := by
  rw [isConicPrimalStrictlyFeasible_iff]
  refine ⟨WithLp.toLp 2 ![2, 0], ?_⟩
  rw [coneGt_iff, exam4Matrix_toEuclideanLin_apply, exam4Rhs_def, mem_interior_iceCreamCone3_iff]
  norm_num

/-- Perturbed primal feasible region for `exam4Rhs + t • d`:
`x ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix (exam4Rhs + t • d)` if and only if
`√((1 - t d₀)² + (x₁ - t d₁)²) + t d₂ ≤ x₀`. -/
theorem mem_conicPrimalFeasible_exam4_add_smul_iff {d : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix (exam4Rhs + t • d) ↔
      Real.sqrt ((1 - t * d.ofLp 0) ^ 2 + (x.ofLp 1 - t * d.ofLp 1) ^ 2) + t * d.ofLp 2 ≤
        x.ofLp 0 := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, exam4Matrix_toEuclideanLin_apply, exam4Rhs_def,
    mem_iceCreamCone3_iff]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_add]
  have h0 : (0 : ℝ) - (-1 + t * d.ofLp 0) = 1 - t * d.ofLp 0 := by ring
  rw [h0, le_sub_iff_add_le]

/-- Perturbed optimal value formula for `(iceCreamCone3, exam4Matrix, exam4Obj)` along
`exam4Rhs + t • d`: `φ(b + t • d) = |1 - t d₀| + t d₂`. -/
theorem rhsValueFun_exam4_add_smul (d : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rhsValueFun iceCreamCone3 exam4Matrix exam4Obj (exam4Rhs + t • d) =
      ((|1 - t * d.ofLp 0| + t * d.ofLp 2 : ℝ) : EReal) := by
  rw [rhsValueFun_apply]
  apply le_antisymm
  · let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![|1 - t * d.ofLp 0| + t * d.ofLp 2, t * d.ofLp 1]
    have hx₀ : x₀ ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix (exam4Rhs + t • d) := by
      rw [mem_conicPrimalFeasible_exam4_add_smul_iff]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs,
        le_refl]
    refine (conicPrimalOptVal_le_of_mem hx₀).trans_eq ?_
    rw [inner_exam4Obj]
    rfl
  · refine le_conicPrimalOptVal_iff.mpr fun x hx ↦ ?_
    rw [mem_conicPrimalFeasible_exam4_add_smul_iff] at hx
    rw [inner_exam4Obj, EReal.coe_le_coe_iff]
    have hsq : |1 - t * d.ofLp 0| ≤
        Real.sqrt ((1 - t * d.ofLp 0) ^ 2 + (x.ofLp 1 - t * d.ofLp 1) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.ofLp 1 - t * d.ofLp 1)])
    linarith

/-- Small-step linear formula for `rhsValueFun_exam4_add_smul`: when `0 < d₀` and
`t ∈ (0, 1 / d₀]`, `φ(b + t • d) = 1 + t (d₂ - d₀)`. -/
theorem rhsValueFun_exam4_add_smul_of_pos {d : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hd : 0 < d.ofLp 0) (ht : t ∈ Set.Ioc 0 (1 / d.ofLp 0)) :
    rhsValueFun iceCreamCone3 exam4Matrix exam4Obj (exam4Rhs + t • d) =
      ((1 + t * (d.ofLp 2 - d.ofLp 0) : ℝ) : EReal) := by
  rw [rhsValueFun_exam4_add_smul]
  have htd : t * d.ofLp 0 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right ht.2 hd.le
    rwa [one_div_mul_cancel hd.ne'] at hmul
  rw [abs_of_nonneg (sub_nonneg.mpr htd)]
  congr 1
  ring

/-- Optimal value `φ(exam4Rhs) = 1` of the unperturbed problem in `exam4`. -/
theorem rhsValueFun_exam4 :
    rhsValueFun iceCreamCone3 exam4Matrix exam4Obj exam4Rhs = 1 := by
  simpa using rhsValueFun_exam4_add_smul 0 0

/-- Unique primal optimal solution set `𝒮(P) = {(1, 0)}` of `exam4`. -/
theorem conicPrimalSolutions_exam4 :
    conicPrimalSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj =
      {WithLp.toLp 2 ![1, 0]} := by
  have hval : conicPrimalOptVal iceCreamCone3 exam4Matrix exam4Rhs exam4Obj = 1 := by
    rw [← rhsValueFun_apply, rhsValueFun_exam4]
  ext x
  rw [mem_conicPrimalSolutions_iff, mem_conicPrimalFeasible_exam4_iff, inner_exam4Obj, hval,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hobj⟩
    have hx0 : x.ofLp 0 = 1 := EReal.coe_eq_coe_iff.mp hobj
    rw [hx0] at hfeas
    have hsq : 1 + x.ofLp 1 ^ 2 ≤ 1 := by
      have h := (Real.sqrt_le_iff.mp hfeas).2
      linarith
    have hx1 : x.ofLp 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x.ofLp 1)])
    exact euclid2_ext hx0 hx1
  · rintro rfl
    norm_num

/-- Dual feasible region of `(iceCreamCone3, exam4Matrix, exam4Obj)`:
`y ∈ ℱ(D) ↔ y₁ = 0 ∧ y₂ = 1 ∧ -1 ≤ y₀ ∧ y₀ ≤ 1`. -/
theorem mem_conicDualFeasible_exam4_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj ↔
      y.ofLp 1 = 0 ∧ y.ofLp 2 = 1 ∧ -1 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 1 := by
  rw [mem_conicDualFeasible_iff, innerDual_iceCreamCone3,
    exam4Matrix_transpose_toEuclideanLin_apply, mem_iceCreamCone3_iff]
  constructor
  · rintro ⟨hlin, hcone⟩
    have hy2 : y.ofLp 2 = 1 := by
      simpa only [exam4Obj_def, WithLp.ofLp_toLp, Matrix.cons_val_zero] using
        congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hlin
    have hy1 : y.ofLp 1 = 0 := by
      simpa only [exam4Obj_def, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hlin
    rw [hy1, hy2] at hcone
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, abs_le] at hcone
    exact ⟨hy1, hy2, hcone.1, hcone.2⟩
  · rintro ⟨hy1, hy2, hlo, hhi⟩
    refine ⟨euclid2_ext (by simp [exam4Obj_def, hy2]) (by simp [exam4Obj_def, hy1]), ?_⟩
    rw [hy1, hy2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨hlo, hhi⟩

/-- Dual strict feasibility holds for `(iceCreamCone3, exam4Matrix, exam4Obj)`. -/
theorem isConicDualStrictlyFeasible_exam4 :
    IsConicDualStrictlyFeasible iceCreamCone3 exam4Matrix exam4Obj := by
  rw [isConicDualStrictlyFeasible_iff]
  refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_, ?_⟩
  · rw [exam4Matrix_transpose_toEuclideanLin_apply, exam4Obj_def]
    exact euclid2_ext rfl rfl
  · rw [coneGt_iff, sub_zero, innerDual_iceCreamCone3, mem_interior_iceCreamCone3_iff]
    norm_num

/-- Unique dual optimal solution set `𝒮(D) = {(-1, 0, 1)}` of `exam4`. -/
theorem conicDualSolutions_exam4 :
    conicDualSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj =
      {WithLp.toLp 2 ![-1, 0, 1]} := by
  ext y
  rw [mem_conicDualSolutions_iff_forall_le, mem_conicDualFeasible_exam4_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hy1, hy2, hlo, -⟩, hmax⟩
    have hcand : WithLp.toLp 2 ![-1, 0, 1] ∈
        conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj := by
      rw [mem_conicDualFeasible_exam4_iff]
      norm_num
    have hle := hmax _ hcand
    rw [inner_exam4Rhs, inner_exam4Rhs] at hle
    simp only [Matrix.cons_val_zero, neg_neg] at hle
    have hy0 : y.ofLp 0 = -1 := by linarith
    exact euclid3_ext hy0 hy1 hy2
  · rintro rfl
    refine ⟨by norm_num, fun y' hy' ↦ ?_⟩
    rw [mem_conicDualFeasible_exam4_iff] at hy'
    rw [inner_exam4Rhs, inner_exam4Rhs]
    simp only [Matrix.cons_val_zero, neg_neg]
    linarith [hy'.2.2.1]

/-- Supremum of `⟪d, y⟫_ℝ` over the dual solution set `𝒮(D)` in `exam4` equals `d₂ - d₀`. -/
theorem sSup_conicDualSolutions_exam4 (d : EuclideanSpace ℝ (Fin 3)) :
    sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
        conicDualSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj) =
      ((d.ofLp 2 - d.ofLp 0 : ℝ) : EReal) := by
  rw [conicDualSolutions_exam4, Set.image_singleton, sSup_singleton, inner_euclid3]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Lower directional-increment formula in `exam4`:
`φ(b) + t sup_{y ∈ 𝒮(D)} ⟪d, y⟫_ℝ = 1 + t (d₂ - d₀)`. -/
theorem exam4_lower_increment_eq (d : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rhsValueFun iceCreamCone3 exam4Matrix exam4Obj exam4Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
            conicDualSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj) =
      ((1 + t * (d.ofLp 2 - d.ofLp 0) : ℝ) : EReal) := by
  rw [rhsValueFun_exam4, sSup_conicDualSolutions_exam4, ← EReal.coe_mul, ← EReal.coe_one,
    ← EReal.coe_add]

/-- Supremum of `⟪d, y⟫_ℝ` over the dual feasible set `ℱ(D)` in `exam4` equals `|d₀| + d₂`. -/
theorem sSup_conicDualFeasible_exam4 (d : EuclideanSpace ℝ (Fin 3)) :
    sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
        conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj) =
      ((|d.ofLp 0| + d.ofLp 2 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [sSup_le_iff, Set.forall_mem_image]
    intro y hy
    rw [mem_conicDualFeasible_exam4_iff] at hy
    rcases hy with ⟨hy1, hy2, hlo, hhi⟩
    rw [EReal.coe_le_coe_iff, inner_euclid3, hy1, hy2]
    have hmul : d.ofLp 0 * y.ofLp 0 ≤ |d.ofLp 0| := by
      have habs : |y.ofLp 0| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
      calc d.ofLp 0 * y.ofLp 0 ≤ |d.ofLp 0 * y.ofLp 0| := le_abs_self _
        _ = |d.ofLp 0| * |y.ofLp 0| := abs_mul _ _
        _ ≤ |d.ofLp 0| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |d.ofLp 0| := mul_one _
    linarith
  · rcases le_or_gt 0 (d.ofLp 0) with hd | hd
    · have hy : WithLp.toLp 2 ![1, 0, 1] ∈
          conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj := by
        rw [mem_conicDualFeasible_exam4_iff]; norm_num
      refine le_trans ?_ (le_sSup ⟨WithLp.toLp 2 ![1, 0, 1], hy, rfl⟩)
      rw [EReal.coe_le_coe_iff, inner_euclid3, abs_of_nonneg hd]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    · have hy : WithLp.toLp 2 ![-1, 0, 1] ∈
          conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj := by
        rw [mem_conicDualFeasible_exam4_iff]; norm_num
      refine le_trans ?_ (le_sSup ⟨WithLp.toLp 2 ![-1, 0, 1], hy, rfl⟩)
      rw [EReal.coe_le_coe_iff, inner_euclid3, abs_of_neg hd]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith

/-- Upper directional-increment formula in `exam4`:
`φ(b) + t sup_{y ∈ ℱ(D)} ⟪d, y⟫_ℝ = 1 + t (|d₀| + d₂)`. -/
theorem exam4_upper_increment_eq (d : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rhsValueFun iceCreamCone3 exam4Matrix exam4Obj exam4Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ d y : EReal)) ''
            conicDualFeasible iceCreamCone3 exam4Matrix exam4Obj) =
      ((1 + t * (|d.ofLp 0| + d.ofLp 2) : ℝ) : EReal) := by
  rw [rhsValueFun_exam4, sSup_conicDualFeasible_exam4, ← EReal.coe_mul, ← EReal.coe_one,
    ← EReal.coe_add]

/-! ### 3. Second right-hand-side perturbation example (`exam5`) and erratum counterexample -/

/-- Constraint matrix `A = [[1], [0], [0]]` in `Matrix (Fin 3) (Fin 1) ℝ`. -/
def exam5Matrix : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0], ![0]]

/-- Definitional equality for `ConicLinearProgram.exam5Matrix`. -/
lemma exam5Matrix_def : exam5Matrix = Matrix.of ![![1], ![0], ![0]] := rfl

/-- Unperturbed right-hand-side vector `b = (0, 0, -1)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exam5Rhs : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -1]

/-- Definitional equality for `ConicLinearProgram.exam5Rhs`. -/
lemma exam5Rhs_def : exam5Rhs = WithLp.toLp 2 ![0, 0, -1] := rfl

/-- Primal objective vector `c = (1)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def exam5Obj : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional equality for `ConicLinearProgram.exam5Obj`. -/
lemma exam5Obj_def : exam5Obj = WithLp.toLp 2 ![1] := rfl

/-- Right-hand-side perturbation direction `d = (0, 1, -1)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exam5Dir : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, -1]

/-- Definitional equality for `ConicLinearProgram.exam5Dir`. -/
lemma exam5Dir_def : exam5Dir = WithLp.toLp 2 ![0, 1, -1] := rfl

private lemma exam5Matrix_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exam5Matrix.toEuclideanLin x = WithLp.toLp 2 ![x.ofLp 0, 0, 0] := by
  refine euclid3_ext ?_ ?_ ?_
  · change (exam5Matrix *ᵥ x.ofLp) 0 = x.ofLp 0
    simp [exam5Matrix_def, Matrix.mulVec, dotProduct]
  · change (exam5Matrix *ᵥ x.ofLp) 1 = 0
    simp [exam5Matrix_def, Matrix.mulVec, dotProduct]
  · change (exam5Matrix *ᵥ x.ofLp) 2 = 0
    simp [exam5Matrix_def, Matrix.mulVec, dotProduct]

private lemma exam5Matrix_transpose_toEuclideanLin_apply (y : EuclideanSpace ℝ (Fin 3)) :
    (exam5Matrixᵀ).toEuclideanLin y = WithLp.toLp 2 ![y.ofLp 0] := by
  refine euclid1_ext ?_
  change (exam5Matrixᵀ *ᵥ y.ofLp) 0 = y.ofLp 0
  simp [exam5Matrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma inner_exam5Obj (x : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ exam5Obj x = x.ofLp 0 := by
  rw [inner_euclid1, exam5Obj_def]
  simp

private lemma inner_exam5Rhs (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ exam5Rhs y = -y.ofLp 2 := by
  rw [inner_euclid3, exam5Rhs_def]
  simp

private lemma inner_exam5Dir (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ exam5Dir y = y.ofLp 1 - y.ofLp 2 := by
  rw [inner_euclid3, exam5Dir_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Primal strict feasibility holds for `(iceCreamCone3, exam5Matrix, exam5Rhs)`. -/
theorem isConicPrimalStrictlyFeasible_exam5 :
    IsConicPrimalStrictlyFeasible iceCreamCone3 exam5Matrix exam5Rhs := by
  rw [isConicPrimalStrictlyFeasible_iff]
  refine ⟨0, ?_⟩
  rw [coneGt_iff, map_zero, zero_sub, exam5Rhs_def, mem_interior_iceCreamCone3_iff]
  norm_num

/-- Perturbed primal feasible set of `exam5` for `0 ≤ t`:
`x ∈ conicPrimalFeasible iceCreamCone3 exam5Matrix (exam5Rhs + t • exam5Dir)` if and only if
`x₀ ∈ [-√(2t + 1), √(2t + 1)]`. -/
theorem mem_conicPrimalFeasible_exam5_add_smul_iff {t : ℝ} (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ conicPrimalFeasible iceCreamCone3 exam5Matrix (exam5Rhs + t • exam5Dir) ↔
      x.ofLp 0 ∈ Set.Icc (-Real.sqrt (2 * t + 1)) (Real.sqrt (2 * t + 1)) := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, exam5Matrix_toEuclideanLin_apply, exam5Rhs_def,
    exam5Dir_def, mem_iceCreamCone3_iff, Set.mem_Icc]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero, sub_zero, mul_one, zero_sub, mul_neg]
  have h1t : 0 ≤ -(-1 + -t) := by linarith
  have h2t : 0 ≤ 2 * t + 1 := by positivity
  rw [Real.sqrt_le_left h1t, ← abs_le,
    ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt h2t]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Perturbed optimal value of `exam5` for `0 ≤ t`:
`φ(exam5Rhs + t • exam5Dir) = -√(2t + 1)`. -/
theorem rhsValueFun_exam5_add_smul {t : ℝ} (ht : 0 ≤ t) :
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj (exam5Rhs + t • exam5Dir) =
      ((-Real.sqrt (2 * t + 1) : ℝ) : EReal) := by
  rw [rhsValueFun_apply]
  apply le_antisymm
  · let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-Real.sqrt (2 * t + 1)]
    have hx₀ : x₀ ∈ conicPrimalFeasible iceCreamCone3 exam5Matrix (exam5Rhs + t • exam5Dir) := by
      rw [mem_conicPrimalFeasible_exam5_add_smul_iff ht]
      simp only [x₀, Matrix.cons_val_zero, Set.mem_Icc, le_refl, true_and]
      linarith [Real.sqrt_nonneg (2 * t + 1)]
    refine (conicPrimalOptVal_le_of_mem hx₀).trans_eq ?_
    rw [inner_exam5Obj]
    rfl
  · refine le_conicPrimalOptVal_iff.mpr fun x hx ↦ ?_
    rw [mem_conicPrimalFeasible_exam5_add_smul_iff ht, Set.mem_Icc] at hx
    rw [inner_exam5Obj, EReal.coe_le_coe_iff]
    exact hx.1

/-- Unperturbed optimal value `φ(exam5Rhs) = -1` in `exam5`. -/
theorem rhsValueFun_exam5 :
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs = -1 := by
  simpa using rhsValueFun_exam5_add_smul (le_refl (0 : ℝ))

/-- Dual feasible region of `(iceCreamCone3, exam5Matrix, exam5Obj)`:
`y ∈ ℱ(D) ↔ y₀ = 1 ∧ √(1 + y₁²) ≤ y₂`. -/
theorem mem_conicDualFeasible_exam5_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj ↔
      y.ofLp 0 = 1 ∧ Real.sqrt (1 + y.ofLp 1 ^ 2) ≤ y.ofLp 2 := by
  rw [mem_conicDualFeasible_iff, innerDual_iceCreamCone3,
    exam5Matrix_transpose_toEuclideanLin_apply, mem_iceCreamCone3_iff]
  constructor
  · rintro ⟨hlin, hcone⟩
    have hy0 : y.ofLp 0 = 1 := by
      simpa only [exam5Obj_def, WithLp.ofLp_toLp, Matrix.cons_val_zero] using
        congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) hlin
    rw [hy0, one_pow] at hcone
    exact ⟨hy0, hcone⟩
  · rintro ⟨hy0, hcone⟩
    refine ⟨euclid1_ext (by simp [exam5Obj_def, hy0]), ?_⟩
    rwa [hy0, one_pow]

/-- Unique dual optimal solution set `𝒮(D) = {(1, 0, 1)}` of `exam5`. -/
theorem conicDualSolutions_exam5 :
    conicDualSolutions iceCreamCone3 exam5Matrix exam5Rhs exam5Obj =
      {WithLp.toLp 2 ![1, 0, 1]} := by
  ext y
  rw [mem_conicDualSolutions_iff_forall_le, mem_conicDualFeasible_exam5_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hy0, hcone⟩, hmax⟩
    have hcand : WithLp.toLp 2 ![1, 0, 1] ∈
        conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj := by
      rw [mem_conicDualFeasible_exam5_iff]; norm_num
    have hle := hmax _ hcand
    rw [inner_exam5Rhs, inner_exam5Rhs] at hle
    simp only [Matrix.cons_val] at hle
    have hy2_ge : 1 ≤ y.ofLp 2 :=
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (y.ofLp 1)])).trans hcone
    have hy2 : y.ofLp 2 = 1 := by linarith
    rw [hy2] at hcone
    have hsq : 1 + y.ofLp 1 ^ 2 ≤ 1 := by
      have h := (Real.sqrt_le_iff.mp hcone).2
      linarith
    have hy1 : y.ofLp 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y.ofLp 1)])
    exact euclid3_ext hy0 hy1 hy2
  · rintro rfl
    refine ⟨by norm_num, fun y' hy' ↦ ?_⟩
    rw [mem_conicDualFeasible_exam5_iff] at hy'
    rw [inner_exam5Rhs, inner_exam5Rhs]
    simp only [Matrix.cons_val]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + y'.ofLp 1 ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (y'.ofLp 1)])
    linarith [hy'.2]

/-- Supremum of `⟪exam5Dir, y⟫_ℝ` over the unbounded dual feasible hyperbola `ℱ(D)` in `exam5`
equals `0`. -/
theorem sSup_conicDualFeasible_exam5 :
    sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
        conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) = 0 := by
  apply le_antisymm
  · rw [sSup_le_iff, Set.forall_mem_image]
    intro y hy
    rw [mem_conicDualFeasible_exam5_iff] at hy
    rw [inner_exam5Dir, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hy1_le : y.ofLp 1 ≤ Real.sqrt (1 + y.ofLp 1 ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith [hy.2]
  · have h_eps : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤
        sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
          conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) := by
      intro ε hε
      let u : ℝ := 1 / ε
      have hu_pos : 0 < u := one_div_pos.mpr hε
      let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, u, Real.sqrt (1 + u ^ 2)]
      have hy : y ∈ conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj := by
        rw [mem_conicDualFeasible_exam5_iff]
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl,
          and_self]
      refine le_trans ?_ (le_sSup ⟨y, hy, rfl⟩)
      rw [EReal.coe_le_coe_iff, inner_exam5Dir]
      simp only [y, Matrix.cons_val_one, Matrix.cons_val]
      have hsqrt_le : Real.sqrt (1 + u ^ 2) ≤ u + ε := by
        refine (Real.sqrt_le_left (by positivity)).mpr ?_
        have huε : u * ε = 1 := one_div_mul_cancel hε.ne'
        nlinarith [sq_nonneg ε]
      linarith
    generalize sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
      conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) = S at h_eps ⊢
    induction S with
    | bot =>
      exact absurd (le_bot_iff.mp (h_eps 1 zero_lt_one)) (EReal.coe_ne_bot _)
    | coe r =>
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      by_contra hr
      push Not at hr
      have h1 := EReal.coe_le_coe_iff.mp (h_eps (-r / 2) (by linarith))
      linarith
    | top =>
      exact le_top

/-- Evaluated upper dual-feasible increment formula in `exam5`: for every `t : ℝ`,
`φ(exam5Rhs) + t sup_{y ∈ ℱ(D)} ⟪exam5Dir, y⟫_ℝ = -1`. -/
theorem exam5_upper_increment_eq (t : ℝ) :
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
            conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) = -1 := by
  rw [rhsValueFun_exam5, sSup_conicDualFeasible_exam5, mul_zero, add_zero]

/-- Supremum of `⟪exam5Dir, y⟫_ℝ` over the singleton dual solution set `𝒮(D) = {(1, 0, 1)}` in
`exam5` equals `-1`. -/
theorem sSup_conicDualSolutions_exam5 :
    sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
        conicDualSolutions iceCreamCone3 exam5Matrix exam5Rhs exam5Obj) = -1 := by
  rw [conicDualSolutions_exam5, Set.image_singleton, sSup_singleton, inner_exam5Dir]
  norm_num

/-- Evaluated lower dual-solution increment formula in `exam5`: for every `t : ℝ`,
`φ(exam5Rhs) + t sup_{y ∈ 𝒮(D)} ⟪exam5Dir, y⟫_ℝ = -1 - t`. -/
theorem exam5_lower_increment_eq (t : ℝ) :
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
            conicDualSolutions iceCreamCone3 exam5Matrix exam5Rhs exam5Obj) =
      ((-1 - t : ℝ) : EReal) := by
  rw [rhsValueFun_exam5, sSup_conicDualSolutions_exam5]
  have hm1 : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
  rw [hm1, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

/-- Strict two-sided increment inequalities in `exam5`: for every `0 < t`,
`-1 - t < φ(exam5Rhs + t • exam5Dir)` and `φ(exam5Rhs + t • exam5Dir) < -1`. -/
theorem exam5_strict_increment_bounds {t : ℝ} (ht : 0 < t) :
    ((-1 - t : ℝ) : EReal) <
        rhsValueFun iceCreamCone3 exam5Matrix exam5Obj (exam5Rhs + t • exam5Dir) ∧
      rhsValueFun iceCreamCone3 exam5Matrix exam5Obj (exam5Rhs + t • exam5Dir) < -1 := by
  rw [rhsValueFun_exam5_add_smul ht.le]
  have hm1 : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
  rw [hm1, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  constructor
  · have hlt : Real.sqrt (2 * t + 1) < 1 + t := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      nlinarith [sq_pos_of_pos ht]
    linarith
  · have hgt : 1 < Real.sqrt (2 * t + 1) :=
      (Real.lt_sqrt zero_le_one).mpr (by linarith)
    linarith

/-- For every `t ≠ 0`, both transposed increment equalities
`φ(exam5Rhs) + t sup_{y ∈ ℱ(D)} ⟪exam5Dir, y⟫_ℝ = -1 - t` and
`φ(exam5Rhs) + t sup_{y ∈ 𝒮(D)} ⟪exam5Dir, y⟫_ℝ = -1` are false. -/
theorem exam5_transposed_bounds_false {t : ℝ} (ht : t ≠ 0) :
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
            conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) ≠
      ((-1 - t : ℝ) : EReal) ∧
    rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
        (t : EReal) *
          sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
            conicDualSolutions iceCreamCone3 exam5Matrix exam5Rhs exam5Obj) ≠
      -1 := by
  rw [exam5_upper_increment_eq, exam5_lower_increment_eq]
  have hm1 : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
  rw [hm1, ne_eq, ne_eq, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
  exact ⟨fun h ↦ ht (by linarith), fun h ↦ ht (by linarith)⟩

/-- Concrete instance of `ConicLinearProgram.exam5_transposed_bounds_false` at
`t = 1 / 2 ∈ (0, 1)`. -/
theorem exam5_transposed_bounds_false_half :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
          ((1 / 2 : ℝ) : EReal) *
            sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
              conicDualFeasible iceCreamCone3 exam5Matrix exam5Obj) ≠
        ((-1 - (1 / 2 : ℝ) : ℝ) : EReal) ∧
      rhsValueFun iceCreamCone3 exam5Matrix exam5Obj exam5Rhs +
          ((1 / 2 : ℝ) : EReal) *
            sSup ((fun y ↦ (inner ℝ exam5Dir y : EReal)) ''
              conicDualSolutions iceCreamCone3 exam5Matrix exam5Rhs exam5Obj) ≠
        -1 :=
  ⟨by norm_num, exam5_transposed_bounds_false (by norm_num)⟩

/-! ### 4. Objective-perturbation example (`exam6`) -/

/-- Objective perturbation direction `h = (0, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exam6Dir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -1]

/-- Definitional equality for `ConicLinearProgram.exam6Dir`. -/
lemma exam6Dir_def : exam6Dir = WithLp.toLp 2 ![0, -1] := rfl

private lemma inner_exam6Dir (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ exam6Dir x = -x.ofLp 1 := by
  rw [inner_euclid2, exam6Dir_def]
  simp

/-- Unperturbed objective value `ψ(exam4Obj) = 1` in the setting of `exam4`. -/
theorem objValueFun_exam4 :
    objValueFun iceCreamCone3 exam4Matrix exam4Rhs exam4Obj = 1 := by
  rw [objValueFun_apply, ← rhsValueFun_apply, rhsValueFun_exam4]

/-- Perturbed objective optimal value formula on `t ∈ (0, 1)`:
`ψ(exam4Obj + t • exam6Dir) = √(1 - t²)`. -/
theorem objValueFun_exam4_add_smul_exam6Dir {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    objValueFun iceCreamCone3 exam4Matrix exam4Rhs (exam4Obj + t • exam6Dir) =
      (Real.sqrt (1 - t ^ 2) : EReal) := by
  rcases ht with ⟨ht0, ht1⟩
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t2
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2.le
  rw [objValueFun_apply]
  apply le_antisymm
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / s, t / s]
    have hx₀ : x₀ ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs := by
      rw [mem_conicPrimalFeasible_exam4_iff]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have h_id : 1 + (t / s) ^ 2 = (1 / s) ^ 2 := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp
        linarith
      exact h_id.le
    refine (conicPrimalOptVal_le_of_mem hx₀).trans_eq ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_exam4Obj, inner_exam6Dir]
    congr 1
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
    linarith
  · refine le_conicPrimalOptVal_iff.mpr fun x hx ↦ ?_
    rw [mem_conicPrimalFeasible_exam4_iff] at hx
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_exam4Obj, inner_exam6Dir,
      EReal.coe_le_coe_iff]
    have hcs : s + t * x.ofLp 1 ≤ Real.sqrt (1 + x.ofLp 1 ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (t - x.ofLp 1 * s)]
    linarith

/-- Infimum of `⟪exam6Dir, x⟫_ℝ` over the primal feasible set `ℱ(P)` in `exam6` equals `⊥`. -/
theorem sInf_conicPrimalFeasible_exam6Dir :
    sInf ((fun x ↦ (inner ℝ exam6Dir x : EReal)) ''
        conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs) = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro r
  let u : ℝ := |r| + 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (1 + u ^ 2), u]
  have hx : x ∈ conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs := by
    rw [mem_conicPrimalFeasible_exam4_iff]
    simp [x]
  have hmem : (inner ℝ exam6Dir x : EReal) ∈
      (fun x' ↦ (inner ℝ exam6Dir x' : EReal)) ''
        conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs := ⟨x, hx, rfl⟩
  refine (sInf_le hmem).trans_lt ?_
  rw [inner_exam6Dir, EReal.coe_lt_coe_iff]
  simp only [x, u, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [neg_abs_le r]

/-- Lower directional-increment bound in `exam6` evaluates to `⊥` for every `0 < t`. -/
theorem exam6_lower_increment_eq {t : ℝ} (ht : 0 < t) :
    objValueFun iceCreamCone3 exam4Matrix exam4Rhs exam4Obj +
        (t : EReal) *
          sInf ((fun x ↦ (inner ℝ exam6Dir x : EReal)) ''
            conicPrimalFeasible iceCreamCone3 exam4Matrix exam4Rhs) = ⊥ := by
  rw [objValueFun_exam4, sInf_conicPrimalFeasible_exam6Dir, EReal.coe_mul_bot_of_pos ht,
    EReal.add_bot]

/-- Infimum of `⟪exam6Dir, x⟫_ℝ` over the primal solution set `𝒮(P) = {(1, 0)}` in `exam6`
equals `0`. -/
theorem sInf_conicPrimalSolutions_exam6Dir :
    sInf ((fun x ↦ (inner ℝ exam6Dir x : EReal)) ''
        conicPrimalSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj) = 0 := by
  rw [conicPrimalSolutions_exam4, Set.image_singleton, sInf_singleton, inner_exam6Dir]
  simp

/-- Upper directional-increment bound in `exam6` evaluates to `1`. -/
theorem exam6_upper_increment_eq (t : ℝ) :
    objValueFun iceCreamCone3 exam4Matrix exam4Rhs exam4Obj +
        (t : EReal) *
          sInf ((fun x ↦ (inner ℝ exam6Dir x : EReal)) ''
            conicPrimalSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj) = 1 := by
  rw [objValueFun_exam4, sInf_conicPrimalSolutions_exam6Dir, mul_zero, add_zero]

/-- Strict two-sided objective increment inequalities in `exam6`: for every `t ∈ (0, 1)`,
`⊥ < ψ(exam4Obj + t • exam6Dir)` and `ψ(exam4Obj + t • exam6Dir) < 1`. -/
theorem exam6_strict_increment_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ⊥ < objValueFun iceCreamCone3 exam4Matrix exam4Rhs (exam4Obj + t • exam6Dir) ∧
      objValueFun iceCreamCone3 exam4Matrix exam4Rhs (exam4Obj + t • exam6Dir) < 1 := by
  rw [objValueFun_exam4_add_smul_exam6Dir ht]
  refine ⟨EReal.bot_lt_coe _, ?_⟩
  rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
  refine (Real.sqrt_lt' zero_lt_one).mpr ?_
  nlinarith [sq_pos_of_pos ht.1]

/-! ### 5. Joint intended-domain non-vacuity check -/

/-- Joint non-vacuity witness on `(iceCreamCone3, exam4Matrix, exam4Rhs, exam4Obj)` certifying
simultaneously that `iceCreamCone3` is non-polyhedral, both primal and dual conic programs are
strictly feasible, both primal and dual optimal solution sets are nonempty, and the optimal value
is finite (`⊥ < v(P) < ⊤`). -/
theorem exam4_joint_intended_domain_nonvacuity :
    ¬ IsPolyhedralProperCone iceCreamCone3 ∧
      IsConicPrimalStrictlyFeasible iceCreamCone3 exam4Matrix exam4Rhs ∧
      IsConicDualStrictlyFeasible iceCreamCone3 exam4Matrix exam4Obj ∧
      (conicPrimalSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj).Nonempty ∧
      (conicDualSolutions iceCreamCone3 exam4Matrix exam4Rhs exam4Obj).Nonempty ∧
      ⊥ < conicPrimalOptVal iceCreamCone3 exam4Matrix exam4Rhs exam4Obj ∧
      conicPrimalOptVal iceCreamCone3 exam4Matrix exam4Rhs exam4Obj < ⊤ := by
  have hval : conicPrimalOptVal iceCreamCone3 exam4Matrix exam4Rhs exam4Obj = 1 := by
    rw [← rhsValueFun_apply, rhsValueFun_exam4]
  refine ⟨not_isPolyhedralProperCone_iceCreamCone3, isConicPrimalStrictlyFeasible_exam4,
    isConicDualStrictlyFeasible_exam4, ?_, ?_, ?_, ?_⟩
  · rw [conicPrimalSolutions_exam4]
    exact Set.singleton_nonempty _
  · rw [conicDualSolutions_exam4]
    exact Set.singleton_nonempty _
  · rw [hval]
    exact EReal.bot_lt_coe 1
  · rw [hval]
    exact EReal.coe_lt_top 1

end Papers.arxiv_2012_09330.ConicLinearProgram
