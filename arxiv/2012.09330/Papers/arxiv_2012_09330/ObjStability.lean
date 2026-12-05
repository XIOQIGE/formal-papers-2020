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

import Papers.arxiv_2012_09330.RhsStability
import Papers.arxiv_2012_09330.RhsIncrements

/-!
# Differentiability and Increment Properties of the Objective Optimal Value Function `ψ`

This module formalizes Section 6 (lines 460–661) of `arXiv:2012.09330v1`, establishing the
directional derivative formula, global directional increment bounds, and exact polyhedral
small-step directional increment formula for the objective optimal value function
`ψ(c) = objValueFun K A b c` of a conic linear program:

1. **Directional derivative of `ψ` (Theorem 6.1, `\label{directional_derivative_2}` and
   `\label{diff_psi}`)**: under simultaneous primal and dual strict feasibility,
   `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_mem_range` and
   `ConicLinearProgram.erealDirDeriv_objValueFun_eq_sInf_of_mem_range` establish
   `ψ'(c; h) = inf_{x ∈ 𝒮(P)} ⟪x, h⟫_ℝ` for `h ∈ range Aᵀ` via the coderivative of the dual
   perturbation multifunction and conic Farkas duality on `Fin (m + 1)`, while
   `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_not_mem_range` and
   `ConicLinearProgram.erealDirDeriv_objValueFun_eq_bot_of_not_mem_range` show `ψ'(c; h) = ⊥` for
   `h ∉ range Aᵀ`, combined in `ConicLinearProgram.erealDirDeriv_objValueFun_eq`.
2. **Global directional increment estimates for `ψ` (Proposition 6.2, and
`\label{inc_psi_upper}`)**: for every direction `h` and `t > 0`,
   `ConicLinearProgram.le_objValueFun_add_smul` proves
   `ψ(c) + t inf_{x ∈ ℱ(P)} ⟪h, x⟫_ℝ ≤ ψ(c + t • h)`, while
   `ConicLinearProgram.objValueFun_add_smul_le` and
   `ConicLinearProgram.objValueFun_add_smul_le_of_nonempty` prove
   `ψ(c + t • h) ≤ ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ`.
3. **Exact polyhedral small-step directional increment formula for `ψ` (Theorem 6.4)**:
   `ConicLinearProgram.exists_pos_forall_Ioc_objValueFun_add_smul_eq_of_isPolyhedralProperCone`
   shows that when `K` is a polyhedral proper cone, `(P)` is feasible, `(D)` is strictly feasible,
   and `h ∈ range Aᵀ`, there exists `τ > 0` such that
   `ψ(c + t • h) = ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ` for all `t ∈ (0, τ]`.

## Main declarations

- `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq_sInf_of_mem_range`,
  `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_not_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq_bot_of_not_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq`.
- `ConicLinearProgram.le_objValueFun_add_smul`,
  `ConicLinearProgram.objValueFun_add_smul_le`,
  `ConicLinearProgram.objValueFun_add_smul_le_of_nonempty`,
  `ConicLinearProgram.objValueFun_increment_bounds`.
- `ConicLinearProgram.exists_pos_forall_Ioc_objValueFun_add_smul_eq_of_isPolyhedralProperCone`.

## Source correspondence

In `LuanKimYen_201215.tex`:
- Section 6, Theorem 6.1 (`\label{directional_derivative_2}`, lines 464–564):
  `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq_sInf_of_mem_range`,
  `ConicLinearProgram.hasERealDirDerivAt_objValueFun_of_not_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq_bot_of_not_mem_range`,
  `ConicLinearProgram.erealDirDeriv_objValueFun_eq`.
- Section 6, Proposition 6.2 (`\label{Thm2}`,
  lines 567–590; note that line 567 writes `h ∈ ℝᵐ` as a typographical slip for `h ∈ ℝⁿ`, since
  `c + t h` and `h^T x` take `h` in the objective space `ℝⁿ`, matching line 467):
  `ConicLinearProgram.le_objValueFun_add_smul`,
  `ConicLinearProgram.objValueFun_add_smul_le`,
  `ConicLinearProgram.objValueFun_add_smul_le_of_nonempty`,
  `ConicLinearProgram.objValueFun_increment_bounds`.
- Section 6, Theorem 6.4 (`\label{inc_psi}`,
  lines 603–661):
  `ConicLinearProgram.exists_pos_forall_Ioc_objValueFun_add_smul_eq_of_isPolyhedralProperCone`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2012_09330.ConicLinearProgram

/-! ### Private `EReal` and augmented-space helpers -/

private lemma neg_sSup_neg_image_eq_sInf {α : Type*} (f : α → ℝ) (S : Set α) :
    -sSup ((fun x ↦ ((-f x : ℝ) : EReal)) '' S) = sInf ((fun x ↦ (f x : EReal)) '' S) := by
  apply le_antisymm
  · rw [le_sInf_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.neg_le, ← EReal.coe_neg]
    exact le_sSup ⟨x, hx, rfl⟩
  · rw [EReal.le_neg, sSup_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.le_neg, ← EReal.coe_neg, neg_neg]
    exact sInf_le ⟨x, hx, rfl⟩

private lemma neg_coe_add_neg_eq_coe_add (r : ℝ) (z : EReal) :
    -((-r : EReal) + -z) = (r : EReal) + z := by
  induction z with
  | bot => simp
  | coe x =>
    rw [← EReal.coe_neg x, ← EReal.coe_neg r, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add]
    congr 1
    ring
  | top =>
    rw [EReal.neg_top, EReal.add_bot, EReal.neg_bot, EReal.coe_add_top]

private lemma ereal_coe_mul_neg_right (a : ℝ) (z : EReal) :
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

private lemma le_coe_add_coe_mul_sInf {r t : ℝ} (ht : 0 < t) {s : Set EReal} {v : EReal}
    (h : ∀ z ∈ s, v ≤ (r : EReal) + (t : EReal) * z) :
    v ≤ (r : EReal) + (t : EReal) * sInf s := by
  induction v with
  | bot => exact bot_le
  | top =>
    have hs_top : sInf s = ⊤ := by
      refine eq_top_iff.mpr (le_sInf fun z hz ↦ ?_)
      induction z with
      | bot =>
        have hzb := h ⊥ hz
        rw [EReal.coe_mul_bot_of_pos ht, EReal.add_bot] at hzb
        exact False.elim (not_le_of_gt (bot_lt_top : (⊥ : EReal) < ⊤) hzb)
      | coe x =>
        have hzx := h (x : EReal) hz
        rw [← EReal.coe_mul, ← EReal.coe_add] at hzx
        exact False.elim (not_le_of_gt (EReal.coe_lt_top _) hzx)
      | top => exact le_rfl
    rw [hs_top, EReal.coe_mul_top_of_pos ht, EReal.coe_add_top]
  | coe u =>
    have hle_s : (((u - r) / t : ℝ) : EReal) ≤ sInf s := by
      refine le_sInf fun z hz ↦ ?_
      induction z with
      | bot =>
        have hzb := h ⊥ hz
        rw [EReal.coe_mul_bot_of_pos ht, EReal.add_bot] at hzb
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe u) hzb)
      | coe x =>
        have hzx := h (x : EReal) hz
        rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzx
        exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ ht).mpr (by linarith))
      | top => exact le_top
    have hmul :
        (t : EReal) * (((u - r) / t : ℝ) : EReal) ≤ (t : EReal) * sInf s :=
      mul_le_mul_of_nonneg_left hle_s (EReal.coe_nonneg.mpr ht.le)
    refine Eq.trans_le ?_ (add_le_add le_rfl hmul)
    rw [← EReal.coe_mul, ← EReal.coe_add, mul_div_cancel₀ _ ht.ne', add_sub_cancel]

private lemma inner_toEuclideanLin_transpose_obj {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x ((Aᵀ).toEuclideanLin y) = inner ℝ (A.toEuclideanLin x) y := by
  have hadj : (Aᵀ).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_right]

/-! ### Section 6, Theorem 6.1: Directional derivative of `objValueFun` (`ψ`) -/

section ObjDirDeriv
variable {m n : ℕ}

private def dualRayFeasible (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c h : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  conicDualFeasible K A (c + t • h)

private lemma exists_Ioo_isConicDualStrictlyFeasible
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {c h : EuclideanSpace ℝ (Fin n)}
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∈ LinearMap.range (Aᵀ).toEuclideanLin) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo (-τ) τ, IsConicDualStrictlyFeasible K A (c + t • h) := by
  obtain ⟨y₀, hy₀A, hy₀K⟩ := isConicDualStrictlyFeasible_iff.mp hD
  obtain ⟨v, hv⟩ := hh
  let Kstar := ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))
  rw [coneGt_iff, sub_zero] at hy₀K
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ y₀ + t • v
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hφ0 : φ 0 ∈ interior (Kstar : Set (EuclideanSpace ℝ (Fin m))) := by
    simpa [φ] using hy₀K
  obtain ⟨τ, hτ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hφ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hφ0))
  refine ⟨τ, hτ, fun t ht ↦ isConicDualStrictlyFeasible_iff.mpr ⟨y₀ + t • v, ?_, ?_⟩⟩
  · rw [map_add, map_smul, hy₀A, hv]
  · rw [coneGt_iff, sub_zero]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht

private lemma isProperERealConvex_neg_objValueFun_ray
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : (conicPrimalFeasible K A b).Nonempty)
    (hbot : ⊥ < conicPrimalOptVal K A b c) :
    IsProperERealConvex (fun t : ℝ ↦ -objValueFun K A b (c + t • h)) := by
  obtain ⟨hf_bot, -, hf_conv⟩ :=
    isProperERealConvex_iff.mp (isProperERealConvex_neg_objValueFun hP hbot.ne')
  rw [isProperERealConvex_iff]
  refine ⟨fun t ↦ hf_bot (c + t • h), ⟨0, ?_⟩, fun t₁ t₂ u v hu hv huv ↦ ?_⟩
  · simp [hbot.ne']
  · have hlin : c + (u • t₁ + v • t₂) • h = u • (c + t₁ • h) + v • (c + t₂ • h) := by
      simp only [smul_eq_mul, add_smul, mul_smul, smul_add]
      calc c + (u • t₁ • h + v • t₂ • h)
          = (u + v) • c + (u • t₁ • h + v • t₂ • h) := by rw [huv, one_smul]
        _ = u • c + u • t₁ • h + (v • c + v • t₂ • h) := by rw [add_smul]; abel
    rw [hlin]
    exact hf_conv (c + t₁ • h) (c + t₂ • h) u v hu hv huv

private lemma isConvexMultifunction_dualRayFeasible
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (c h : EuclideanSpace ℝ (Fin n)) :
    IsConvexMultifunction (dualRayFeasible K A c h) := by
  rw [isConvexMultifunction_iff]
  rintro z₁ hz₁ z₂ hz₂ u v hu hv huv
  rw [mem_multifunctionGraph_iff, dualRayFeasible, mem_conicDualFeasible_iff] at hz₁ hz₂ ⊢
  refine ⟨?_, (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).convex
    hz₁.2 hz₂.2 hu hv huv⟩
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
    map_add, map_smul, hz₁.1, hz₂.1]
  calc u • (c + z₁.fst • h) + v • (c + z₂.fst • h)
      = (u + v) • c + (u * z₁.fst + v * z₂.fst) • h := by
          rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul]
          abel
    _ = c + (u * z₁.fst + v * z₂.fst) • h := by rw [huv, one_smul]

private lemma subdifferential_neg_objValueFun_ray_eq_convexCoderivative
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    {yOpt : EuclideanSpace ℝ (Fin m)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hyOpt : yOpt ∈ conicDualSolutions K A b c) :
    TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ -objValueFun K A b (c + t • h)) 0 =
      convexCoderivative (dualRayFeasible K A c h) 0 yOpt (-b) := by
  obtain ⟨hy_feas, hy_val⟩ := mem_conicDualSolutions_iff.mp hyOpt
  have hbot : ⊥ < conicPrimalOptVal K A b c :=
    (bot_lt_conicDualOptVal_of_nonempty ⟨yOpt, hy_feas⟩).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b c)
  obtain ⟨-, heq₀⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  let g : ℝ → EReal := fun t ↦ -objValueFun K A b (c + t • h)
  have hg0 : g 0 = ((-inner ℝ b yOpt : ℝ) : EReal) := by
    simp [g, objValueFun_apply, ← heq₀, ← hy_val, EReal.coe_neg]
  have hg0_bot : g 0 ≠ ⊥ := hg0 ▸ EReal.coe_ne_bot _
  have hg0_top : g 0 ≠ ⊤ := hg0 ▸ EReal.coe_ne_top _
  ext u
  change u ∈ TauCeti.subdifferential (innerₗ ℝ) g 0 ↔
    u ∈ convexCoderivative (dualRayFeasible K A c h) 0 yOpt (-b)
  rw [mem_subdifferential_inner_iff hg0_bot hg0_top, mem_convexCoderivative_iff_forall]
  have hy_ray : yOpt ∈ dualRayFeasible K A c h 0 := by simpa [dualRayFeasible] using hy_feas
  simp only [hy_ray, true_and]
  refine forall_congr' fun t ↦ ?_
  have hinner_u : inner ℝ u (t - 0) = u * t := by simp [RCLike.inner_apply, mul_comm]
  rw [hinner_u, hg0,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  rcases eq_or_ne (conicPrimalOptVal K A b (c + t • h)) ⊥ with hbot_t | hbot_t
  · have hgt_top : g t = ⊤ := by simp [g, objValueFun_apply, hbot_t]
    rw [hgt_top]
    simp only [le_top, true_iff]
    intro y hy
    exfalso
    rw [dualRayFeasible] at hy
    have hlt := (bot_lt_conicDualOptVal_of_nonempty ⟨y, hy⟩).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b (c + t • h))
    rw [hbot_t] at hlt
    exact lt_irrefl ⊥ hlt
  · obtain ⟨-, heq_t⟩ :=
      exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP (bot_lt_iff_ne_bot.mpr hbot_t)
    have hgt_eq : g t = -conicDualOptVal K A b (c + t • h) := by
      simp [g, objValueFun_apply, heq_t]
    rw [hgt_eq, EReal.le_neg, ← EReal.coe_neg, conicDualOptVal_le_iff]
    refine forall_congr' fun y ↦ ?_
    rw [dualRayFeasible, EReal.coe_le_coe_iff, inner_neg_left, inner_sub_right]
    exact imp_congr_right fun _ ↦ ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

private def augHead (w : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ w.ofLp (Fin.castSucc j)

private def augHeadLin (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := augHead
  map_add' w₁ w₂ := by ext j; simp [augHead]
  map_smul' r w := by ext j; simp [augHead]

private lemma continuous_augHead (m : ℕ) : Continuous (augHead (m := m)) :=
  (augHeadLin m).continuous_of_finiteDimensional

private def augAppend (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases t fun j ↦ y.ofLp j)

private lemma augHead_augAppend (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    augHead (augAppend y t) = y := by
  ext j
  simp [augHead, augAppend]

private lemma augAppend_last (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (augAppend y t).ofLp (Fin.last m) = t := by
  simp [augAppend]

private lemma inner_augAppend_left (b : EuclideanSpace ℝ (Fin m)) (u : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (augAppend b u) w = inner ℝ b (augHead w) + u * w.ofLp (Fin.last m) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [augAppend, augHead, mul_comm]

private def augZeroCone (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (m + 1))) where
  carrier := {w | augHead w ∈ K ∧ w.ofLp (Fin.last m) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at ha hb ⊢
    have hhead : augHead (a + b) = augHead a + augHead b := by
      ext j; simp [augHead]
    exact ⟨hhead ▸ K.add_mem ha.1 hb.1, by rw [ha.2, hb.2, add_zero]⟩
  zero_mem' := by
    have hhead : augHead (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by ext j; simp [augHead]
    exact ⟨hhead ▸ K.zero_mem, by simp⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, Pi.smul_apply] at ha ⊢
    have hhead : augHead (c • a) = c • augHead a := by ext j; simp [augHead]
    exact ⟨hhead ▸ K.smul_mem ha.1 c.2, by rw [ha.2, smul_zero]⟩
  isClosed' :=
    (K.isClosed.preimage (continuous_augHead m)).inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ (Fin.last m)))

private lemma mem_innerDual_augZeroCone_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {w : EuclideanSpace ℝ (Fin (m + 1))} :
    w ∈ ProperCone.innerDual (augZeroCone K : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔
      augHead w ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [ProperCone.mem_innerDual, ProperCone.mem_innerDual]
  constructor
  · intro hw x hx
    have hz : augAppend x 0 ∈ augZeroCone K := by
      change augHead (augAppend x 0) ∈ K ∧ (augAppend x 0).ofLp (Fin.last m) = 0
      rw [augHead_augAppend, augAppend_last]
      exact ⟨hx, rfl⟩
    have hinner := hw hz
    rw [inner_augAppend_left, zero_mul, add_zero] at hinner
    exact hinner
  · intro hw z hz
    change augHead z ∈ K ∧ z.ofLp (Fin.last m) = 0 at hz
    have hz_eq : z = augAppend (augHead z) (z.ofLp (Fin.last m)) := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [augAppend]
      · simp [augAppend, augHead]
    rw [hz_eq, inner_augAppend_left, hz.2, zero_mul, add_zero]
    exact hw hz.1

private lemma augAppend_mem_interior_innerDual_augZeroCone
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    (hy₀ : y₀ ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
      Set (EuclideanSpace ℝ (Fin m)))) (t : ℝ) :
    augAppend y₀ t ∈
      interior (ProperCone.innerDual (augZeroCone K : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
        Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine mem_interior.mpr ⟨augHead ⁻¹'
      interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m))),
    fun w hw ↦ ?_, isOpen_interior.preimage (continuous_augHead m), ?_⟩
  · change augHead w ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
      Set (EuclideanSpace ℝ (Fin m))) at hw
    exact mem_innerDual_augZeroCone_iff.mpr (interior_subset hw)
  · simp only [Set.mem_preimage, augHead_augAppend]
    exact hy₀

private def augDualMatrix (A : Matrix (Fin m) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun row k ↦ Fin.lastCases (-h.ofLp k) (fun j ↦ A j k) row

private lemma augDualMatrix_transpose_toEuclideanLin_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    ((augDualMatrix A h)ᵀ).toEuclideanLin w =
      (Aᵀ).toEuclideanLin (augHead w) - w.ofLp (Fin.last m) • h := by
  ext k
  change (((augDualMatrix A h)ᵀ) *ᵥ w.ofLp) k =
    ((Aᵀ) *ᵥ (augHead w).ofLp) k - w.ofLp (Fin.last m) * h.ofLp k
  simp only [augDualMatrix, augHead, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, WithLp.ofLp_toLp, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last]
  ring

private lemma augDualMatrix_toEuclideanLin_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (augDualMatrix A h).toEuclideanLin x = augAppend (A.toEuclideanLin x) (-inner ℝ x h) := by
  ext row
  refine Fin.lastCases ?_ (fun j ↦ ?_) row
  · change ((augDualMatrix A h) *ᵥ x.ofLp) (Fin.last m) =
      (augAppend (A.toEuclideanLin x) (-inner ℝ x h)).ofLp (Fin.last m)
    simp only [augDualMatrix, augAppend, Matrix.mulVec, dotProduct, Matrix.of_apply,
      WithLp.ofLp_toLp, Fin.lastCases_last, neg_mul, Finset.sum_neg_distrib, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
  · change ((augDualMatrix A h) *ᵥ x.ofLp) (Fin.castSucc j) =
      (augAppend (A.toEuclideanLin x) (-inner ℝ x h)).ofLp (Fin.castSucc j)
    simp [augDualMatrix, augAppend, Matrix.mulVec, dotProduct]

private lemma convexCoderivative_dualRayFeasible_eq_image_conicPrimalSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    {yOpt : EuclideanSpace ℝ (Fin m)}
    (hD : IsConicDualStrictlyFeasible K A c)
    (hyOpt : yOpt ∈ conicDualSolutions K A b c) :
    convexCoderivative (dualRayFeasible K A c h) 0 yOpt (-b) =
      (fun x ↦ -inner ℝ x h) '' conicPrimalSolutions K A b c := by
  obtain ⟨hy_feas, hy_val⟩ := mem_conicDualSolutions_iff.mp hyOpt
  have htop : conicDualOptVal K A b c < ⊤ :=
    hy_val ▸ EReal.coe_lt_top (inner ℝ b yOpt)
  obtain ⟨-, heq_opt⟩ := exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible hD htop
  have hD_aug :
      IsConicDualStrictlyFeasible (augZeroCone K) (augDualMatrix A (-h)) c := by
    obtain ⟨y₀, hy₀A, hy₀K⟩ := isConicDualStrictlyFeasible_iff.mp hD
    rw [coneGt_iff, sub_zero] at hy₀K
    rw [isConicDualStrictlyFeasible_iff]
    refine ⟨augAppend y₀ 0, ?_, ?_⟩
    · rw [augDualMatrix_transpose_toEuclideanLin_apply, augHead_augAppend, augAppend_last,
        zero_smul, sub_zero]
      exact hy₀A
    · rw [coneGt_iff, sub_zero]
      exact augAppend_mem_interior_innerDual_augZeroCone hy₀K 0
  ext u
  rw [mem_convexCoderivative_iff_forall]
  have hy_ray : yOpt ∈ dualRayFeasible K A c h 0 := by simpa [dualRayFeasible] using hy_feas
  simp only [hy_ray, true_and, Set.mem_image]
  have hiff_aug :
      (∀ t : ℝ, ∀ y ∈ dualRayFeasible K A c h t,
          inner ℝ u (t - 0) - inner ℝ (-b) (y - yOpt) ≤ 0) ↔
        ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
          ((augDualMatrix A (-h))ᵀ).toEuclideanLin w = c ∧
            coneGe (ProperCone.innerDual (augZeroCone K : Set (EuclideanSpace ℝ (Fin (m + 1)))))
              w 0 →
            inner ℝ (augAppend b (-u)) w ≤ inner ℝ b yOpt := by
    constructor
    · intro hall w ⟨hwA, hwK⟩
      rw [augDualMatrix_transpose_toEuclideanLin_apply, smul_neg, sub_neg_eq_add] at hwA
      rw [coneGe_iff, sub_zero, mem_innerDual_augZeroCone_iff] at hwK
      have hfeas : augHead w ∈ dualRayFeasible K A c h (-w.ofLp (Fin.last m)) := by
        rw [dualRayFeasible, mem_conicDualFeasible_iff]
        refine ⟨?_, hwK⟩
        rw [← hwA, neg_smul]
        abel
      have hle := hall (-w.ofLp (Fin.last m)) (augHead w) hfeas
      have hinner_u :
          inner ℝ u (-w.ofLp (Fin.last m) - 0) = -(u * w.ofLp (Fin.last m)) := by
        simp [RCLike.inner_apply, mul_comm]
      rw [hinner_u, inner_neg_left, inner_sub_right] at hle
      rw [inner_augAppend_left]
      linarith
    · intro hall t y hy
      rw [dualRayFeasible, mem_conicDualFeasible_iff] at hy
      have hw :
          ((augDualMatrix A (-h))ᵀ).toEuclideanLin (augAppend y (-t)) = c ∧
            coneGe (ProperCone.innerDual (augZeroCone K : Set (EuclideanSpace ℝ (Fin (m + 1)))))
              (augAppend y (-t)) 0 := by
        refine ⟨?_, ?_⟩
        · rw [augDualMatrix_transpose_toEuclideanLin_apply, augHead_augAppend, augAppend_last,
            smul_neg, sub_neg_eq_add, hy.1, neg_smul]
          abel
        · rw [coneGe_iff, sub_zero, mem_innerDual_augZeroCone_iff, augHead_augAppend]
          exact hy.2
      have hle := hall (augAppend y (-t)) hw
      rw [inner_augAppend_left, augHead_augAppend, augAppend_last] at hle
      have hinner_u : inner ℝ u (t - 0) = u * t := by simp [RCLike.inner_apply, mul_comm]
      rw [hinner_u, inner_neg_left, inner_sub_right]
      linarith
  rw [hiff_aug, conic_farkas_dual hD_aug]
  constructor
  · rintro ⟨x, hxK, hcx⟩
    rw [augDualMatrix_toEuclideanLin_apply, inner_neg_right, neg_neg, coneGe_iff] at hxK
    change augHead (augAppend (A.toEuclideanLin x) (inner ℝ x h) - augAppend b (-u)) ∈ K ∧
      (augAppend (A.toEuclideanLin x) (inner ℝ x h) - augAppend b (-u)).ofLp (Fin.last m) = 0
      at hxK
    have hhead_sub :
        augHead (augAppend (A.toEuclideanLin x) (inner ℝ x h) - augAppend b (-u)) =
          A.toEuclideanLin x - b := by
      ext j; simp [augHead, augAppend]
    have hlast_sub :
        (augAppend (A.toEuclideanLin x) (inner ℝ x h) - augAppend b (-u)).ofLp (Fin.last m) =
          inner ℝ x h - (-u) := by
      simp [augAppend]
    rw [hhead_sub, hlast_sub, sub_eq_zero] at hxK
    have hx_feas : x ∈ conicPrimalFeasible K A b := mem_conicPrimalFeasible_iff.mpr hxK.1
    have hx_le : inner ℝ b yOpt ≤ inner ℝ c x := inner_le_inner_of_feasible hx_feas hy_feas
    have hx_eq : inner ℝ c x = inner ℝ b yOpt := le_antisymm hcx hx_le
    refine ⟨x, mem_conicPrimalSolutions_iff.mpr ⟨hx_feas, ?_⟩, by linarith [hxK.2]⟩
    rw [hx_eq, hy_val, heq_opt]
  · rintro ⟨x, hx_sol, rfl⟩
    obtain ⟨hx_feas, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hx_sol
    refine ⟨x, ?_, ?_⟩
    · rw [augDualMatrix_toEuclideanLin_apply, inner_neg_right, neg_neg, coneGe_iff]
      have hsub_eq :
          augAppend (A.toEuclideanLin x) (inner ℝ x h) - augAppend b (inner ℝ x h) =
            augAppend (A.toEuclideanLin x - b) 0 := by
        ext row
        refine Fin.lastCases ?_ (fun j ↦ ?_) row
        · simp [augAppend]
        · simp [augAppend]
      rw [hsub_eq]
      change augHead (augAppend (A.toEuclideanLin x - b) 0) ∈ K ∧
        (augAppend (A.toEuclideanLin x - b) 0).ofLp (Fin.last m) = 0
      rw [augHead_augAppend, augAppend_last]
      exact ⟨mem_conicPrimalFeasible_iff.mp hx_feas, rfl⟩
    · exact EReal.coe_le_coe_iff.mp (by rw [hx_val, ← heq_opt, hy_val])

private lemma subdifferential_neg_objValueFun_ray_eq_image_conicPrimalSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c) :
    TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ -objValueFun K A b (c + t • h)) 0 =
      (fun x ↦ -inner ℝ x h) '' conicPrimalSolutions K A b c := by
  have hbot : ⊥ < conicPrimalOptVal K A b c :=
    (bot_lt_conicDualOptVal_of_nonempty hD.conicDualFeasible_nonempty).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b c)
  obtain ⟨⟨yOpt, hyOpt⟩, -⟩ := exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP hbot
  exact (subdifferential_neg_objValueFun_ray_eq_convexCoderivative hP hyOpt).trans
    (convexCoderivative_dualRayFeasible_eq_image_conicPrimalSolutions hD hyOpt)

private lemma objValueFun_quotient_eq_neg_ray_quotient
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : (conicPrimalFeasible K A b).Nonempty)
    (hbot : ⊥ < conicPrimalOptVal K A b c)
    {t : ℝ} (ht : 0 < t) :
    (objValueFun K A b (c + t • h) - objValueFun K A b c) / (t : EReal) =
      -((((-objValueFun K A b (c + (0 + t • (1 : ℝ)) • h)) -
          (-objValueFun K A b (c + (0 : ℝ) • h))) / (t : EReal))) := by
  simp only [zero_add, smul_eq_mul, mul_one, zero_smul, add_zero]
  have htop₀ : objValueFun K A b c ≠ ⊤ := (conicPrimalOptVal_lt_top_of_nonempty hP).ne
  have hbot₀ : objValueFun K A b c ≠ ⊥ := hbot.ne'
  set r₀ : ℝ := (objValueFun K A b c).toReal
  have hr₀ : objValueFun K A b c = (r₀ : EReal) := (EReal.coe_toReal htop₀ hbot₀).symm
  have htop_t : objValueFun K A b (c + t • h) ≠ ⊤ :=
    (conicPrimalOptVal_lt_top_of_nonempty hP).ne
  rcases eq_or_ne (objValueFun K A b (c + t • h)) ⊥ with hbot_t | hbot_t
  · have hdiv_bot : (⊥ - (r₀ : EReal)) / (t : EReal) = ⊥ := by
      rw [EReal.bot_sub, div_eq_mul_inv, ← EReal.coe_inv,
        EReal.bot_mul_coe_of_pos (inv_pos.mpr ht)]
    have hdiv_top : (⊤ - ((-r₀ : ℝ) : EReal)) / (t : EReal) = ⊤ := by
      rw [EReal.top_sub_coe, div_eq_mul_inv, ← EReal.coe_inv,
        EReal.top_mul_coe_of_pos (inv_pos.mpr ht)]
    rw [hbot_t, hr₀, EReal.neg_bot, ← EReal.coe_neg, hdiv_bot, hdiv_top, EReal.neg_top]
  · set rt : ℝ := (objValueFun K A b (c + t • h)).toReal
    have hrt : objValueFun K A b (c + t • h) = (rt : EReal) := (EReal.coe_toReal htop_t hbot_t).symm
    rw [hrt, hr₀, ← EReal.coe_neg, ← EReal.coe_neg, div_eq_mul_inv, div_eq_mul_inv,
      ← EReal.coe_inv, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_neg]
    congr 1
    ring

/-- **Theorem 6.1 (`HasERealDirDerivAt` in range `Aᵀ`)**:
when both `(P)` and `(D)` are strictly feasible and `h ∈ LinearMap.range (Aᵀ).toEuclideanLin`,
`objValueFun K A b` has extended-real directional derivative
`sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c)` at `c` in direction `h`. -/
theorem hasERealDirDerivAt_objValueFun_of_mem_range
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∈ LinearMap.range (Aᵀ).toEuclideanLin) :
    HasERealDirDerivAt (objValueFun K A b) c h
      (sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c)) := by
  have hP_ne : (conicPrimalFeasible K A b).Nonempty := hP.conicPrimalFeasible_nonempty
  have hbot : ⊥ < conicPrimalOptVal K A b c :=
    (bot_lt_conicDualOptVal_of_nonempty hD.conicDualFeasible_nonempty).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b c)
  let g : ℝ → EReal := fun t ↦ -objValueFun K A b (c + t • h)
  have hg : IsProperERealConvex g := isProperERealConvex_neg_objValueFun_ray hP_ne hbot
  have hg0 : g 0 ≠ ⊤ := by simp [g, objValueFun_apply, hbot.ne']
  obtain ⟨τ, hτ, hD_ray⟩ := exists_Ioo_isConicDualStrictlyFeasible hD hh
  have hdom : ∃ δ : ℝ, 0 < δ ∧ g δ ≠ ⊤ ∧ g (-δ) ≠ ⊤ := by
    refine ⟨τ / 2, half_pos hτ, ?_, ?_⟩
    · have hD1 := hD_ray (τ / 2) ⟨by linarith, by linarith⟩
      have hbot1 : ⊥ < conicPrimalOptVal K A b (c + (τ / 2) • h) :=
        (bot_lt_conicDualOptVal_of_nonempty hD1.conicDualFeasible_nonempty).trans_le
          (conicDualOptVal_le_conicPrimalOptVal K A b _)
      have hne1 : conicPrimalOptVal K A b (c + (τ / 2) • h) ≠ ⊥ := hbot1.ne'
      simp [g, objValueFun_apply, hne1]
    · have hD2 := hD_ray (-(τ / 2)) ⟨by linarith, by linarith⟩
      have hbot2 : ⊥ < conicPrimalOptVal K A b (c + (-(τ / 2)) • h) :=
        (bot_lt_conicDualOptVal_of_nonempty hD2.conicDualFeasible_nonempty).trans_le
          (conicDualOptVal_le_conicPrimalOptVal K A b _)
      have hne2 : conicPrimalOptVal K A b (c + (-(τ / 2)) • h) ≠ ⊥ := hbot2.ne'
      dsimp [g]
      rw [EReal.neg_eq_top_iff]
      exact hne2
  have hhas_g : HasERealDirDerivAt g 0 1 (erealDirDeriv g 0 1) := by
    rw [erealDirDeriv_eq_sInf_of_isProperERealConvex hg hg0 1]
    exact hasERealDirDerivAt_sInf_of_isProperERealConvex hg hg0 1
  have hdir_g :
      erealDirDeriv g 0 1 =
        sSup ((fun x ↦ ((-inner ℝ x h : ℝ) : EReal)) '' conicPrimalSolutions K A b c) := by
    rw [erealDirDeriv_one_eq_sSup_subdifferential hg hg0 hdom,
      subdifferential_neg_objValueFun_ray_eq_image_conicPrimalSolutions hP hD, ← Set.image_comp]
    rfl
  have hval_eq :
      -erealDirDeriv g 0 1 =
        sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c) := by
    rw [hdir_g, neg_sSup_neg_image_eq_sInf]
  rw [← hval_eq, hasERealDirDerivAt_iff]
  rw [hasERealDirDerivAt_iff] at hhas_g
  have hneg_tendsto := (Homeomorph.neg EReal).continuous.continuousAt.tendsto.comp hhas_g
  refine hneg_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (objValueFun_quotient_eq_neg_ray_quotient hP_ne hbot ht).symm

/-- **Theorem 6.1 (in range `Aᵀ`, `\label{directional_derivative_2}` / `\label{diff_psi}`)**:
when both `(P)` and `(D)` are strictly feasible and `h ∈ LinearMap.range (Aᵀ).toEuclideanLin`,
`erealDirDeriv (objValueFun K A b) c h` equals
`sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c)`. -/
theorem erealDirDeriv_objValueFun_eq_sInf_of_mem_range
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∈ LinearMap.range (Aᵀ).toEuclideanLin) :
    erealDirDeriv (objValueFun K A b) c h =
      sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c) :=
  (hasERealDirDerivAt_objValueFun_of_mem_range hP hD hh).erealDirDeriv_eq

/-- **Theorem 6.1 (`HasERealDirDerivAt` outside range `Aᵀ`)**:
when both `(P)` and `(D)` are strictly feasible and `h ∉ LinearMap.range (Aᵀ).toEuclideanLin`,
`objValueFun K A b` has extended-real directional derivative `⊥` at `c` in direction `h`. -/
theorem hasERealDirDerivAt_objValueFun_of_not_mem_range
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∉ LinearMap.range (Aᵀ).toEuclideanLin) :
    HasERealDirDerivAt (objValueFun K A b) c h ⊥ := by
  obtain ⟨y₀, hy₀A, -⟩ := isConicDualStrictlyFeasible_iff.mp hD
  have hP_ne : (conicPrimalFeasible K A b).Nonempty := hP.conicPrimalFeasible_nonempty
  have hbot : ⊥ < conicPrimalOptVal K A b c :=
    (bot_lt_conicDualOptVal_of_nonempty hD.conicDualFeasible_nonempty).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b c)
  have htop₀ : objValueFun K A b c ≠ ⊤ := (conicPrimalOptVal_lt_top_of_nonempty hP_ne).ne
  have hbot₀ : objValueFun K A b c ≠ ⊥ := hbot.ne'
  set r₀ : ℝ := (objValueFun K A b c).toReal
  have hr₀ : objValueFun K A b c = (r₀ : EReal) := (EReal.coe_toReal htop₀ hbot₀).symm
  rw [hasERealDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hbot_t : objValueFun K A b (c + t • h) = ⊥ := by
    by_contra hne_bot
    rw [objValueFun_apply] at hne_bot
    obtain ⟨⟨y₁, hy₁_sol⟩, -⟩ :=
      exists_dualSolution_and_optVal_eq_of_primalStrictlyFeasible hP (bot_lt_iff_ne_bot.mpr hne_bot)
    have hy₁A : (Aᵀ).toEuclideanLin y₁ = c + t • h :=
      (mem_conicDualFeasible_iff.mp (mem_conicDualSolutions_iff.mp hy₁_sol).1).1
    apply hh
    refine ⟨t⁻¹ • (y₁ - y₀), ?_⟩
    rw [map_smul, map_sub, hy₁A, hy₀A, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ ht_pos.ne', one_smul]
  rw [hbot_t, hr₀, EReal.bot_sub, div_eq_mul_inv, ← EReal.coe_inv,
    EReal.bot_mul_coe_of_pos (inv_pos.mpr ht_pos)]

/-- **Theorem 6.1 (outside range `Aᵀ`, `\label{directional_derivative_2}` / `\label{diff_psi}`)**:
when both `(P)` and `(D)` are strictly feasible and `h ∉ LinearMap.range (Aᵀ).toEuclideanLin`,
`erealDirDeriv (objValueFun K A b) c h = ⊥`. -/
theorem erealDirDeriv_objValueFun_eq_bot_of_not_mem_range
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∉ LinearMap.range (Aᵀ).toEuclideanLin) :
    erealDirDeriv (objValueFun K A b) c h = ⊥ :=
  (hasERealDirDerivAt_objValueFun_of_not_mem_range hP hD hh).erealDirDeriv_eq

/-- **Theorem 6.1**: when both `(P)` and
`(D)` are strictly feasible, for every direction `h : EuclideanSpace ℝ (Fin n)`,
`ψ'(c; h) = inf_{x ∈ 𝒮(P)} ⟪x, h⟫_ℝ` if `h ∈ LinearMap.range (Aᵀ).toEuclideanLin`, and `⊥`
otherwise. -/
theorem erealDirDeriv_objValueFun_eq
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hP : IsConicPrimalStrictlyFeasible K A b)
    (hD : IsConicDualStrictlyFeasible K A c) :
    (h ∈ LinearMap.range (Aᵀ).toEuclideanLin →
        erealDirDeriv (objValueFun K A b) c h =
          sInf ((fun x ↦ (inner ℝ x h : EReal)) '' conicPrimalSolutions K A b c)) ∧
      (h ∉ LinearMap.range (Aᵀ).toEuclideanLin →
        erealDirDeriv (objValueFun K A b) c h = ⊥) :=
  ⟨erealDirDeriv_objValueFun_eq_sInf_of_mem_range hP hD,
    erealDirDeriv_objValueFun_eq_bot_of_not_mem_range hP hD⟩

end ObjDirDeriv

/-! ### Section 6, Proposition 6.2: Global directional increment bounds for `objValueFun` (`ψ`) -/

section ObjIncrements
variable {m n : ℕ}

/-- **Proposition 6.2 (lower increment bound, `\label{Thm2}` / `\label{inc_psi_lower}`)**: for
every perturbation direction `h ∈ ℝⁿ` (written `h ∈ ℝᵐ` by a typographical slip in line 567 of the
paper) and every `t > 0`, `ψ(c) + t inf_{x ∈ ℱ(P)} ⟪h, x⟫_ℝ ≤ ψ(c + t • h)`. -/
theorem le_objValueFun_add_smul
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (h : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    objValueFun K A b c +
        (t : EReal) * sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalFeasible K A b) ≤
      objValueFun K A b (c + t • h) := by
  rcases Set.eq_empty_or_nonempty (conicPrimalFeasible K A b) with hempty | hne
  · have htop : objValueFun K A b (c + t • h) = ⊤ := by
      rw [objValueFun_apply, conicPrimalOptVal_eq_top_of_empty hempty]
    rw [htop]
    exact le_top
  · obtain ⟨x₀, hx₀⟩ := hne
    set S₁ : EReal := objValueFun K A b c
    set S₂ : EReal := sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalFeasible K A b)
    have hmem₀ :
        (inner ℝ h x₀ : EReal) ∈ (fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalFeasible K A b :=
      ⟨x₀, hx₀, rfl⟩
    have hS₁_top : S₁ ≠ ⊤ := (conicPrimalOptVal_lt_top_of_nonempty ⟨x₀, hx₀⟩).ne
    have hS₂_top : S₂ ≠ ⊤ := ((sInf_le hmem₀).trans_lt (EReal.coe_lt_top (inner ℝ h x₀))).ne
    rcases eq_or_ne S₁ ⊥ with hS₁_bot | hS₁_bot
    · rw [hS₁_bot, EReal.bot_add]
      exact bot_le
    rcases eq_or_ne S₂ ⊥ with hS₂_bot | hS₂_bot
    · rw [hS₂_bot, EReal.coe_mul_bot_of_pos ht, EReal.add_bot]
      exact bot_le
    · set r₁ : ℝ := S₁.toReal
      set r₂ : ℝ := S₂.toReal
      have hr₁ : S₁ = (r₁ : EReal) := (EReal.coe_toReal hS₁_top hS₁_bot).symm
      have hr₂ : S₂ = (r₂ : EReal) := (EReal.coe_toReal hS₂_top hS₂_bot).symm
      rw [hr₁, hr₂, ← EReal.coe_mul, ← EReal.coe_add, objValueFun_apply, le_conicPrimalOptVal_iff]
      intro x hx
      have hmem :
          (inner ℝ h x : EReal) ∈ (fun y ↦ (inner ℝ h y : EReal)) '' conicPrimalFeasible K A b :=
        ⟨x, hx, rfl⟩
      have hle₁ : r₁ ≤ inner ℝ c x :=
        EReal.coe_le_coe_iff.mp (hr₁ ▸ conicPrimalOptVal_le_of_mem hx)
      have hle₂ : r₂ ≤ inner ℝ h x :=
        EReal.coe_le_coe_iff.mp (hr₂ ▸ sInf_le hmem)
      rw [EReal.coe_le_coe_iff, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      nlinarith

/-- **Proposition 6.2 (upper increment bound, `\label{Thm2}` / `\label{inc_psi_upper}`)**: when
`objValueFun K A b c ≠ ⊥`, for every perturbation direction `h ∈ ℝⁿ` and every `t > 0`,
`ψ(c + t • h) ≤ ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ`. -/
theorem objValueFun_add_smul_le
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hbot : objValueFun K A b c ≠ ⊥)
    (h : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    objValueFun K A b (c + t • h) ≤
      objValueFun K A b c +
        (t : EReal) * sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalSolutions K A b c) := by
  rcases Set.eq_empty_or_nonempty (conicPrimalSolutions K A b c) with hempty | ⟨x₀, hx₀⟩
  · rw [hempty, Set.image_empty, sInf_empty, EReal.coe_mul_top_of_pos ht,
      EReal.add_top_of_ne_bot hbot]
    exact le_top
  · obtain ⟨hx₀_feas, hx₀_val⟩ := mem_conicPrimalSolutions_iff.mp hx₀
    have htop : objValueFun K A b c ≠ ⊤ := by
      rw [objValueFun_apply, ← hx₀_val]
      exact EReal.coe_ne_top _
    set r : ℝ := (objValueFun K A b c).toReal
    have hr : objValueFun K A b c = (r : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hr]
    refine le_coe_add_coe_mul_sInf ht ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx_feas, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hx
    have hcx : inner ℝ c x = r :=
      EReal.coe_eq_coe_iff.mp (hx_val.trans (objValueFun_apply K A b c ▸ hr))
    rw [← EReal.coe_mul, ← EReal.coe_add, objValueFun_apply]
    refine (conicPrimalOptVal_le_of_mem hx_feas).trans_eq ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hcx]

/-- **Proposition 6.2 (upper increment bound when `𝒮(P)` is nonempty)**:
if `(conicPrimalSolutions K A b c).Nonempty`, then for every direction `h` and `t > 0`,
`ψ(c + t • h) ≤ ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ`. -/
theorem objValueFun_add_smul_le_of_nonempty
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hSol : (conicPrimalSolutions K A b c).Nonempty)
    (h : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    objValueFun K A b (c + t • h) ≤
      objValueFun K A b c +
        (t : EReal) * sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalSolutions K A b c) := by
  obtain ⟨x₀, hx₀⟩ := hSol
  have hbot : objValueFun K A b c ≠ ⊥ := by
    rw [objValueFun_apply, ← (mem_conicPrimalSolutions_iff.mp hx₀).2]
    exact EReal.coe_ne_bot _
  exact objValueFun_add_smul_le hbot h ht

/-- **Proposition 6.2 (combined two-sided increment estimates)**: when
`objValueFun K A b c ≠ ⊥`, for every direction `h` and `t > 0`, `ψ(c + t • h)` is bracketed between
`ψ(c) + t inf_{x ∈ ℱ(P)} ⟪h, x⟫_ℝ` and `ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ`. -/
theorem objValueFun_increment_bounds
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin n)}
    (hbot : objValueFun K A b c ≠ ⊥)
    (h : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    objValueFun K A b c +
        (t : EReal) * sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalFeasible K A b) ≤
      objValueFun K A b (c + t • h) ∧
    objValueFun K A b (c + t • h) ≤
      objValueFun K A b c +
        (t : EReal) * sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalSolutions K A b c) :=
  ⟨le_objValueFun_add_smul h ht, objValueFun_add_smul_le hbot h ht⟩

end ObjIncrements

/-! ### Section 6, Theorem 6.4: Exact polyhedral small-step increment formula for `objValueFun` -/

section PolyhedralObjIncrements
variable {m n : ℕ}

@[elab_as_elim]
private def finTripleCases {n m : ℕ} {motive : Fin (n + n + m) → Sort*}
    (fst : ∀ i : Fin n, motive (Fin.castAdd m (Fin.castAdd n i)))
    (snd : ∀ i : Fin n, motive (Fin.castAdd m (Fin.natAdd n i)))
    (thd : ∀ j : Fin m, motive (Fin.natAdd (n + n) j))
    (idx : Fin (n + n + m)) : motive idx :=
  Fin.addCases (motive := motive)
    (Fin.addCases (motive := fun ij ↦ motive (Fin.castAdd m ij)) fst snd) thd idx

@[simp] private lemma finTripleCases_fst {n m : ℕ} {α : Sort*}
    (fst : Fin n → α) (snd : Fin n → α) (thd : Fin m → α) (i : Fin n) :
    finTripleCases fst snd thd (Fin.castAdd m (Fin.castAdd n i)) = fst i := by
  simp [finTripleCases]

private lemma finTripleCases_snd {n m : ℕ} {α : Sort*}
    (fst : Fin n → α) (snd : Fin n → α) (thd : Fin m → α) (i : Fin n) :
    finTripleCases fst snd thd (Fin.castAdd m (Fin.natAdd n i)) = snd i := by
  dsimp [finTripleCases]
  rw [Fin.addCases_left, Fin.addCases_right]

@[simp] private lemma finTripleCases_snd_addNat {n m : ℕ} {α : Sort*}
    (fst : Fin n → α) (snd : Fin n → α) (thd : Fin m → α) (i : Fin n) :
    finTripleCases fst snd thd (Fin.castAdd m (i.addNat n)) = snd i := by
  rw [← Fin.natAdd_eq_addNat, finTripleCases_snd]

@[simp] private lemma finTripleCases_thd {n m : ℕ} {α : Sort*}
    (fst : Fin n → α) (snd : Fin n → α) (thd : Fin m → α) (j : Fin m) :
    finTripleCases fst snd thd (Fin.natAdd (n + n) j) = thd j := by
  dsimp [finTripleCases]
  rw [Fin.addCases_right]

private def tripleVec (u v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + n + m)) :=
  WithLp.toLp 2 (finTripleCases (fun i ↦ u.ofLp i) (fun i ↦ v.ofLp i) (fun j ↦ w.ofLp j))

private def tripleFst (z : EuclideanSpace ℝ (Fin (n + n + m))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd m (Fin.castAdd n i))

private def tripleSnd (z : EuclideanSpace ℝ (Fin (n + n + m))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd m (Fin.natAdd n i))

private def tripleThd (z : EuclideanSpace ℝ (Fin (n + n + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd (n + n) j)

private def tripleFstLin (m n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := tripleFst
  map_add' _ _ := by ext i; simp [tripleFst]
  map_smul' _ _ := by ext i; simp [tripleFst]

private def tripleSndLin (m n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := tripleSnd
  map_add' _ _ := by ext i; simp [tripleSnd]
  map_smul' _ _ := by ext i; simp [tripleSnd]

private def tripleThdLin (m n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := tripleThd
  map_add' _ _ := by ext j; simp [tripleThd]
  map_smul' _ _ := by ext j; simp [tripleThd]

private lemma continuous_tripleFst (m n : ℕ) : Continuous (tripleFst (m := m) (n := n)) :=
  (tripleFstLin m n).continuous_of_finiteDimensional

private lemma continuous_tripleSnd (m n : ℕ) : Continuous (tripleSnd (m := m) (n := n)) :=
  (tripleSndLin m n).continuous_of_finiteDimensional

private lemma continuous_tripleThd (m n : ℕ) : Continuous (tripleThd (m := m) (n := n)) :=
  (tripleThdLin m n).continuous_of_finiteDimensional

private lemma tripleFst_tripleVec (u v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    tripleFst (tripleVec u v w) = u := by
  ext i
  simp [tripleFst, tripleVec]

private lemma tripleSnd_tripleVec (u v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    tripleSnd (tripleVec u v w) = v := by
  ext i
  simp [tripleSnd, tripleVec]

private lemma tripleThd_tripleVec (u v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    tripleThd (tripleVec u v w) = w := by
  ext j
  simp [tripleThd, tripleVec]

private lemma tripleVec_add (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n))
    (w₁ w₂ : EuclideanSpace ℝ (Fin m)) :
    tripleVec u₁ v₁ w₁ + tripleVec u₂ v₂ w₂ = tripleVec (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := by
  ext idx
  refine finTripleCases (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) idx
  · change (tripleVec u₁ v₁ w₁).ofLp _ + (tripleVec u₂ v₂ w₂).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]
  · change (tripleVec u₁ v₁ w₁).ofLp _ + (tripleVec u₂ v₂ w₂).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]
  · change (tripleVec u₁ v₁ w₁).ofLp _ + (tripleVec u₂ v₂ w₂).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]

private lemma tripleVec_smul (t : ℝ) (u v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    t • tripleVec u v w = tripleVec (t • u) (t • v) (t • w) := by
  ext idx
  refine finTripleCases (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) idx
  · change t * (tripleVec u v w).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]
  · change t * (tripleVec u v w).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]
  · change t * (tripleVec u v w).ofLp _ = (tripleVec _ _ _).ofLp _
    simp [tripleVec]

private lemma inner_tripleVec (z₁ z₂ : EuclideanSpace ℝ (Fin (n + n + m))) :
    inner ℝ z₁ z₂ =
      inner ℝ (tripleFst z₁) (tripleFst z₂) +
        inner ℝ (tripleSnd z₁) (tripleSnd z₂) +
        inner ℝ (tripleThd z₁) (tripleThd z₂) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_add, Fin.sum_univ_add]
  simp [tripleFst, tripleSnd, tripleThd, add_assoc]

private lemma inner_tripleVec_left (u v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin (n + n + m))) :
    inner ℝ (tripleVec u v w) z =
      inner ℝ u (tripleFst z) + inner ℝ v (tripleSnd z) + inner ℝ w (tripleThd z) := by
  rw [inner_tripleVec, tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec]

private def liftMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (n + n + m)) (Fin m) ℝ :=
  Matrix.of (finTripleCases (fun i j ↦ A j i) (fun i j ↦ -A j i)
    (fun j₁ j₂ ↦ if j₁ = j₂ then 1 else 0))

private lemma liftMatrix_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (liftMatrix A).toEuclideanLin y =
      tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y := by
  ext idx
  refine finTripleCases (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) idx
  · change ((liftMatrix A) *ᵥ y.ofLp) _ = (tripleVec _ _ _).ofLp _
    simp [liftMatrix, tripleVec, Matrix.mulVec, dotProduct]
  · change ((liftMatrix A) *ᵥ y.ofLp) _ = (tripleVec _ _ _).ofLp _
    simp [liftMatrix, tripleVec, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  · change ((liftMatrix A) *ᵥ y.ofLp) _ = (tripleVec _ _ _).ofLp _
    simp [liftMatrix, tripleVec, Matrix.mulVec, dotProduct]

private lemma liftMatrix_transpose_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n + m))) :
    ((liftMatrix A)ᵀ).toEuclideanLin z =
      A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z) + tripleThd z := by
  apply ext_inner_left ℝ
  intro y
  rw [inner_toEuclideanLin_transpose_obj, liftMatrix_toEuclideanLin_apply, inner_tripleVec_left,
    inner_neg_left]
  have h1 : inner ℝ ((Aᵀ).toEuclideanLin y) (tripleFst z) =
      inner ℝ y (A.toEuclideanLin (tripleFst z)) := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose_obj, real_inner_comm]
  have h2 : inner ℝ ((Aᵀ).toEuclideanLin y) (tripleSnd z) =
      inner ℝ y (A.toEuclideanLin (tripleSnd z)) := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose_obj, real_inner_comm]
  rw [h1, h2, inner_add_right, inner_sub_right]
  ring

private def liftCone (n : ℕ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (n + n + m))) where
  carrier := {z | tripleFst z ∈ ProperCone.nonnegOrthant (Fin n) ∧
    tripleSnd z ∈ ProperCone.nonnegOrthant (Fin n) ∧
    tripleThd z ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have h1 : tripleFst (a + b) = tripleFst a + tripleFst b := by ext i; simp [tripleFst]
    have h2 : tripleSnd (a + b) = tripleSnd a + tripleSnd b := by ext i; simp [tripleSnd]
    have h3 : tripleThd (a + b) = tripleThd a + tripleThd b := by ext j; simp [tripleThd]
    exact ⟨h1 ▸ (ProperCone.nonnegOrthant (Fin n)).add_mem ha.1 hb.1,
      h2 ▸ (ProperCone.nonnegOrthant (Fin n)).add_mem ha.2.1 hb.2.1,
      h3 ▸ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).add_mem ha.2.2 hb.2.2⟩
  zero_mem' := by
    have h1 : tripleFst (0 : EuclideanSpace ℝ (Fin (n + n + m))) = 0 := by ext i; simp [tripleFst]
    have h2 : tripleSnd (0 : EuclideanSpace ℝ (Fin (n + n + m))) = 0 := by ext i; simp [tripleSnd]
    have h3 : tripleThd (0 : EuclideanSpace ℝ (Fin (n + n + m))) = 0 := by ext j; simp [tripleThd]
    exact ⟨h1 ▸ (ProperCone.nonnegOrthant (Fin n)).zero_mem,
      h2 ▸ (ProperCone.nonnegOrthant (Fin n)).zero_mem,
      h3 ▸ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).zero_mem⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 : tripleFst (c • a) = c • tripleFst a := by ext i; simp [tripleFst]
    have h2 : tripleSnd (c • a) = c • tripleSnd a := by ext i; simp [tripleSnd]
    have h3 : tripleThd (c • a) = c • tripleThd a := by ext j; simp [tripleThd]
    exact ⟨h1 ▸ (ProperCone.nonnegOrthant (Fin n)).smul_mem ha.1 c.2,
      h2 ▸ (ProperCone.nonnegOrthant (Fin n)).smul_mem ha.2.1 c.2,
      h3 ▸ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).smul_mem ha.2.2 c.2⟩
  isClosed' :=
    ((ProperCone.nonnegOrthant (Fin n)).isClosed.preimage (continuous_tripleFst m n)).inter
      (((ProperCone.nonnegOrthant (Fin n)).isClosed.preimage (continuous_tripleSnd m n)).inter
        ((ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).isClosed.preimage
          (continuous_tripleThd m n)))

private lemma mem_innerDual_liftCone_iff
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    {z : EuclideanSpace ℝ (Fin (n + n + m))} :
    z ∈ ProperCone.innerDual (liftCone n K : Set (EuclideanSpace ℝ (Fin (n + n + m)))) ↔
      tripleFst z ∈ ProperCone.nonnegOrthant (Fin n) ∧
        tripleSnd z ∈ ProperCone.nonnegOrthant (Fin n) ∧
        tripleThd z ∈ K := by
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · rw [ProperCone.mem_nonnegOrthant_iff]
      intro i
      have hmem : tripleVec (EuclideanSpace.single i (1 : ℝ)) 0 0 ∈ liftCone n K := by
        change tripleFst _ ∈ _ ∧ tripleSnd _ ∈ _ ∧ tripleThd _ ∈ _
        rw [tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec]
        refine ⟨?_, (ProperCone.nonnegOrthant (Fin n)).zero_mem,
          (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).zero_mem⟩
        rw [ProperCone.mem_nonnegOrthant_iff]
        intro j
        simp only [PiLp.single_apply]
        split_ifs <;> norm_num
      have hinner := hz hmem
      rw [inner_tripleVec_left, inner_zero_left, inner_zero_left, add_zero, add_zero,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at hinner
      exact hinner
    · rw [ProperCone.mem_nonnegOrthant_iff]
      intro i
      have hmem : tripleVec 0 (EuclideanSpace.single i (1 : ℝ)) 0 ∈ liftCone n K := by
        change tripleFst _ ∈ _ ∧ tripleSnd _ ∈ _ ∧ tripleThd _ ∈ _
        rw [tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec]
        refine ⟨(ProperCone.nonnegOrthant (Fin n)).zero_mem, ?_,
          (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))).zero_mem⟩
        rw [ProperCone.mem_nonnegOrthant_iff]
        intro j
        simp only [PiLp.single_apply]
        split_ifs <;> norm_num
      have hinner := hz hmem
      rw [inner_tripleVec_left, inner_zero_left, inner_zero_left, zero_add, add_zero,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at hinner
      exact hinner
    · rw [← ProperCone.innerDual_innerDual (C := K), ProperCone.mem_innerDual]
      intro y hy
      have hmem : tripleVec 0 0 y ∈ liftCone n K := by
        change tripleFst _ ∈ _ ∧ tripleSnd _ ∈ _ ∧ tripleThd _ ∈ _
        rw [tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec]
        exact ⟨(ProperCone.nonnegOrthant (Fin n)).zero_mem,
          (ProperCone.nonnegOrthant (Fin n)).zero_mem, hy⟩
      have hinner := hz hmem
      rw [inner_tripleVec_left, inner_zero_left, inner_zero_left, zero_add, zero_add] at hinner
      exact hinner
  · rintro ⟨hz1, hz2, hz3⟩ w hw
    change tripleFst w ∈ ProperCone.nonnegOrthant (Fin n) ∧
      tripleSnd w ∈ ProperCone.nonnegOrthant (Fin n) ∧
      tripleThd w ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) at hw
    rw [inner_tripleVec]
    have h1 : 0 ≤ inner ℝ (tripleFst w) (tripleFst z) := by
      have hsd := (ProperCone.isSelfDual_nonnegOrthant (Fin n)).innerDual_eq
      rw [← hsd] at hz1
      exact (ProperCone.mem_innerDual.mp hz1) hw.1
    have h2 : 0 ≤ inner ℝ (tripleSnd w) (tripleSnd z) := by
      have hsd := (ProperCone.isSelfDual_nonnegOrthant (Fin n)).innerDual_eq
      rw [← hsd] at hz2
      exact (ProperCone.mem_innerDual.mp hz2) hw.2.1
    have h3 : 0 ≤ inner ℝ (tripleThd w) (tripleThd z) := by
      rw [real_inner_comm]
      exact (ProperCone.mem_innerDual.mp hw.2.2) hz3
    linarith

private lemma isPolyhedralProperCone_liftCone
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} (hK : IsPolyhedralProperCone K) :
    IsPolyhedralProperCone (liftCone n K) := by
  have hKstar :
      IsPolyhedralProperCone (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))) :=
    isPolyhedralProperCone_innerDual_iff.mpr hK
  rw [isPolyhedralProperCone_iff] at hKstar ⊢
  obtain ⟨k, B, hKB⟩ := hKstar
  let B_lift : Matrix (Fin (n + n + k)) (Fin (n + n + m)) ℝ :=
    Matrix.of (finTripleCases
      (fun i₁ ↦ finTripleCases (fun j₁ ↦ if i₁ = j₁ then 1 else 0) (fun _ ↦ 0) (fun _ ↦ 0))
      (fun i₂ ↦ finTripleCases (fun _ ↦ 0) (fun j₂ ↦ if i₂ = j₂ then 1 else 0) (fun _ ↦ 0))
      (fun r ↦ finTripleCases (fun _ ↦ 0) (fun _ ↦ 0) (fun j ↦ B r j)))
  have hB_lift_apply : ∀ z : EuclideanSpace ℝ (Fin (n + n + m)),
      B_lift.toEuclideanLin z =
        tripleVec (tripleFst z) (tripleSnd z) (B.toEuclideanLin (tripleThd z)) := by
    intro z
    ext idx
    refine finTripleCases (fun i ↦ ?_) (fun i ↦ ?_) (fun r ↦ ?_) idx
    · change (B_lift *ᵥ z.ofLp) _ = (tripleVec _ _ _).ofLp _
      simp [B_lift, tripleVec, tripleFst, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    · change (B_lift *ᵥ z.ofLp) _ = (tripleVec _ _ _).ofLp _
      simp [B_lift, tripleVec, tripleSnd, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    · change (B_lift *ᵥ z.ofLp) _ = (tripleVec _ _ _).ofLp _
      simp [B_lift, tripleVec, tripleThd, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  refine ⟨n + n + k, B_lift, ?_⟩
  ext z
  change (tripleFst z ∈ ProperCone.nonnegOrthant (Fin n) ∧
      tripleSnd z ∈ ProperCone.nonnegOrthant (Fin n) ∧
      tripleThd z ∈ (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m)))) ↔
    ∀ idx : Fin (n + n + k), 0 ≤ (B_lift.toEuclideanLin z).ofLp idx
  rw [hKB, Set.mem_ofPred_eq, ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
  simp only [hB_lift_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩ idx
    refine finTripleCases (fun i ↦ ?_) (fun i ↦ ?_) (fun r ↦ ?_) idx
    · simp only [tripleVec, WithLp.ofLp_toLp, finTripleCases_fst]
      exact h1 i
    · simp only [tripleVec, WithLp.ofLp_toLp, finTripleCases_snd]
      exact h2 i
    · simp only [tripleVec, WithLp.ofLp_toLp, finTripleCases_thd]
      exact h3 r
  · intro hall
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := hall (Fin.castAdd k (Fin.castAdd n i))
      simpa only [tripleVec, WithLp.ofLp_toLp, finTripleCases_fst] using hi
    · have hi := hall (Fin.castAdd k (Fin.natAdd n i))
      simpa only [tripleVec, WithLp.ofLp_toLp, finTripleCases_snd] using hi
    · have hr := hall (Fin.natAdd (n + n) r)
      simpa only [tripleVec, WithLp.ofLp_toLp, finTripleCases_thd] using hr

private lemma mem_conicPrimalFeasible_lift_iff
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
    (c' : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ conicPrimalFeasible (liftCone n K) (liftMatrix A) (tripleVec c' (-c') 0) ↔
      y ∈ conicDualFeasible K A c' := by
  rw [mem_conicPrimalFeasible_iff, coneGe_iff, mem_conicDualFeasible_iff,
    liftMatrix_toEuclideanLin_apply]
  change tripleFst (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) ∈ ProperCone.nonnegOrthant (Fin n) ∧
    tripleSnd (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) ∈ ProperCone.nonnegOrthant (Fin n) ∧
    tripleThd (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m))) ↔ _
  have h1 : tripleFst (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) = (Aᵀ).toEuclideanLin y - c' := by
    ext i; simp [tripleFst, tripleVec]
  have h2 : tripleSnd (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) = -((Aᵀ).toEuclideanLin y) - (-c') := by
    ext i; simp [tripleSnd, tripleVec]
  have h3 : tripleThd (tripleVec ((Aᵀ).toEuclideanLin y) (-((Aᵀ).toEuclideanLin y)) y -
      tripleVec c' (-c') 0) = y := by
    ext j; simp [tripleThd, tripleVec]
  rw [h1, h2, h3, ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨ha, hb, hyK⟩
    refine ⟨?_, hyK⟩
    ext i
    refine le_antisymm ?_ ?_
    · have hi := hb i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply] at hi
      linarith
    · have hi := ha i
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at hi
      linarith
  · rintro ⟨hyA, hyK⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, hyK⟩
    · simp [hyA]
    · simp [hyA]

private lemma rhsValueFun_lift_eq_neg_conicDualOptVal
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c' : EuclideanSpace ℝ (Fin n)) :
    rhsValueFun (liftCone n K) (liftMatrix A) (-b) (tripleVec c' (-c') 0) =
      -conicDualOptVal K A b c' := by
  have hfeas :
      conicPrimalFeasible (liftCone n K) (liftMatrix A) (tripleVec c' (-c') 0) =
        conicDualFeasible K A c' :=
    Set.ext (mem_conicPrimalFeasible_lift_iff K A c')
  rw [rhsValueFun_apply, conicPrimalOptVal_def, conicDualOptVal_def, hfeas]
  apply le_antisymm
  · rw [EReal.le_neg, sSup_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [EReal.le_neg, ← EReal.coe_neg, ← inner_neg_left]
    exact sInf_le ⟨y, hy, rfl⟩
  · rw [le_sInf_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [EReal.neg_le, ← EReal.coe_neg, inner_neg_left, neg_neg]
    exact le_sSup ⟨y, hy, rfl⟩

private lemma lifted_dual_sSup_eq_neg_sInf_conicPrimalSolutions
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (heq_opt : conicDualOptVal K A b c = conicPrimalOptVal K A b c) :
    sSup ((fun z ↦ (inner ℝ (tripleVec h (-h) 0) z : EReal)) ''
        {z ∈ conicDualFeasible (liftCone n K) (liftMatrix A) (-b) |
          (inner ℝ (tripleVec c (-c) 0) z : EReal) =
            rhsValueFun (liftCone n K) (liftMatrix A) (-b) (tripleVec c (-c) 0)}) =
      -sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalSolutions K A b c) := by
  rw [← neg_sSup_neg_image_eq_sInf, neg_neg]
  congr 1
  ext α
  simp only [Set.mem_image, mem_conicDualFeasible_iff,
    mem_innerDual_liftCone_iff, liftMatrix_transpose_toEuclideanLin_apply,
    rhsValueFun_lift_eq_neg_conicDualOptVal, heq_opt]
  constructor
  · rintro ⟨z, ⟨⟨hzA, hz1, hz2, hz3⟩, hz_val⟩, rfl⟩
    let x : EuclideanSpace ℝ (Fin n) := tripleSnd z - tripleFst z
    have hAx : A.toEuclideanLin x - b = tripleThd z := by
      have hsub : A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z) + tripleThd z =
          -b := hzA
      have hx_lin : A.toEuclideanLin x =
          A.toEuclideanLin (tripleSnd z) - A.toEuclideanLin (tripleFst z) := by
        simp [x, map_sub]
      rw [hx_lin]
      calc A.toEuclideanLin (tripleSnd z) - A.toEuclideanLin (tripleFst z) - b
          = -(A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z)) + (-b) := by abel
        _ = -(A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z)) +
              (A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z) + tripleThd z) := by
            rw [hsub]
        _ = tripleThd z := by abel
    have hx_feas : x ∈ conicPrimalFeasible K A b := by
      rw [mem_conicPrimalFeasible_iff, coneGe_iff, hAx]
      exact hz3
    have hc_inner : inner ℝ (tripleVec c (-c) 0) z = -inner ℝ c x := by
      rw [inner_tripleVec_left, inner_neg_left, inner_zero_left, add_zero, inner_sub_right]
      ring
    have hh_inner : inner ℝ (tripleVec h (-h) 0) z = -inner ℝ h x := by
      rw [inner_tripleVec_left, inner_neg_left, inner_zero_left, add_zero, inner_sub_right]
      ring
    have hx_val : (inner ℝ c x : EReal) = conicPrimalOptVal K A b c := by
      rw [hc_inner, EReal.coe_neg] at hz_val
      exact neg_inj.mp hz_val
    refine ⟨x, mem_conicPrimalSolutions_iff.mpr ⟨hx_feas, hx_val⟩, ?_⟩
    rw [hh_inner]
  · rintro ⟨x, hx_sol, rfl⟩
    obtain ⟨hx_feas, hx_val⟩ := mem_conicPrimalSolutions_iff.mp hx_sol
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (-x.ofLp i) 0
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (x.ofLp i) 0
    let w : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x - b
    let z : EuclideanSpace ℝ (Fin (n + n + m)) := tripleVec u v w
    have hvu : v - u = x := by
      ext i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, u, v]
      rcases le_total 0 (x.ofLp i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    have hz1 : tripleFst z ∈ ProperCone.nonnegOrthant (Fin n) := by
      rw [tripleFst_tripleVec, ProperCone.mem_nonnegOrthant_iff]
      intro i
      exact le_max_right _ _
    have hz2 : tripleSnd z ∈ ProperCone.nonnegOrthant (Fin n) := by
      rw [tripleSnd_tripleVec, ProperCone.mem_nonnegOrthant_iff]
      intro i
      exact le_max_right _ _
    have hz3 : tripleThd z ∈ K := by
      rw [tripleThd_tripleVec]
      exact mem_conicPrimalFeasible_iff.mp hx_feas
    have hzA :
        A.toEuclideanLin (tripleFst z) - A.toEuclideanLin (tripleSnd z) + tripleThd z = -b := by
      rw [tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec]
      have hsub : A.toEuclideanLin u - A.toEuclideanLin v = -A.toEuclideanLin x := by
        rw [← map_sub, ← map_neg, ← hvu, neg_sub]
      rw [hsub]
      dsimp [w]
      abel
    have huv : u - v = -x := by
      rw [← hvu]
      abel
    have hc_inner : inner ℝ (tripleVec c (-c) 0) z = -inner ℝ c x := by
      rw [inner_tripleVec_left, tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec,
        inner_neg_left, inner_zero_left, add_zero, ← sub_eq_add_neg, ← inner_sub_right, huv,
        inner_neg_right]
    have hh_inner : inner ℝ (tripleVec h (-h) 0) z = -inner ℝ h x := by
      rw [inner_tripleVec_left, tripleFst_tripleVec, tripleSnd_tripleVec, tripleThd_tripleVec,
        inner_neg_left, inner_zero_left, add_zero, ← sub_eq_add_neg, ← inner_sub_right, huv,
        inner_neg_right]
    refine ⟨z, ⟨⟨hzA, hz1, hz2, hz3⟩, ?_⟩, congrArg (fun r : ℝ ↦ (r : EReal)) hh_inner⟩
    rw [hc_inner, EReal.coe_neg, hx_val]

/-- **Theorem 6.4**: if `K` is a polyhedral proper cone, `(P)` is feasible,
`(D)` is strictly feasible, and `h ∈ LinearMap.range (Aᵀ).toEuclideanLin`, then there exists
`τ > 0` such that
`ψ(c + t • h) = ψ(c) + t inf_{x ∈ 𝒮(P)} ⟪h, x⟫_ℝ` for all `t ∈ (0, τ]`. -/
theorem exists_pos_forall_Ioc_objValueFun_add_smul_eq_of_isPolyhedralProperCone
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin m))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c h : EuclideanSpace ℝ (Fin n)}
    (hK : IsPolyhedralProperCone K)
    (hP : (conicPrimalFeasible K A b).Nonempty)
    (hD : IsConicDualStrictlyFeasible K A c)
    (hh : h ∈ LinearMap.range (Aᵀ).toEuclideanLin) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) τ,
      objValueFun K A b (c + t • h) =
        objValueFun K A b c +
          (t : EReal) *
            sInf ((fun x ↦ (inner ℝ h x : EReal)) '' conicPrimalSolutions K A b c) := by
  obtain ⟨τ', hτ', hD_ray⟩ := exists_Ioo_isConicDualStrictlyFeasible hD hh
  have hstrong : ∀ t ∈ Set.Ioo (-τ') τ',
      objValueFun K A b (c + t • h) =
        -rhsValueFun (liftCone n K) (liftMatrix A) (-b)
          (tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m)) +
            t • tripleVec h (-h) (0 : EuclideanSpace ℝ (Fin m))) := by
    intro t ht
    have hDt := hD_ray t ht
    have htop_t : conicDualOptVal K A b (c + t • h) < ⊤ :=
      (conicDualOptVal_le_conicPrimalOptVal K A b (c + t • h)).trans_lt
        (conicPrimalOptVal_lt_top_of_nonempty hP)
    obtain ⟨-, heq_t⟩ := exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible hDt htop_t
    have hvec :
        tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m)) +
            t • tripleVec h (-h) (0 : EuclideanSpace ℝ (Fin m)) =
          tripleVec (c + t • h) (-(c + t • h)) (0 : EuclideanSpace ℝ (Fin m)) := by
      rw [tripleVec_smul, tripleVec_add]
      congr 1
      · rw [smul_neg, neg_add]
      · simp
    rw [hvec, rhsValueFun_lift_eq_neg_conicDualOptVal, neg_neg, objValueFun_apply, heq_t]
  have hval0 :
      objValueFun K A b c =
        -rhsValueFun (liftCone n K) (liftMatrix A) (-b)
          (tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m))) := by
    have h0 := hstrong 0 ⟨neg_lt_zero.mpr hτ', hτ'⟩
    simpa using h0
  have hlift0 :
      rhsValueFun (liftCone n K) (liftMatrix A) (-b)
          (tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m))) =
        -objValueFun K A b c := by
    rw [hval0, neg_neg]
  have hbot₀ : ⊥ < conicPrimalOptVal K A b c :=
    (bot_lt_conicDualOptVal_of_nonempty hD.conicDualFeasible_nonempty).trans_le
      (conicDualOptVal_le_conicPrimalOptVal K A b c)
  have htop₀ : conicPrimalOptVal K A b c < ⊤ := conicPrimalOptVal_lt_top_of_nonempty hP
  have htop_D₀ : conicDualOptVal K A b c < ⊤ :=
    (conicDualOptVal_le_conicPrimalOptVal K A b c).trans_lt htop₀
  obtain ⟨-, heq₀⟩ := exists_primalSolution_and_optVal_eq_of_dualStrictlyFeasible hD htop_D₀
  set r₀ : ℝ := (objValueFun K A b c).toReal
  have hr₀ : objValueFun K A b c = (r₀ : EReal) :=
    (EReal.coe_toReal htop₀.ne hbot₀.ne').symm
  have hlift_bot :
      rhsValueFun (liftCone n K) (liftMatrix A) (-b)
        (tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m))) ≠ ⊥ := by
    rw [hlift0, hr₀, ← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  have hlift_top :
      rhsValueFun (liftCone n K) (liftMatrix A) (-b)
        (tripleVec c (-c) (0 : EuclideanSpace ℝ (Fin m))) ≠ ⊤ := by
    rw [hlift0, hr₀, ← EReal.coe_neg]
    exact EReal.coe_ne_top _
  obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ :=
    exists_pos_forall_Ioc_rhsValueFun_add_smul_eq_of_isPolyhedralProperCone
      (isPolyhedralProperCone_liftCone hK) hlift_bot hlift_top
      (tripleVec h (-h) (0 : EuclideanSpace ℝ (Fin m)))
  refine ⟨min τ₁ (τ' / 2), lt_min hτ₁ (half_pos hτ'), fun t ht ↦ ?_⟩
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) τ₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht₂ : t ∈ Set.Ioo (-τ') τ' :=
    ⟨by linarith [ht.1], lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hτ')⟩
  rw [hstrong t ht₂, hτ₁_eq t ht₁, lifted_dual_sSup_eq_neg_sInf_conicPrimalSolutions heq₀,
    hlift0, hr₀, ereal_coe_mul_neg_right, neg_coe_add_neg_eq_coe_add]

end PolyhedralObjIncrements

end Papers.arxiv_2012_09330.ConicLinearProgram
