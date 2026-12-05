module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import Papers.arxiv_2012_14317.Preliminaries

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Discrete Relative Entropy and Modified Log-Sobolev Inequalities

Formalizes discrete relative entropy `discreteEntropy`, Donsker–Varadhan duality, data-processing
inequalities, the modified log-Sobolev constant `modLogSobolevConst` (`eqn:mLSI`), and entropy
contraction inequalities for `P_k^∨` (`eqn:entropy-ineq`) and `P_{k-1}^∧` (`eqn:entropy-ineq-up`).

## Main declarations

* `Papers.arxiv_2012_14317.discreteEntropy`,
  `Papers.arxiv_2012_14317.discreteEntropy_nonneg`,
  `Papers.arxiv_2012_14317.discreteEntropy_const`,
  `Papers.arxiv_2012_14317.discreteEntropy_const_mul`,
  `Papers.arxiv_2012_14317.discreteEntropy_eq_zero_iff_const`,
  `Papers.arxiv_2012_14317.discreteEntropy_donskerVaradhan`,
  `Papers.arxiv_2012_14317.discreteEntropy_sub_mulVec_le_dirichletForm`: discrete
  relative entropy and variational/data-processing inequalities.
* `Papers.arxiv_2012_14317.modLogSobolevConst`,
  `Papers.arxiv_2012_14317.le_modLogSobolevConst_iff`: discrete modified log-Sobolev
  constant (`eqn:mLSI`) and its variational characterization.
* `Papers.arxiv_2012_14317.WeightedSimplicialComplex.dirichletForm_downUpWalk_log_ge`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.dirichletForm_upDownWalk_log_ge`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.discreteEntropy_levelDown_le`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.discreteEntropy_downOp_le`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.discreteEntropy_upDownWalk_le`:
  entropy contraction inequalities for simplicial complex walks.

## Source correspondence

* `local_contraction_simplicial.tex` (Section 2.2):
  - `discreteEntropy`, `modLogSobolevConst` (`eqn:mLSI`),
    `dirichletForm_downUpWalk_log_ge` (`eqn:entropy-ineq`),
    `dirichletForm_upDownWalk_log_ge` (`eqn:entropy-ineq-up`).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

section EntropyAndMLSI

private lemma discrete_log_mul_ineq (a b : ℝ) (ha : 0 ≤ a) :
    a * b - (Real.exp b - 1) ≤ a * Real.log a - a + 1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_sub, neg_sub, sub_zero]
    linarith [Real.exp_pos b]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos b) ha_pos)
    rw [Real.log_div (Real.exp_pos b).ne' ha_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hmul
    linarith

/-- Discrete relative entropy `Ent_p(f) = E_p[f log f] - E_p[f] log E_p[f]` with `0 log 0 = 0`. -/
noncomputable def discreteEntropy {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  (∑ x : α, p x * f x * Real.log (f x)) -
    (∑ x : α, p x * f x) * Real.log (∑ x : α, p x * f x)

theorem discreteEntropy_def {α : Type*} [Fintype α] (p f : α → ℝ) :
    discreteEntropy p f = (∑ x : α, p x * f x * Real.log (f x)) -
      (∑ x : α, p x * f x) * Real.log (∑ x : α, p x * f x) := rfl

@[simp, grind =]
theorem discreteEntropy_apply {α : Type*} [Fintype α] (p f : α → ℝ) :
    discreteEntropy p f = (∑ x : α, p x * f x * Real.log (f x)) -
      (∑ x : α, p x * f x) * Real.log (∑ x : α, p x * f x) := rfl

theorem discreteEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ discreteEntropy p f := by
  let m : ℝ := ∑ x : α, p x * f x
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hf x)
  rcases eq_or_lt_of_le hm0 with hm | hm_pos
  · have hzero : ∀ x : α, p x * f x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hp.nonneg y) (hf y)).mp hm.symm
        x (Finset.mem_univ x)
    have hterm0 : ∀ x : α, p x * f x * Real.log (f x) = 0 := fun x ↦ by
      rw [hzero x, zero_mul]
    simp [discreteEntropy_apply, hterm0, show ∑ x : α, p x * f x = 0 from hm.symm]
  · have hpt : ∀ x : α, p x * (f x * Real.log m + (f x - m)) ≤ p x * f x * Real.log (f x) :=
      fun x ↦ by
        rcases eq_or_lt_of_le (hf x) with hfx | hfx_pos
        · rw [← hfx, zero_mul, zero_add, zero_sub, mul_neg, mul_zero, zero_mul, neg_nonpos]
          exact mul_nonneg (hp.nonneg x) hm_pos.le
        · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hfx_pos)
          rw [Real.log_div hm_pos.ne' hfx_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (hf x)
          rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hfx_pos.ne'] at hmul
          have hineq : f x * Real.log m + (f x - m) ≤ f x * Real.log (f x) := by linarith
          have hmul2 := mul_le_mul_of_nonneg_left hineq (hp.nonneg x)
          linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    have hleft : (∑ x : α, p x * (f x * Real.log m + (f x - m))) = m * Real.log m := by
      have h1 : (∑ x : α, p x * (f x * Real.log m + (f x - m))) =
          (∑ x : α, p x * f x) * Real.log m + ((∑ x : α, p x * f x) - (∑ x : α, p x) * m) := by
        simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      rw [h1, hp.sum_eq_one]
      change m * Real.log m + (m - 1 * m) = m * Real.log m
      ring
    rw [discreteEntropy_apply]
    linarith

theorem discreteEntropy_const {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (c : ℝ) :
    discreteEntropy p (fun _ ↦ c) = 0 := by
  simp only [discreteEntropy_apply, ← Finset.sum_mul, hp.sum_eq_one, one_mul, sub_self]

theorem discreteEntropy_const_mul {α : Type*} [Fintype α] {p : α → ℝ} (_hp : IsProbDist p)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    discreteEntropy p (fun x ↦ c * f x) = c * discreteEntropy p f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [discreteEntropy_apply, discreteEntropy_apply]
    have h1 : (∑ x : α, p x * (c * f x) * Real.log (c * f x)) =
        c * (∑ x : α, p x * f x * Real.log (f x)) +
          (c * Real.log c) * (∑ x : α, p x * f x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases eq_or_ne (f x) 0 with hfx | hfx
      · simp [hfx]
      · rw [Real.log_mul hc_pos.ne' hfx]
        ring
    have h2 : (∑ x : α, p x * (c * f x)) = c * (∑ x : α, p x * f x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2]
    rcases eq_or_ne (∑ x : α, p x * f x) 0 with hm | hm
    · simp [hm]
    · rw [Real.log_mul hc_pos.ne' hm]
      ring

theorem discreteEntropy_eq_zero_iff_const {α : Type*} [Fintype α] {p : α → ℝ}
    (hp_prob : IsProbDist p) (hp : ∀ x, 0 < p x) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    discreteEntropy p f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ discreteEntropy_const hp_prob c⟩
  let m : ℝ := ∑ x : α, p x * f x
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x).le (hf x)
  rcases eq_or_lt_of_le hm0 with hm | hm_pos
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (hp x).le (hf x)).mp hm.symm
    exact ⟨0, funext fun x ↦ (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left (hp x).ne'⟩
  · let defect : α → ℝ := fun x ↦ f x * Real.log (f x) - f x * Real.log m - f x + m
    have hdef_nn : ∀ x : α, 0 ≤ defect x := fun x ↦ by
      dsimp only [defect]
      rcases eq_or_lt_of_le (hf x) with hfx | hfx_pos
      · rw [← hfx]; simp [hm_pos.le]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hfx_pos)
        rw [Real.log_div hm_pos.ne' hfx_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hf x)
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hfx_pos.ne'] at hmul
        linarith
    have hsum_def : ∑ x : α, p x * defect x = discreteEntropy p f := by
      have h1 : (∑ x : α, p x * defect x) =
          (∑ x : α, p x * f x * Real.log (f x)) - (∑ x : α, p x * f x) * Real.log m -
            (∑ x : α, p x * f x) + (∑ x : α, p x) * m := by
        simp only [defect, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hp_prob.sum_eq_one, discreteEntropy_apply]
      change (∑ x : α, p x * f x * Real.log (f x)) - m * Real.log m - m + 1 * m =
        (∑ x : α, p x * f x * Real.log (f x)) - m * Real.log m
      ring
    rw [← hsum_def] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hp x).le (hdef_nn x)).mp h0
    refine ⟨m, funext fun x ↦ ?_⟩
    have hdx : defect x = 0 :=
      (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left (hp x).ne'
    rcases eq_or_lt_of_le (hf x) with hfx | hfx_pos
    · dsimp only [defect] at hdx
      rw [← hfx] at hdx
      simp only [zero_mul, sub_zero, zero_add] at hdx
      linarith
    · by_contra hne
      have hlt : 0 < defect x := by
        dsimp only [defect]
        have hs := Real.log_lt_sub_one_of_pos (div_pos hm_pos hfx_pos)
          (by rw [ne_eq, div_eq_one_iff_eq hfx_pos.ne']; exact Ne.symm hne)
        rw [Real.log_div hm_pos.ne' hfx_pos.ne'] at hs
        have hmul := mul_lt_mul_of_pos_left hs hfx_pos
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hfx_pos.ne'] at hmul
        linarith
      linarith

theorem discreteEntropy_donskerVaradhan {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p)
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) (u : α → ℝ) :
    (∑ x : α, p x * g x * u x) - (∑ x : α, p x * g x) * Real.log (∑ x : α, p x * Real.exp (u x)) ≤
      discreteEntropy p g := by
  let m : ℝ := ∑ x : α, p x * g x
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hg x)
  rcases eq_or_lt_of_le hm0 with hm | hm_pos
  · have hzero : ∀ x : α, p x * g x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hp.nonneg y) (hg y)).mp hm.symm
        x (Finset.mem_univ x)
    have hgu : (∑ x : α, p x * g x * u x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hzero x, zero_mul]
    rw [hgu, show (∑ x : α, p x * g x) = 0 from hm.symm, zero_mul, sub_zero]
    exact discreteEntropy_nonneg hp hg
  · let Z : ℝ := ∑ x : α, p x * Real.exp (u x)
    have hZ_pos : 0 < Z := by
      by_contra hle
      push Not at hle
      have hZ0 : Z = 0 := le_antisymm hle
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (Real.exp_pos (u x)).le)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (hp.nonneg x) (Real.exp_pos (u x)).le).mp hZ0
      have hp0 : ∑ x : α, p x = 0 := Finset.sum_eq_zero fun x hx ↦
        (mul_eq_zero.mp (hall x hx)).resolve_right (Real.exp_pos (u x)).ne'
      linarith [hp.sum_eq_one]
    let v : α → ℝ := fun x ↦ u x - Real.log Z + Real.log m
    have hv_exp : ∀ x : α, Real.exp (v x) = m * Real.exp (u x) / Z := fun x ↦ by
      dsimp only [v]
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hZ_pos, Real.exp_log hm_pos]
      ring
    have hpt : ∀ x : α, p x * (g x * v x - (Real.exp (v x) - 1)) ≤
        p x * (g x * Real.log (g x) - g x + 1) :=
      fun x ↦ mul_le_mul_of_nonneg_left (discrete_log_mul_ineq (g x) (v x) (hg x)) (hp.nonneg x)
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    have hleft : (∑ x : α, p x * (g x * v x - (Real.exp (v x) - 1))) =
        (∑ x : α, p x * g x * u x) - m * Real.log Z + m * Real.log m - m + 1 := by
      have hexp_sum : (∑ x : α, p x * Real.exp (v x)) = m := by
        simp_rw [hv_exp, show ∀ x, p x * (m * Real.exp (u x) / Z) =
          (m / Z) * (p x * Real.exp (u x)) from fun x ↦ by ring, ← Finset.mul_sum]
        change (m / Z) * Z = m
        exact div_mul_cancel₀ m hZ_pos.ne'
      have hv_sum : (∑ x : α, p x * (g x * v x)) =
          (∑ x : α, p x * g x * u x) - m * Real.log Z + m * Real.log m := by
        simp_rw [show ∀ x, p x * (g x * v x) =
          p x * g x * u x - (p x * g x) * Real.log Z + (p x * g x) * Real.log m
          from fun x ↦ by dsimp only [v]; ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      simp_rw [show ∀ x, p x * (g x * v x - (Real.exp (v x) - 1)) =
        p x * (g x * v x) - p x * Real.exp (v x) + p x from fun x ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hv_sum, hexp_sum]
    have hright : (∑ x : α, p x * (g x * Real.log (g x) - g x + 1)) =
        (∑ x : α, p x * g x * Real.log (g x)) - m + 1 := by
      simp_rw [show ∀ x, p x * (g x * Real.log (g x) - g x + 1) =
        p x * g x * Real.log (g x) - p x * g x + p x from fun x ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one]
      change (∑ x : α, p x * g x * Real.log (g x)) - m + 1 = _
      ring
    rw [discreteEntropy_apply]
    linarith

private lemma discreteEntropy_map_le {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (_hp : IsProbDist p) {q : β → ℝ} (hq : IsProbDist q)
    (K : Matrix α β ℝ) (K_adj : Matrix β α ℝ)
    (hK_sum : ∀ x, ∑ y, K x y = 1)
    (hKadj_nn : ∀ y x, 0 ≤ K_adj y x) (hKadj_sum : ∀ y, ∑ x, K_adj y x = 1)
    (hadj : ∀ x y, p x * K x y = q y * K_adj y x)
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    discreteEntropy q (K_adj *ᵥ g) ≤ discreteEntropy p g := by
  have hmean : ∑ y : β, q y * (K_adj *ᵥ g) y = ∑ x : α, p x * g x := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : ∑ y : β, q y * (K_adj y x * g x) = (∑ y : β, p x * K x y) * g x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, ← hadj x y]
    rw [hrow, ← Finset.mul_sum, hK_sum x, mul_one]
  have hjensen : ∀ y : β, (K_adj *ᵥ g) y * Real.log ((K_adj *ᵥ g) y) ≤
      ∑ x : α, K_adj y x * (g x * Real.log (g x)) := fun y ↦ by
    have hent := discreteEntropy_nonneg ⟨hKadj_nn y, hKadj_sum y⟩ hg
    rw [discreteEntropy_apply] at hent
    simp only [Matrix.mulVec, dotProduct, mul_assoc] at *
    linarith
  have hsum : ∑ y : β, q y * (K_adj *ᵥ g) y * Real.log ((K_adj *ᵥ g) y) ≤
      ∑ x : α, p x * g x * Real.log (g x) := by
    have h1 : (∑ y : β, q y * (K_adj *ᵥ g) y * Real.log ((K_adj *ᵥ g) y)) ≤
        ∑ y : β, q y * ∑ x : α, K_adj y x * (g x * Real.log (g x)) :=
      Finset.sum_le_sum fun y _ ↦ by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hjensen y) (hq.nonneg y)
    have h2 : (∑ y : β, q y * ∑ x : α, K_adj y x * (g x * Real.log (g x))) =
        ∑ x : α, p x * g x * Real.log (g x) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrow : ∑ y : β, q y * (K_adj y x * (g x * Real.log (g x))) =
          (∑ y : β, p x * K x y) * (g x * Real.log (g x)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, ← hadj x y]
      rw [hrow, ← Finset.mul_sum, hK_sum x, mul_one, mul_assoc]
    exact h1.trans_eq h2
  rw [discreteEntropy_apply, discreteEntropy_apply, hmean]
  linarith

private lemma dirichletForm_mul_log_ge_sub_discreteEntropy
    {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ} (hq : ∀ y, 0 ≤ q y)
    (K : Matrix α β ℝ) (K_adj : Matrix β α ℝ)
    (hK_sum : ∀ x, ∑ y, K x y = 1)
    (hKadj_nn : ∀ y x, 0 ≤ K_adj y x) (hKadj_sum : ∀ y, ∑ x, K_adj y x = 1)
    (hadj : ∀ x y, p x * K x y = q y * K_adj y x)
    {g : α → ℝ} (hg : ∀ x, 0 < g x) :
    discreteEntropy p g - discreteEntropy q (K_adj *ᵥ g) ≤
      (K * K_adj).dirichletForm p g (Real.log ∘ g) := by
  have hmean : ∑ y : β, q y * (K_adj *ᵥ g) y = ∑ x : α, p x * g x := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : ∑ y : β, q y * (K_adj y x * g x) = (∑ y : β, p x * K x y) * g x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, ← hadj x y]
    rw [hrow, ← Finset.mul_sum, hK_sum x, mul_one]
  have hpos_adj : ∀ y : β, 0 < (K_adj *ᵥ g) y := fun y ↦ by
    have hne : ∃ x : α, 0 < K_adj y x := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ x : α, K_adj y x = 0 :=
        Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) (hKadj_nn y x)
      linarith [hKadj_sum y]
    obtain ⟨x₀, hx₀⟩ := hne
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hKadj_nn y x) (hg x).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hg x₀)⟩
  have hlog_le : ∀ y : β, (K_adj *ᵥ (Real.log ∘ g)) y ≤ Real.log ((K_adj *ᵥ g) y) := fun y ↦ by
    have hpt : ∀ x : α, K_adj y x * (Real.log (g x) - Real.log ((K_adj *ᵥ g) y)) ≤
        K_adj y x * (g x / (K_adj *ᵥ g) y - 1) := fun x ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hKadj_nn y x)
      have hdiv := Real.log_le_sub_one_of_pos (div_pos (hg x) (hpos_adj y))
      rwa [Real.log_div (hg x).ne' (hpos_adj y).ne'] at hdiv
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    have hL : (∑ x : α, K_adj y x * (Real.log (g x) - Real.log ((K_adj *ᵥ g) y))) =
        (K_adj *ᵥ (Real.log ∘ g)) y - Real.log ((K_adj *ᵥ g) y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hKadj_sum y, one_mul]
      rfl
    have hR : (∑ x : α, K_adj y x * (g x / (K_adj *ᵥ g) y - 1)) = 0 := by
      have h1 : (∑ x : α, K_adj y x * (g x / (K_adj *ᵥ g) y - 1)) =
          (∑ x : α, K_adj y x * g x) / (K_adj *ᵥ g) y - ∑ x : α, K_adj y x := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div, mul_div_assoc']
      rw [h1, hKadj_sum y]
      change (K_adj *ᵥ g) y / (K_adj *ᵥ g) y - 1 = 0
      rw [div_self (hpos_adj y).ne', sub_self]
    linarith
  have hinner_le : l2Inner q (K_adj *ᵥ g) (K_adj *ᵥ (Real.log ∘ g)) ≤
      ∑ y : β, q y * (K_adj *ᵥ g) y * Real.log ((K_adj *ᵥ g) y) := by
    rw [l2Inner_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlog_le y) (hpos_adj y).le) (hq y)
  have hadj_inner : l2Inner p g ((K * K_adj) *ᵥ (Real.log ∘ g)) =
      l2Inner q (K_adj *ᵥ g) (K_adj *ᵥ (Real.log ∘ g)) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [l2Inner_def]
    have hL : (∑ x : α, p x * (g x * (K *ᵥ (K_adj *ᵥ (Real.log ∘ g))) x)) =
        ∑ y : β, ∑ x : α, p x * (g x * (K x y * (K_adj *ᵥ (Real.log ∘ g)) y)) := by
      change (∑ x : α, p x * (g x * ∑ y : β, K x y * (K_adj *ᵥ (Real.log ∘ g)) y)) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hR : (∑ y : β, q y * ((K_adj *ᵥ g) y * (K_adj *ᵥ (Real.log ∘ g)) y)) =
        ∑ y : β, ∑ x : α, q y * ((K_adj y x * g x) * (K_adj *ᵥ (Real.log ∘ g)) y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change q y * ((∑ x : α, K_adj y x * g x) * (K_adj *ᵥ (Real.log ∘ g)) y) = _
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    calc p x * (g x * (K x y * (K_adj *ᵥ (Real.log ∘ g)) y))
        = (p x * K x y) * g x * (K_adj *ᵥ (Real.log ∘ g)) y := by ring
      _ = (q y * K_adj y x) * g x * (K_adj *ᵥ (Real.log ∘ g)) y := by rw [hadj x y]
      _ = q y * ((K_adj y x * g x) * (K_adj *ᵥ (Real.log ∘ g)) y) := by ring
  rw [Matrix.dirichletForm_def]
  have hsub_inner : l2Inner p g ((Real.log ∘ g) - (K * K_adj) *ᵥ (Real.log ∘ g)) =
      (∑ x : α, p x * g x * Real.log (g x)) -
        l2Inner p g ((K * K_adj) *ᵥ (Real.log ∘ g)) := by
    simp only [l2Inner_def, Pi.sub_apply, Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsub_inner, hadj_inner, discreteEntropy_apply, discreteEntropy_apply, hmean]
  linarith

/-- One-step entropy contraction vs. Dirichlet form for any reversible Markov chain:
`Ent_p(g) - Ent_p(P g) ≤ E_P(g, log g)` for `g > 0`. -/
theorem discreteEntropy_sub_mulVec_le_dirichletForm {α : Type*} [Fintype α]
    {P : Matrix α α ℝ} {p : α → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P p) (hp : ∀ x, 0 ≤ p x)
    {g : α → ℝ} (hg : ∀ x, 0 < g x) :
    discreteEntropy p g - discreteEntropy p (P *ᵥ g) ≤
      P.dirichletForm p g (Real.log ∘ g) := by
  have hstat : ∀ y : α, ∑ x : α, p x * P x y = p y := fun y ↦ by
    simp_rw [hrev _ y]
    rw [← Finset.mul_sum, hP.row_sum y, mul_one]
  have hmean : ∑ y : α, p y * (P *ᵥ g) y = ∑ x : α, p x * g x := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [show ∀ y : α, p y * (P y x * g x) = (p y * P y x) * g x from fun y ↦ by ring,
      ← Finset.sum_mul, hstat x]
  have hpos : ∀ y : α, 0 < (P *ᵥ g) y := fun y ↦ by
    have hne : ∃ x : α, 0 < P y x := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ x : α, P y x = 0 :=
        Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) (hP.nonneg y x)
      linarith [hP.row_sum y]
    obtain ⟨x₀, hx₀⟩ := hne
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hP.nonneg y x) (hg x).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hg x₀)⟩
  have hpt : ∀ y : α, p y * (P *ᵥ g) y * Real.log (g y) -
      p y * (P *ᵥ g) y * Real.log ((P *ᵥ g) y) ≤ p y * g y - p y * (P *ᵥ g) y := fun y ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hg y) (hpos y))
    rw [Real.log_div (hg y).ne' (hpos y).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hp y) (hpos y).le)
    have hL : p y * (P *ᵥ g) y * (Real.log (g y) - Real.log ((P *ᵥ g) y)) =
        p y * (P *ᵥ g) y * Real.log (g y) - p y * (P *ᵥ g) y * Real.log ((P *ᵥ g) y) := by ring
    have hR : p y * (P *ᵥ g) y * (g y / (P *ᵥ g) y - 1) = p y * g y - p y * (P *ᵥ g) y := by
      have hne : (P *ᵥ g) y ≠ 0 := (hpos y).ne'
      field_simp [hne]
    linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt y
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hmean, sub_self] at hsum
  have hadj : l2Inner p g (P *ᵥ (Real.log ∘ g)) =
      ∑ y : α, p y * (P *ᵥ g) y * Real.log (g y) := by
    simp only [l2Inner_def, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    calc p x * (g x * (P x y * Real.log (g y)))
        = (p x * P x y) * g x * Real.log (g y) := by ring
      _ = (p y * P y x) * g x * Real.log (g y) := by rw [hrev x y]
      _ = p y * (P y x * g x) * Real.log (g y) := by ring
  rw [Matrix.dirichletForm_def]
  have hsub : l2Inner p g ((Real.log ∘ g) - P *ᵥ (Real.log ∘ g)) =
      (∑ x : α, p x * g x * Real.log (g x)) - l2Inner p g (P *ᵥ (Real.log ∘ g)) := by
    simp only [l2Inner_def, Pi.sub_apply, Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsub, hadj, discreteEntropy_apply, discreteEntropy_apply, hmean]
  linarith

/-- Discrete modified log-Sobolev constant `ρ(P)` (`\eqref{eqn:mLSI}`) over positive test
functions `f > 0` with `Ent_p(f) ≠ 0`. -/
noncomputable def modLogSobolevConst {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (p : α → ℝ) : ℝ :=
  sInf ((fun f : α → ℝ ↦ P.dirichletForm p f (Real.log ∘ f) / discreteEntropy p f) ''
    {f : α → ℝ | (∀ x, 0 < f x) ∧ discreteEntropy p f ≠ 0})

theorem modLogSobolevConst_def {α : Type*} [Fintype α] (P : Matrix α α ℝ) (p : α → ℝ) :
    modLogSobolevConst P p =
      sInf ((fun f : α → ℝ ↦ P.dirichletForm p f (Real.log ∘ f) / discreteEntropy p f) ''
        {f : α → ℝ | (∀ x, 0 < f x) ∧ discreteEntropy p f ≠ 0}) := rfl

private lemma dirichletForm_log_nonneg {α : Type*} [Fintype α] {P : Matrix α α ℝ} {p : α → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P p) (hp : ∀ x, 0 ≤ p x)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) : 0 ≤ P.dirichletForm p f (Real.log ∘ f) := by
  rw [P.dirichletForm_eq_half_sum_mul_sub hP hrev]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  have hprod : 0 ≤ (f x - f y) * (Real.log (f x) - Real.log (f y)) := by
    rcases le_total (f x) (f y) with hxy | hyx
    · have hlog := Real.log_le_log (hf x) hxy
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr hlog)
    · have hlog := Real.log_le_log (hf y) hyx
      exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hlog)
  exact mul_nonneg (mul_nonneg (hp x) (hP.nonneg x y)) hprod

theorem le_modLogSobolevConst_iff {α : Type*} [Fintype α] [Nontrivial α]
    {P : Matrix α α ℝ} {p : α → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P p)
    (hp_prob : IsProbDist p) (hp : ∀ x, 0 < p x) {ρ : ℝ} :
    ρ ≤ modLogSobolevConst P p ↔
      ∀ f : α → ℝ, (∀ x, 0 < f x) →
        ρ * discreteEntropy p f ≤ P.dirichletForm p f (Real.log ∘ f) := by
  classical
  let S : Set ℝ := (fun f : α → ℝ ↦ P.dirichletForm p f (Real.log ∘ f) / discreteEntropy p f) ''
    {f : α → ℝ | (∀ x, 0 < f x) ∧ discreteEntropy p f ≠ 0}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨f, ⟨hfpos, _⟩, rfl⟩
    exact div_nonneg (dirichletForm_log_nonneg hP hrev hp_prob.nonneg hfpos)
      (discreteEntropy_nonneg hp_prob fun x ↦ (hfpos x).le)⟩
  obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne α
  let f₀ : α → ℝ := fun x ↦ if x = x₀ then 2 else 1
  have hf₀_pos : ∀ x, 0 < f₀ x := fun x ↦ by dsimp only [f₀]; split_ifs <;> norm_num
  have hf₀_ne : discreteEntropy p f₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := (discreteEntropy_eq_zero_iff_const hp_prob hp fun x ↦ (hf₀_pos x).le).mp h0
    have h1 := congrFun hc x₀
    have h2 := congrFun hc x₁
    simp only [f₀, ↓reduceIte, hxne.symm] at h1 h2
    linarith
  have hne : S.Nonempty := ⟨_, ⟨f₀, ⟨hf₀_pos, hf₀_ne⟩, rfl⟩⟩
  refine ⟨fun hle f hfpos ↦ ?_, fun hall ↦ ?_⟩
  · rcases eq_or_ne (discreteEntropy p f) 0 with hent0 | hent_ne
    · obtain ⟨c, hc⟩ := (discreteEntropy_eq_zero_iff_const hp_prob hp fun x ↦ (hfpos x).le).mp hent0
      have hlogc : (Real.log ∘ f) = fun _ ↦ Real.log c := funext fun x ↦ by simp [hc]
      have hmul1 : P *ᵥ (fun _ : α ↦ Real.log c) = fun _ ↦ Real.log c := by
        ext x
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hP.row_sum x, one_mul]
      simp only [Matrix.dirichletForm_def, hlogc, hmul1, sub_self, l2Inner_def, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, hent0, mul_zero, le_refl]
    · have hent_pos : 0 < discreteEntropy p f :=
        lt_of_le_of_ne (discreteEntropy_nonneg hp_prob fun x ↦ (hfpos x).le) (Ne.symm hent_ne)
      have hmem : P.dirichletForm p f (Real.log ∘ f) / discreteEntropy p f ∈ S :=
        ⟨f, ⟨hfpos, hent_ne⟩, rfl⟩
      exact (le_div_iff₀ hent_pos).mp (hle.trans (csInf_le hbdd hmem))
  · refine le_csInf hne ?_
    rintro _ ⟨f, ⟨hfpos, hfne⟩, rfl⟩
    have hent_pos : 0 < discreteEntropy p f :=
      lt_of_le_of_ne (discreteEntropy_nonneg hp_prob fun x ↦ (hfpos x).le) (Ne.symm hfne)
    exact (le_div_iff₀ hent_pos).mpr (hall f hfpos)

section ComplexEntropy

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

/-- Entropy inequality `\eqref{eqn:entropy-ineq}` for `P_k^∨`. -/
theorem WeightedSimplicialComplex.dirichletForm_downUpWalk_log_ge {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ C.dim) {f : C.Face k → ℝ} (hf : ∀ U, 0 < f U) :
    discreteEntropy (C.dist k) f - discreteEntropy (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤
      (C.downUpWalk k).dirichletForm (C.dist k) f (Real.log ∘ f) := by
  cases k with
  | zero => omega
  | succ m =>
    change discreteEntropy (C.dist (m + 1)) f -
        discreteEntropy (C.dist m) (C.levelDown (m + 1) m f) ≤
      (C.downUpWalk (m + 1)).dirichletForm (C.dist (m + 1)) f (Real.log ∘ f)
    rw [C.levelDown_succ le_rfl, C.levelDown_self, C.downUpWalk_succ m]
    exact dirichletForm_mul_log_ge_sub_discreteEntropy (C.dist_nonneg m) (C.downStep m)
      (C.upOp m) (C.downStep_row_sum m) (C.upOp_nonneg m)
      (C.upOp_row_sum (by omega : m < C.dim))
      (fun U S ↦ (C.dist_mul_upOp_eq_dist_mul_downStep m S U).symm) hf

/-- Entropy inequality `\eqref{eqn:entropy-ineq-up}` for `P_{k-1}^∧`. -/
theorem WeightedSimplicialComplex.dirichletForm_upDownWalk_log_ge {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ C.dim) {g : C.Face (k - 1) → ℝ} (hg : ∀ S, 0 < g S) :
    discreteEntropy (C.dist (k - 1)) g - discreteEntropy (C.dist k) (C.downOp k *ᵥ g) ≤
      (C.upDownWalk (k - 1)).dirichletForm (C.dist (k - 1)) g (Real.log ∘ g) := by
  cases k with
  | zero => omega
  | succ m =>
    change discreteEntropy (C.dist m) g - discreteEntropy (C.dist (m + 1)) (C.downStep m *ᵥ g) ≤
      (C.upDownWalk m).dirichletForm (C.dist m) g (Real.log ∘ g)
    rw [C.upDownWalk_def m]
    exact dirichletForm_mul_log_ge_sub_discreteEntropy (C.dist_nonneg (m + 1)) (C.upOp m)
      (C.downStep m) (C.upOp_row_sum (by omega : m < C.dim)) (C.downStep_nonneg m)
      (C.downStep_row_sum m) (C.dist_mul_upOp_eq_dist_mul_downStep m) hg

theorem WeightedSimplicialComplex.discreteEntropy_levelDown_le {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ C.dim) {f : C.Face k → ℝ} (hf : ∀ U, 0 ≤ f U) :
    discreteEntropy (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤ discreteEntropy (C.dist k) f := by
  cases k with
  | zero => omega
  | succ m =>
    change discreteEntropy (C.dist m) (C.levelDown (m + 1) m f) ≤
      discreteEntropy (C.dist (m + 1)) f
    rw [C.levelDown_succ le_rfl, C.levelDown_self]
    exact discreteEntropy_map_le (C.isProbDist_dist (m + 1) hk2)
      (C.isProbDist_dist m (by omega)) (C.downStep m) (C.upOp m)
      (C.downStep_row_sum m) (C.upOp_nonneg m)
      (C.upOp_row_sum (by omega : m < C.dim))
      (fun U S ↦ (C.dist_mul_upOp_eq_dist_mul_downStep m S U).symm) hf

theorem WeightedSimplicialComplex.discreteEntropy_downOp_le {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ C.dim) {g : C.Face (k - 1) → ℝ} (hg : ∀ S, 0 ≤ g S) :
    discreteEntropy (C.dist k) (C.downOp k *ᵥ g) ≤ discreteEntropy (C.dist (k - 1)) g := by
  cases k with
  | zero => omega
  | succ m =>
    change discreteEntropy (C.dist (m + 1)) (C.downStep m *ᵥ g) ≤ discreteEntropy (C.dist m) g
    exact discreteEntropy_map_le (C.isProbDist_dist m (by omega))
      (C.isProbDist_dist (m + 1) hk2) (C.upOp m) (C.downStep m)
      (C.upOp_row_sum (by omega : m < C.dim)) (C.downStep_nonneg m)
      (C.downStep_row_sum m) (C.dist_mul_upOp_eq_dist_mul_downStep m) hg

theorem WeightedSimplicialComplex.discreteEntropy_upDownWalk_le {k : ℕ} (hk : k < C.dim)
    {g : C.Face k → ℝ} (hg : ∀ S, 0 ≤ g S) :
    discreteEntropy (C.dist k) ((C.upDownWalk k) *ᵥ g) ≤ discreteEntropy (C.dist k) g := by
  rw [C.upDownWalk_def k, ← Matrix.mulVec_mulVec]
  refine (discreteEntropy_map_le (C.isProbDist_dist (k + 1) hk)
    (C.isProbDist_dist k (by omega)) (C.downStep k) (C.upOp k)
    (C.downStep_row_sum k) (C.upOp_nonneg k) (C.upOp_row_sum hk)
    (fun U S ↦ (C.dist_mul_upOp_eq_dist_mul_downStep k S U).symm)
    (fun U ↦ Finset.sum_nonneg fun S _ ↦ mul_nonneg (C.downStep_nonneg k U S) (hg S))).trans ?_
  exact discreteEntropy_map_le (C.isProbDist_dist k (by omega))
    (C.isProbDist_dist (k + 1) hk) (C.upOp k) (C.downStep k)
    (C.upOp_row_sum hk) (C.downStep_nonneg k) (C.downStep_row_sum k)
    (C.dist_mul_upOp_eq_dist_mul_downStep k) hg

end ComplexEntropy

end EntropyAndMLSI

end Papers.arxiv_2012_14317
