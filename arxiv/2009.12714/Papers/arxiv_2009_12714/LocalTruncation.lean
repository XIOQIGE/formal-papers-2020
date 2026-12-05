module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.Convergence

import all Papers.arxiv_2009_12714.Defs

/-!
# Local Truncation Error Expansion (`(3.1)`–`(3.2)`) up to Order 5

Combines the master step identity (`step_master_eq`), Yosida-transferred Table 3.1 stiff order
conditions (`SemigroupBounds`), stage Taylor expansions (`stage_exact_close_and_expansion`), and
stage defect remainder estimates (`stageDefectRem_{01,2,3,4}_le`) to establish the Section 3 local
truncation expansion
$$u_{n+1} - u(t_n + h) = h^p \psi_p(h; S) f^{(p-1)}(t_n) + \mathcal{O}(h^{p+1})$$
for every explicit exponential Runge–Kutta tableau satisfying `SatisfiesThm31OrderConditions` of
order $2 \le p \le 5$.
-/

public section

namespace Papers.arxiv_2009_12714

open MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups ContinuousLinearMap
open scoped BigOperators

universe u

section LocalTruncation

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem sum_b_order2_zero {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (h3 : ExpRKTableau.Cond3.{u} T) (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    {tₙ h : ℝ} (hh : 0 ≤ h) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i)) = 0 := by
  have hc3 := congrFun (congrArg DFunLike.coe
    (semigroup_cond3 T hT_sc (fun i ↦ (hT_unit i).1) h3 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 1 tₙ)
  rw [sum_apply, zero_apply] at hc3
  calc ∑ i : Fin s, evalPhiWeight (T.b i) S h
        ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i))
      = (h ^ 2) • ∑ i : Fin s,
          evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i)) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ _root_.map_smul _ _ _
    _ = (h ^ 2) • 0 := by
        congr 1; rw [← hc3]; exact Finset.sum_congr rfl fun i _ ↦ by simp [stageE2_def]
    _ = 0 := smul_zero _

private theorem sum_b_stageE3_G0_zero {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (h5 : ExpRKTableau.Cond5.{u} T) (h6 : ExpRKTableau.Cond6.{u} T)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {tₙ h : ℝ} (hh : 0 ≤ h) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i)) = 0 := by
  have hc5 := congrFun (congrArg DFunLike.coe
    (semigroup_cond5 T hT_sc (fun i ↦ (hT_unit i).1) h5 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 2 tₙ)
  have hc6 := congrFun (congrArg DFunLike.coe
    (semigroup_cond6 T hT_sc (fun i ↦ (hT_unit i).1) h6 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 1 tₙ)
  rw [sum_apply, zero_apply] at hc5 hc6
  have h5_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ))) = 0 := by
    rw [← hc5]; exact Finset.sum_congr rfl fun i _ ↦ rfl
  have h6_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j)) else 0)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc6
    simp only [comp_apply, sum_apply, stageE2_def]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : (j : ℕ) < (i : ℕ) <;> simp [hji]
  calc ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i))
      = (∑ i : Fin s, evalPhiWeight (T.b i) S h
          (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ)))) +
        ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ
          (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
            evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j)) else 0)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [stageE3_def, map_add, map_add]
    _ = 0 := by rw [h5_eq, h6_eq, add_zero]

private theorem sum_b_order3_zero {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (h5 : ExpRKTableau.Cond5.{u} T) (h6 : ExpRKTableau.Cond6.{u} T)
    (h7 : ExpRKTableau.Cond7.{u} T) (S : StronglyContinuousSemigroup X)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} (hs : StripSmoothness g t₀ T₁ u p)
    {tₙ h : ℝ} (hh : 0 ≤ h) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i) +
        (T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i))) = 0 := by
  have hc7 := congrFun (congrArg DFunLike.coe
    (semigroup_cond7 T hT_sc (fun i ↦ (hT_unit i).1) h7 S hh (hs.G₁_deriv 1 tₙ)))
    (hs.f_deriv 1 tₙ)
  rw [sum_apply, zero_apply] at hc7
  have h7_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i)) = 0 := by
    rw [← hc7]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, comp_apply, stageE2_def, _root_.map_smul]
  calc ∑ i : Fin s, evalPhiWeight (T.b i) S h
        ((h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i) +
          (T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i)))
      = (h ^ 3) • ((∑ i : Fin s, evalPhiWeight (T.b i) S h
          (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i))) +
          ∑ i : Fin s, evalPhiWeight (T.b i) S h
            ((T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i))) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [_root_.map_smul, map_add]
    _ = (h ^ 3) • (0 + 0) := by
        rw [sum_b_stageE3_G0_zero hT_sc hT_unit h5 h6 S hs hh, h7_eq]
    _ = 0 := by simp

private theorem sum_b_stageE4_G0_zero {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (h9 : ExpRKTableau.Cond9.{u} T) (h10 : ExpRKTableau.Cond10.{u} T)
    (h11 : ExpRKTableau.Cond11.{u} T) (h12 : ExpRKTableau.Cond12.{u} T)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {tₙ h : ℝ} (hh : 0 ≤ h) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i)) = 0 := by
  have hc9 := congrFun (congrArg DFunLike.coe
    (semigroup_cond9 T hT_sc (fun i ↦ (hT_unit i).1) h9 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 3 tₙ)
  have hc10 := congrFun (congrArg DFunLike.coe
    (semigroup_cond10 T hT_sc (fun i ↦ (hT_unit i).1) h10 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 2 tₙ)
  have hc11 := congrFun (congrArg DFunLike.coe
    (semigroup_cond11 T hT_sc (fun i ↦ (hT_unit i).1) h11 S hh (hs.G₁_deriv 0 tₙ)))
    (hs.f_deriv 1 tₙ)
  have hc12 := congrFun (congrArg DFunLike.coe
    (semigroup_cond12 T hT_sc (fun i ↦ (hT_unit i).1) h12 S hh
      (hs.G₁_deriv 0 tₙ) (hs.G₁_deriv 1 tₙ)))
    (hs.f_deriv 1 tₙ)
  rw [sum_apply, zero_apply] at hc9 hc10 hc11 hc12
  have h9_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 4 i) S h (hs.f_deriv 3 tₙ))) = 0 := by
    rw [← hc9]; exact Finset.sum_congr rfl fun i _ ↦ rfl
  have h10_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 3 j) S h (hs.f_deriv 2 tₙ)))
      else 0)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc10
    simp only [comp_apply, sum_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : (j : ℕ) < (i : ℕ) <;> simp [hji]
  have h11_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ
        (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
          evalPhiWeight (T.a j k) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h k)) else 0))
      else 0)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc11
    simp only [comp_apply, sum_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : (j : ℕ) < (i : ℕ)
    · simp only [hji, ↓reduceIte, comp_apply, sum_apply, stageE2_def]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : (k : ℕ) < (j : ℕ) <;> simp [hkj]
    · simp [hji]
  have h12_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        ((T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j)) else 0)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc12
    simp only [comp_apply, sum_apply, stageE2_def]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : (j : ℕ) < (i : ℕ) <;> simp [hji, _root_.map_smul]
  have hsplit : ∀ i : Fin s,
      evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i)) =
        evalPhiWeight (T.b i) S h
          (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 4 i) S h (hs.f_deriv 3 tₙ))) +
        (evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ
            (evalPhiWeight (T.psiStage 3 j) S h (hs.f_deriv 2 tₙ))) else 0)) +
        (evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j k) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h k)) else 0))
          else 0)) +
        evalPhiWeight (T.b i) S h (hs.G₁_deriv 0 tₙ (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i j) S h
            ((T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j)) else 0)))) := fun i ↦ by
    have hin : (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
        (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h j) +
          (T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j)) else 0) =
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
          (hs.G₁_deriv 0 tₙ (evalPhiWeight (T.psiStage 3 j) S h (hs.f_deriv 2 tₙ))) else 0) +
        ((∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ
          (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j k) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h k)) else 0))
          else 0) +
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then evalPhiWeight (T.a i j) S h
          ((T.c j) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h j)) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [stageE3_def, map_add, map_add, map_add]; abel
      · simp
    rw [stageE4_def, hin, map_add, map_add, map_add, map_add, map_add, map_add]
  simp_rw [hsplit, Finset.sum_add_distrib, h9_eq, h10_eq, h11_eq, h12_eq, add_zero]

private theorem sum_b_order4_zero {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (h9 : ExpRKTableau.Cond9.{u} T) (h10 : ExpRKTableau.Cond10.{u} T)
    (h11 : ExpRKTableau.Cond11.{u} T) (h12 : ExpRKTableau.Cond12.{u} T)
    (h13 : ExpRKTableau.Cond13.{u} T) (h14 : ExpRKTableau.Cond14.{u} T)
    (h15 : ExpRKTableau.Cond15.{u} T) (h16 : ExpRKTableau.Cond16.{u} T)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {tₙ h : ℝ} (hh : 0 ≤ h) :
    ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((h ^ 4) • (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i) +
        (T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i) +
        ((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i) +
        (1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i))) = 0 := by
  have hc13 := congrFun (congrArg DFunLike.coe
    (semigroup_cond13 T hT_sc (fun i ↦ (hT_unit i).1) h13 S hh (hs.G₁_deriv 1 tₙ)))
    (hs.f_deriv 2 tₙ)
  have hc14 := congrFun (congrArg DFunLike.coe
    (semigroup_cond14 T hT_sc (fun i ↦ (hT_unit i).1) h14 S hh
      (hs.G₁_deriv 0 tₙ) (hs.G₁_deriv 1 tₙ)))
    (hs.f_deriv 1 tₙ)
  have hc15 := semigroup_cond15 T hT_sc (fun i ↦ (hT_unit i).1) h15 S hh
    (hs.D₂ tₙ (u tₙ)) (hs.f_deriv 1 tₙ)
  have hc16 := congrFun (congrArg DFunLike.coe
    (semigroup_cond16 T hT_sc (fun i ↦ (hT_unit i).1) h16 S hh (hs.G₁_deriv 2 tₙ)))
    (hs.f_deriv 1 tₙ)
  rw [sum_apply, zero_apply] at hc13 hc14 hc16
  have h13_14 : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i)) = 0 := by
    have h13_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
        ((T.c i) • hs.G₁_deriv 1 tₙ (evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ))) =
        0 := by
      rw [← hc13]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, comp_apply, _root_.map_smul]
    have h14_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h ((T.c i) • hs.G₁_deriv 1 tₙ
        (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j)) else 0)) =
        0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc14
      simp only [smul_apply, comp_apply, sum_apply, stageE2_def, _root_.map_smul]
      congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : (j : ℕ) < (i : ℕ) <;> simp [hji]
    calc ∑ i : Fin s, evalPhiWeight (T.b i) S h
          ((T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i))
        = (∑ i : Fin s, evalPhiWeight (T.b i) S h ((T.c i) • hs.G₁_deriv 1 tₙ
            (evalPhiWeight (T.psiStage 3 i) S h (hs.f_deriv 2 tₙ)))) +
          ∑ i : Fin s, evalPhiWeight (T.b i) S h ((T.c i) • hs.G₁_deriv 1 tₙ
            (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
              evalPhiWeight (T.a i j) S h (hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h j)) else 0)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [stageE3_def, map_add, smul_add, map_add]
      _ = 0 := by rw [h13_eq, h14_eq, add_zero]
  have h16_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      (((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i)) = 0 := by
    have hscl : ∑ i : Fin s, evalPhiWeight (T.b i) S h
        (((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i)) =
        (1 / 2 : ℝ) • ∑ i : Fin s, (T.c i ^ 2) • evalPhiWeight (T.b i) S h
          (hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i)) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.map_smul, smul_smul, show (T.c i) ^ 2 / 2 = (1 / 2 : ℝ) * (T.c i ^ 2) by ring]
    rw [hscl]
    have heq : ∑ i : Fin s, (T.c i ^ 2) • evalPhiWeight (T.b i) S h
        (hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i)) = 0 := by
      rw [← hc16]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, comp_apply, stageE2_def]
    rw [heq, smul_zero]
  have h15_eq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
      ((1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i)) = 0 := by
    rw [show (∑ i : Fin s, evalPhiWeight (T.b i) S h
        ((1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i))) =
        (1 / 2 : ℝ) • ∑ i : Fin s, evalPhiWeight (T.b i) S h
          (hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i)) by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ _root_.map_smul _ _ _]
    have heq : ∑ i : Fin s, evalPhiWeight (T.b i) S h
        (hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i)) = 0 := by
      simpa [stageE2_def] using hc15
    rw [heq, smul_zero]
  calc ∑ i : Fin s, evalPhiWeight (T.b i) S h
        ((h ^ 4) • (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i) +
          (T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i) +
          ((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i) +
          (1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i)))
      = (h ^ 4) • ((∑ i : Fin s, evalPhiWeight (T.b i) S h
          (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i))) +
          (∑ i : Fin s, evalPhiWeight (T.b i) S h
            ((T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i))) +
          (∑ i : Fin s, evalPhiWeight (T.b i) S h
            (((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i))) +
          ∑ i : Fin s, evalPhiWeight (T.b i) S h
            ((1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ) (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.map_smul, map_add, map_add, map_add]
    _ = (h ^ 4) • (0 + 0 + 0 + 0) := by
        rw [sum_b_stageE4_G0_zero hT_sc hT_unit h9 h10 h11 h12 S hs hh, h13_14, h16_eq, h15_eq]
    _ = 0 := by simp

private theorem norm_sum_b_stageDefectRem_le_of_ord {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (hT_ord : ExpRKTableau.SatisfiesThm31OrderConditions.{u} T p)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u p) :
    ∃ C_st_rem > 0, ∃ h_loc > 0, h_loc ≤ 1 ∧ ∀ tₙ h : ℝ,
      t₀ ≤ tₙ → 0 < h → h ≤ h_loc → tₙ + h ≤ T₁ →
        ‖h • ∑ i : Fin s, evalPhiWeight (T.b i) S h
          (stageDefectRem T S hs tₙ h (p - 1) i)‖ ≤ C_st_rem * h ^ (p + 1) := by
  have hp2 : 2 ≤ p := hT_ord.1
  have hp5 : p ≤ 5 := hT_ord.2.1
  obtain ⟨C_st, hCst, h_st, hhst, hst⟩ :=
    stage_exact_close_and_expansion hT_sc hT_unit S hmild hp2 hs
  obtain ⟨ω, M_S, B₀, hb, h1B₀, hB⟩ := exists_tableau_op_bound S T hT_sc hT_unit
  have hB₀0 : 0 ≤ B₀ := zero_le_one.trans h1B₀
  let C_2 := hs.M_f / 2 + hs.M₁ * C_st
  let C_3 := hs.M_f / 6 + (hs.M₂ / 2) * C_st ^ 2 + hs.M_G * C_st + hs.M₁ * C_st
  let C_4 := hs.M_f / 24 + (hs.M₂ / 2) * C_st ^ 2 +
    (hs.M_G / 2) * C_st + hs.M₁ * C_st + hs.M_G * C_st
  let C_5 := hs.M_f / 120 + (hs.M₃ / 6) * C_st ^ 3 +
    (1 / 2 : ℝ) * (hs.M₂t * C_st ^ 2 + hs.M₂ * C_st ^ 2 + hs.M₂ * C_st ^ 2) +
    (hs.M_G / 6) * C_st + hs.M₁ * C_st + hs.M_G * C_st + (hs.M_G / 2) * C_st
  let C_rem := max 1 ((s : ℝ) * B₀ * max C_2 (max C_3 (max C_4 C_5)))
  have hCrem_pos : 0 < C_rem := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h_loc := min 1 h_st
  have hh_loc_pos : 0 < h_loc := lt_min zero_lt_one hhst
  refine ⟨C_rem, hCrem_pos, h_loc, hh_loc_pos, min_le_left _ _, fun tₙ h htₙ hh0 hhh htnh ↦ ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hhh_st : h ≤ h_st := hhh.trans (min_le_right _ _)
  have hBa := (hB hh0.le hh1).2.1
  have hst_all := fun i : Fin s ↦ hst tₙ h htₙ hh0 hhh_st htnh i
  have hwrap : ∀ (C_p : ℝ),
      (∀ i : Fin s, ‖evalPhiWeight (T.b i) S h
        (stageDefectRem T S hs tₙ h (p - 1) i)‖ ≤ B₀ * C_p * h ^ p) →
      C_p ≤ max C_2 (max C_3 (max C_4 C_5)) →
      ‖h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h (p - 1) i)‖ ≤
        C_rem * h ^ (p + 1) := fun C_p hterm hCp ↦ by
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    have hsum : ‖∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h (p - 1) i)‖ ≤
        (s : ℝ) * B₀ * C_p * h ^ p :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hmul : h * ((s : ℝ) * B₀ * C_p * h ^ p) ≤ C_rem * h ^ (p + 1) := by
      have hle : (s : ℝ) * B₀ * C_p ≤ C_rem := (mul_le_mul_of_nonneg_left hCp
        (mul_nonneg (Nat.cast_nonneg s) hB₀0)).trans (le_max_right _ _)
      rw [pow_succ']
      calc h * ((s : ℝ) * B₀ * C_p * h ^ p) = ((s : ℝ) * B₀ * C_p) * (h * h ^ p) := by ring
        _ ≤ C_rem * (h * h ^ p) := mul_le_mul_of_nonneg_right hle (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum hh0.le).trans hmul
  have hsum_norm_step : ∀ (C_p : ℝ) (f : Fin s → X),
      ∑ i : Fin s, evalPhiWeight (T.b i) S h (f i) =
        ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h (p - 1) i) →
      (∀ i : Fin s, ‖f i‖ ≤ C_p * h ^ p) →
      C_p ≤ max C_2 (max C_3 (max C_4 C_5)) →
      ‖h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h (p - 1) i)‖ ≤
        C_rem * h ^ (p + 1) := fun C_p f hfeq hfbd hCp ↦ by
    rw [← hfeq, norm_smul, Real.norm_of_nonneg hh0.le]
    have hsum : ‖∑ i : Fin s, evalPhiWeight (T.b i) S h (f i)‖ ≤
        (s : ℝ) * B₀ * C_p * h ^ p :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (le_opNorm _ _).trans
        (mul_le_mul (hBa i) (hfbd i) (norm_nonneg _) hB₀0)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hle : (s : ℝ) * B₀ * C_p ≤ C_rem := (mul_le_mul_of_nonneg_left hCp
      (mul_nonneg (Nat.cast_nonneg s) hB₀0)).trans (le_max_right _ _)
    rw [pow_succ']
    calc h * ‖∑ i : Fin s, evalPhiWeight (T.b i) S h (f i)‖
        ≤ h * ((s : ℝ) * B₀ * C_p * h ^ p) := mul_le_mul_of_nonneg_left hsum hh0.le
      _ = ((s : ℝ) * B₀ * C_p) * (h * h ^ p) := by ring
      _ ≤ C_rem * (h * h ^ p) := mul_le_mul_of_nonneg_right hle (by positivity)
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl | rfl
  · refine hwrap C_2 (fun i ↦ ?_) (le_max_left _ _)
    have hE := hst_all i
    have hdef := stageDefectRem_01_le T S hs (m := 1) (by omega) htₙ hh0.le htnh
      (hT_unit i).1 (hT_unit i).2 (hE.1.trans (by linarith [hs.hR]))
    norm_num [Nat.factorial] at hdef
    have hbd : ‖stageDefectRem T S hs tₙ h 1 i‖ ≤ C_2 * h ^ 2 :=
      (hdef.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE.2.1 hs.hM₁))).trans_eq
        (by dsimp [C_2]; ring)
    exact ((le_opNorm _ _).trans (mul_le_mul (hBa i) hbd (norm_nonneg _) hB₀0)).trans_eq
      (by ring)
  · obtain ⟨_, hc3, _⟩ := hT_ord.2.2.2.1 rfl
    refine hsum_norm_step C_3 (fun i ↦ stageDefectRem T S hs tₙ h 2 i -
        (h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i)) ?_ (fun i ↦ ?_)
      (le_max_of_le_right (le_max_left _ _))
    · simp only [map_sub]
      rw [Finset.sum_sub_distrib, sum_b_order2_zero hT_sc hT_unit hc3 S hs hh0.le, sub_zero]
    · have hE := hst_all i
      have h3 := hE.2.2.2.1 (by omega)
      have hdef := stageDefectRem_2_le T S hs (by omega) htₙ hh0.le htnh
        (hT_unit i).1 (hT_unit i).2 (hE.1.trans (by linarith [hs.hR])) (stageE2 T S hs tₙ h i)
      have hsq : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 ≤
          C_st ^ 2 * h ^ 3 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2
        have h43 : h ^ 4 ≤ h ^ 3 := by
          calc h ^ 4 = h ^ 3 * h := by ring
            _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
            _ = h ^ 3 := mul_one _
        exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h43 (sq_nonneg _))
      have hc : hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤
          hs.M_G * C_st * h ^ 3 := by
        calc hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖
            = hs.M_G * (h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖) := by ring
          _ ≤ hs.M_G * (C_st * h ^ 3) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left hE.2.1 hh0.le).trans_eq (by ring)) hs.hM_G
          _ = hs.M_G * C_st * h ^ 3 := by ring
      exact (hdef.trans (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsq (div_nonneg hs.hM₂ (by norm_num)))) hc)
        (mul_le_mul_of_nonneg_left h3.2 hs.hM₁))).trans_eq (by dsimp [C_3]; ring)
  · obtain ⟨_, _, hc3, hc5, hc6, hc7, _⟩ := hT_ord.2.2.2.2.1 rfl
    refine hsum_norm_step C_4 (fun i ↦ stageDefectRem T S hs tₙ h 3 i -
        ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i) +
          (h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i) +
            (T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i)))) ?_ (fun i ↦ ?_)
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · simp only [map_sub, map_add]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_b_order2_zero hT_sc hT_unit hc3 S hs hh0.le,
        sum_b_order3_zero hT_sc hT_unit hc5 hc6 hc7 S hs hh0.le, add_zero, sub_zero]
    · have hE := hst_all i
      have h3 := hE.2.2.2.1 (by omega)
      have h4 := hE.2.2.2.2.1 (by omega)
      have hdef := stageDefectRem_3_le T S hs (by omega) htₙ hh0.le htnh
        (hT_unit i).1 (hT_unit i).2 (hE.1.trans (by linarith [hs.hR]))
        (stageE2 T S hs tₙ h i) (stageE3 T S hs tₙ h i)
      have hsq : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 ≤
          C_st ^ 2 * h ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2).trans_eq (by ring)
      have hc : (hs.M_G / 2) * h ^ 2 *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤
          (hs.M_G / 2) * C_st * h ^ 4 := by
        calc (hs.M_G / 2) * h ^ 2 *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖
            = (hs.M_G / 2) * (h ^ 2 *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖) := by ring
          _ ≤ (hs.M_G / 2) * (C_st * h ^ 4) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left hE.2.1 (sq_nonneg h)).trans_eq (by ring))
                (div_nonneg hs.hM_G (by norm_num))
          _ = (hs.M_G / 2) * C_st * h ^ 4 := by ring
      have he3 : hs.M_G * h *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
            (h ^ 2) • stageE2 T S hs tₙ h i‖ ≤
          hs.M_G * C_st * h ^ 4 := by
        calc hs.M_G * h *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖
            = hs.M_G * (h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖) := by ring
          _ ≤ hs.M_G * (C_st * h ^ 4) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left h3.2 hh0.le).trans_eq (by ring)) hs.hM_G
          _ = hs.M_G * C_st * h ^ 4 := by ring
      exact (hdef.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsq (div_nonneg hs.hM₂ (by norm_num)))) hc)
        (mul_le_mul_of_nonneg_left h4.2 hs.hM₁)) he3)).trans_eq (by dsimp [C_4]; ring)
  · obtain ⟨_, _, hc3, _, hc5, hc6, hc7, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, _⟩ :=
      hT_ord.2.2.2.2.2 rfl
    refine hsum_norm_step C_5 (fun i ↦ stageDefectRem T S hs tₙ h 4 i -
        ((h ^ 2) • hs.G₁_deriv 0 tₙ (stageE2 T S hs tₙ h i) +
          (h ^ 3) • (hs.G₁_deriv 0 tₙ (stageE3 T S hs tₙ h i) +
            (T.c i) • hs.G₁_deriv 1 tₙ (stageE2 T S hs tₙ h i)) +
          (h ^ 4) • (hs.G₁_deriv 0 tₙ (stageE4 T S hs tₙ h i) +
            (T.c i) • hs.G₁_deriv 1 tₙ (stageE3 T S hs tₙ h i) +
            ((T.c i) ^ 2 / 2) • hs.G₁_deriv 2 tₙ (stageE2 T S hs tₙ h i) +
            (1 / 2 : ℝ) • hs.D₂ tₙ (u tₙ)
              (stageE2 T S hs tₙ h i) (stageE2 T S hs tₙ h i)))) ?_ (fun i ↦ ?_)
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · simp only [map_sub, map_add]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_b_order2_zero hT_sc hT_unit hc3 S hs hh0.le,
        sum_b_order3_zero hT_sc hT_unit hc5 hc6 hc7 S hs hh0.le,
        sum_b_order4_zero hT_sc hT_unit hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 S hs hh0.le,
        add_zero, add_zero, sub_zero]
    · have hE := hst_all i
      have h3 := hE.2.2.2.1 (by omega)
      have h4 := hE.2.2.2.2.1 (by omega)
      have h5 := hE.2.2.2.2.2 (by omega)
      have hdef := stageDefectRem_4_le T S hs le_rfl htₙ hh0.le htnh
        (hT_unit i).1 (hT_unit i).2 (hE.1.trans (by linarith [hs.hR]))
        (stageE2 T S hs tₙ h i) (stageE3 T S hs tₙ h i) (stageE4 T S hs tₙ h i)
      have h65 : h ^ 6 ≤ h ^ 5 := by
        calc h ^ 6 = h ^ 5 * h := by ring
          _ ≤ h ^ 5 * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
          _ = h ^ 5 := mul_one _
      have hcube : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 3 ≤
          C_st ^ 3 * h ^ 5 :=
        ((pow_le_pow_left₀ (norm_nonneg _) hE.2.1 3).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left h65 (by positivity))
      have hD2t : hs.M₂t * h *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 ≤
          hs.M₂t * C_st ^ 2 * h ^ 5 := by
        have hsq : ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 ≤
            C_st ^ 2 * h ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2).trans_eq (by ring)
        calc hs.M₂t * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2
            = hs.M₂t * (h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2) := by
              ring
          _ ≤ hs.M₂t * (C_st ^ 2 * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left hsq hh0.le).trans_eq (by ring)) hs.hM₂t
          _ = hs.M₂t * C_st ^ 2 * h ^ 5 := by ring
      have hD2a : hs.M₂ *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
            (h ^ 2) • stageE2 T S hs tₙ h i‖ *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤
          hs.M₂ * C_st ^ 2 * h ^ 5 := by
        calc hs.M₂ *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖ *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖
            = hs.M₂ * (‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖ *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖) := by ring
          _ ≤ hs.M₂ * (C_st ^ 2 * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul h3.2 hE.2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring))
                hs.hM₂
          _ = hs.M₂ * C_st ^ 2 * h ^ 5 := by ring
      have he2_norm : ‖(h ^ 2) • stageE2 T S hs tₙ h i‖ ≤ C_st * h ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
        exact (mul_le_mul_of_nonneg_left hE.2.2.1 (sq_nonneg h)).trans_eq (by ring)
      have hD2b : hs.M₂ * ‖(h ^ 2) • stageE2 T S hs tₙ h i‖ *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
            (h ^ 2) • stageE2 T S hs tₙ h i‖ ≤
          hs.M₂ * C_st ^ 2 * h ^ 5 := by
        calc hs.M₂ * ‖(h ^ 2) • stageE2 T S hs tₙ h i‖ *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖
            = hs.M₂ * (‖(h ^ 2) • stageE2 T S hs tₙ h i‖ *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                  (h ^ 2) • stageE2 T S hs tₙ h i‖) := by ring
          _ ≤ hs.M₂ * (C_st ^ 2 * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul he2_norm h3.2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
                hs.hM₂
          _ = hs.M₂ * C_st ^ 2 * h ^ 5 := by ring
      have hG1c : (hs.M_G / 6) * h ^ 3 *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ≤
          (hs.M_G / 6) * C_st * h ^ 5 := by
        calc (hs.M_G / 6) * h ^ 3 *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖
            = (hs.M_G / 6) * (h ^ 3 *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖) := by ring
          _ ≤ (hs.M_G / 6) * (C_st * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left hE.2.1 (by positivity)).trans_eq (by ring))
                (div_nonneg hs.hM_G (by norm_num))
          _ = (hs.M_G / 6) * C_st * h ^ 5 := by ring
      have he4_b : hs.M_G * h *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
            (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i‖ ≤
          hs.M_G * C_st * h ^ 5 := by
        calc hs.M_G * h *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i‖
            = hs.M_G * (h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i‖) := by
              ring
          _ ≤ hs.M_G * (C_st * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left h4.2 hh0.le).trans_eq (by ring)) hs.hM_G
          _ = hs.M_G * C_st * h ^ 5 := by ring
      have he3_b : (hs.M_G / 2) * h ^ 2 *
          ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
            (h ^ 2) • stageE2 T S hs tₙ h i‖ ≤
          (hs.M_G / 2) * C_st * h ^ 5 := by
        calc (hs.M_G / 2) * h ^ 2 *
              ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖
            = (hs.M_G / 2) * (h ^ 2 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖) := by ring
          _ ≤ (hs.M_G / 2) * (C_st * h ^ 5) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left h3.2 (sq_nonneg h)).trans_eq (by ring))
                (div_nonneg hs.hM_G (by norm_num))
          _ = (hs.M_G / 2) * C_st * h ^ 5 := by ring
      have h_rhs :
          hs.M_f / 120 * h ^ 5 +
            hs.M₃ / 6 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 3 +
            1 / 2 * (hs.M₂t * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ ^ 2 +
              hs.M₂ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                (h ^ 2) • stageE2 T S hs tₙ h i‖ *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
              hs.M₂ * ‖(h ^ 2) • stageE2 T S hs tₙ h i‖ *
                ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
                  (h ^ 2) • stageE2 T S hs tₙ h i‖) +
            hs.M_G / 6 * h ^ 3 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h)‖ +
            hs.M₁ * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
              (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i -
              (h ^ 4) • stageE4 T S hs tₙ h i‖ +
            hs.M_G * h * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
              (h ^ 2) • stageE2 T S hs tₙ h i - (h ^ 3) • stageE3 T S hs tₙ h i‖ +
            hs.M_G / 2 * h ^ 2 * ‖T.semigroupStage S g tₙ h (u tₙ) i - u (tₙ + T.c i * h) -
              (h ^ 2) • stageE2 T S hs tₙ h i‖ ≤
          C_5 * h ^ 5 :=
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcube (div_nonneg hs.hM₃ (by norm_num))))
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD2t hD2a) hD2b)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)))
          hG1c) (mul_le_mul_of_nonneg_left h5 hs.hM₁)) he4_b) he3_b).trans_eq
          (by dsimp [C_5]; ring)
      exact hdef.trans h_rhs

/-- Local truncation error representation `(3.1)`–`(3.2)` for `SatisfiesThm31OrderConditions`
of order `2 ≤ p ≤ 5`: `u_{n+1} - u(t_n + h) = h^p ψ_p(h; S) f^{(p-1)}(t_n) + O(h^{p+1})` together
with `T.WeakCond p` (`ψ_p(0) = 0`). -/
theorem local_truncation_eq_add_rem {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (hT_ord : ExpRKTableau.SatisfiesThm31OrderConditions.{u} T p)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u p) :
    T.WeakCond p ∧ ∃ C_loc > 0, ∃ h_loc > 0, h_loc ≤ 1 ∧
      ∀ tₙ h : ℝ, t₀ ≤ tₙ → 0 < h → h ≤ h_loc → tₙ + h ≤ T₁ →
        ‖T.semigroupStep S g tₙ h (u tₙ) - u (tₙ + h) -
          (h ^ p) • evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) tₙ)‖ ≤
          C_loc * h ^ (p + 1) := by
  have hT_ord_copy := hT_ord
  rcases hT_ord with ⟨hp2, hp5, h2, h3, h4, h5⟩
  have hweak : T.WeakCond p := by
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact (h3 rfl).2.2
    · exact (h4 rfl).2.2.2.2.2.2
    · exact (h5 rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨C_st_rem, hCst_rem, h_loc, hh_loc, hh_loc1, hst_rem⟩ :=
    norm_sum_b_stageDefectRem_le_of_ord hT_sc hT_unit hT_ord_copy S hmild hs
  obtain ⟨ω, M_S, B₀, hb, h1B₀, hB⟩ := exists_tableau_op_bound S T hT_sc hT_unit
  let C_loc := C_st_rem + B₀ * hs.M_f
  have hCloc_pos : 0 < C_loc := by
    have h1 : 0 ≤ B₀ * hs.M_f := mul_nonneg (zero_le_one.trans h1B₀) hs.hM_f
    linarith
  refine ⟨hweak, C_loc, hCloc_pos, h_loc, hh_loc, hh_loc1, fun tₙ h htₙ hh0 hhh htnh ↦ ?_⟩
  have hh1 : h ≤ 1 := hhh.trans hh_loc1
  have htn_mem : tₙ ∈ Set.Icc t₀ T₁ := ⟨htₙ, by linarith⟩
  have hmaster := step_master_eq T S hs htn_mem (h := h) (p - 1)
  have hpsi_sum : (∑ r ∈ Finset.range (p - 1), (h ^ (r + 2)) •
      evalPhiWeight (T.psi (r + 2)) S h (hs.f_deriv (r + 1) tₙ)) =
      (h ^ p) • evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) tₙ) := by
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl | rfl
    · simp
    · have hc1 : ExpRKTableau.Cond1.{u} T := (h3 rfl).1
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [evalPhiWeight_psi_eq_zero_of_cond1 T hT_sc hc1 S hh0.le]
    · obtain ⟨hc1, hc2, _⟩ := h4 rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [evalPhiWeight_psi_eq_zero_of_cond1 T hT_sc hc1 S hh0.le,
        evalPhiWeight_psi_eq_zero_of_cond2 T hT_sc hc2 S hh0.le]
    · obtain ⟨hc1, hc2, _, hc4, _⟩ := h5 rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [evalPhiWeight_psi_eq_zero_of_cond1 T hT_sc hc1 S hh0.le,
        evalPhiWeight_psi_eq_zero_of_cond2 T hT_sc hc2 S hh0.le,
        evalPhiWeight_psi_eq_zero_of_cond4 T hT_sc hc4 S hh0.le]
  have hsub : T.semigroupStep S g tₙ h (u tₙ) - u (tₙ + h) -
      (h ^ p) • evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) tₙ) =
      h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (stageDefectRem T S hs tₙ h (p - 1) i) -
        stepDuhRem S hs tₙ h (p - 1) := by
    rw [hmaster, hpsi_sum]; abel
  have hduh := norm_stepDuhRem_le S hb (fun {h'} h0 h1 c hc m ↦
    (hB h0 h1).2.2.2 c hc |>.2.2 m) hmild (by omega) hs (m := p - 1) (by omega) htₙ hh0.le hh1
    htnh
  have hduh' : ‖stepDuhRem S hs tₙ h (p - 1)‖ ≤ B₀ * hs.M_f * h ^ (p + 1) := by
    rwa [show p - 1 + 2 = p + 1 by omega] at hduh
  rw [hsub]
  exact ((norm_sub_le _ _).trans (add_le_add (hst_rem tₙ h htₙ hh0 hhh htnh) hduh')).trans_eq
    (by dsimp [C_loc]; ring)

end LocalTruncation

end Papers.arxiv_2009_12714
