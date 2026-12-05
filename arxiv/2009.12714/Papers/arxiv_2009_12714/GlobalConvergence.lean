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

public import Papers.arxiv_2009_12714.LocalTruncation
public import Papers.arxiv_2009_12714.OrderConditions

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import all Papers.arxiv_2009_12714.Defs

/-!
# Global Convergence (`Theorem 3.1`), Scheme Corollaries, and Unbounded-Growth Non-Vacuity

Formalizes Section 3 (Theorem 3.1, `(3.6)`–`(3.9)`) of Vu Thai Luan, *"Efficient exponential
Runge--Kutta methods of high order: construction and implementation"* (`arXiv:2009.12714v1`,
BIT Numer. Math. 61 (2021), DOI `10.1007/s10543-020-00834-z`):

1. `semigroupStage_step_strip_stability`: Lipschitz strip stability of `ExpRKTableau.semigroupStep`
   near the exact trajectory `u(t_n)`.
2. `global_error_recursion`: exact semigroup variation-of-constants error recursion `(3.6)`/`(3.9)`.
3. `theorem_3_1`: global order-$p$ convergence (`2 ≤ p ≤ 5`) for analytic $C_0$-semigroups under
   `SatisfiesThm31OrderConditions`, combining `local_truncation_eq_add_rem`, discrete parabolic
   smoothing (`exists_abel_bound_of_isAnalyticSemigroup`), strip stability, and
   `discrete_gronwall_time_mesh`.
4. Unit-node and convergence corollaries for `expRK2s2`, `expRK3s3`, `expRK4s6`, and `expRK5s10`.
5. `theorem_3_1_nonvacuous`: non-vacuity witness on `ℂ` with the unbounded-growth analytic
   semigroup `expGrowthSemigroup ℂ` (`¬ IsBoundedAnalyticSemigroup`).
-/

public section

namespace Papers.arxiv_2009_12714

open MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups ContinuousLinearMap
open scoped BigOperators

universe u

section StripStabilityAndGlobal

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem geom_rec_eq (α β : ℝ) :
    ∀ k : ℕ, α + β * ∑ i ∈ Finset.range k, α * (1 + β) ^ i = α * (1 + β) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, geom_rec_eq α β k]
    ring

private theorem sum_fin_lt_eq_sum_range {s : ℕ} (f : ℕ → ℝ) (i : Fin s) :
    (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then f j else 0) =
      ∑ m ∈ Finset.range (i : ℕ), f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < (i : ℕ) then f k else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
    fun _ _ ↦ rfl

/-- Local strip Lipschitz stability of `ExpRKTableau.semigroupStage` and `semigroupStep` around
the exact solution `u(tₙ)`. -/
theorem semigroupStage_step_strip_stability {s p : ℕ} {T : ExpRKTableau s}
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hp : 2 ≤ p)
    (hs : StripSmoothness g t₀ T₁ u p) :
    ∃ r_stab > 0, ∃ K_stab > 0, ∃ h_stab > 0, h_stab ≤ 1 ∧
      ∀ {tₙ h : ℝ} {v : X}, t₀ ≤ tₙ → 0 < h → h ≤ h_stab → tₙ + h ≤ T₁ →
        ‖v - u tₙ‖ ≤ r_stab →
        ‖T.semigroupStep S g tₙ h v - T.semigroupStep S g tₙ h (u tₙ) -
            S.realOperator h (v - u tₙ)‖ ≤
          K_stab * h * ‖v - u tₙ‖ := by
  obtain ⟨_, _, h_st, hh_st, hst⟩ :=
    stage_exact_close_and_expansion hT_sc hT_unit S hmild hp hs
  obtain ⟨ω, M_S, B₀, _, h1B₀, hB⟩ := exists_tableau_op_bound S T hT_sc hT_unit
  have hB₀0 : 0 ≤ B₀ := zero_le_one.trans h1B₀
  have hM₁ := hs.hM₁
  let α : ℝ := B₀ * (1 + hs.M₁) + (s : ℝ) * B₀ * hs.M₁
  let β : ℝ := B₀ * hs.M₁
  let C_stage : ℝ := α * (1 + β) ^ s
  have hα_pos : 1 ≤ α := by
    have h1 : 1 ≤ B₀ * (1 + hs.M₁) := by nlinarith
    have h2 : 0 ≤ (s : ℝ) * B₀ * hs.M₁ := by positivity
    linarith
  have hβ_nn : 0 ≤ β := mul_nonneg hB₀0 hM₁
  have h1β : 1 ≤ 1 + β := le_add_of_nonneg_right hβ_nn
  have hCstage_ge1 : 1 ≤ C_stage := by
    dsimp only [C_stage]
    exact one_le_mul_of_one_le_of_one_le hα_pos (one_le_pow₀ h1β)
  let r_stab : ℝ := (hs.R / 2) / C_stage
  let K_stab : ℝ := 1 + B₀ * hs.M₁ + (s : ℝ) * B₀ * hs.M₁ * (C_stage + 1)
  let h_stab : ℝ := min 1 h_st
  have hr_pos : 0 < r_stab := div_pos (half_pos hs.hR) (lt_of_lt_of_le zero_lt_one hCstage_ge1)
  have hK_pos : 0 < K_stab := by
    dsimp only [K_stab]
    have hnn : 0 ≤ B₀ * hs.M₁ + (s : ℝ) * B₀ * hs.M₁ * (C_stage + 1) := by positivity
    linarith
  have hh_pos : 0 < h_stab := lt_min zero_lt_one hh_st
  refine ⟨r_stab, hr_pos, K_stab, hK_pos, h_stab, hh_pos, min_le_left _ _, ?_⟩
  intro tₙ h v htₙ hh0 hhh htnh hvr
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hhh_st : h ≤ h_st := hhh.trans (min_le_right _ _)
  have htn_mem : tₙ ∈ Set.Icc t₀ T₁ := ⟨htₙ, by linarith⟩
  have hvr_R2 : ‖v - u tₙ‖ ≤ hs.R / 2 := by
    calc ‖v - u tₙ‖ ≤ r_stab := hvr
      _ ≤ (hs.R / 2) / 1 := div_le_div_of_nonneg_left (half_pos hs.hR).le zero_lt_one hCstage_ge1
      _ = hs.R / 2 := div_one _
  have hvr_R : ‖v - u tₙ‖ ≤ hs.R := hvr_R2.trans (by linarith [hs.hR])
  have hu_R : ‖u tₙ - u tₙ‖ ≤ hs.R := by simp [hs.hR.le]
  have hgv : ‖g tₙ v - g tₙ (u tₙ)‖ ≤ hs.M₁ * ‖v - u tₙ‖ :=
    strip_lipschitz hs htn_mem hvr_R hu_R
  obtain ⟨hBa, hBb, _, hBop⟩ := hB hh0.le hh1
  have hphi1 : ‖S.phiOperator 1 h‖ ≤ B₀ := by
    simpa only [one_mul] using (hBop 1 (Set.right_mem_Icc.mpr zero_le_one)).2.1
  have hstage : ∀ k : ℕ, ∀ j : Fin s, (j : ℕ) = k →
      ‖T.semigroupStage S g tₙ h v j - T.semigroupStage S g tₙ h (u tₙ) j‖ ≤
        α * (1 + β) ^ (j : ℕ) * ‖v - u tₙ‖ ∧
      ‖T.semigroupStage S g tₙ h v j - u (tₙ + T.c j * h)‖ ≤ hs.R := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj
      subst hj
      have hc0 : 0 ≤ T.c j := (hT_unit j).1
      have hc1 : T.c j ≤ 1 := (hT_unit j).2
      have hreal_bd : ‖S.realOperator (T.c j * h)‖ ≤ B₀ := (hBop (T.c j) ⟨hc0, hc1⟩).1
      have hphi_bd : ‖S.phiOperator 1 (T.c j * h)‖ ≤ B₀ := (hBop (T.c j) ⟨hc0, hc1⟩).2.1
      have hdiff_eq : T.semigroupStage S g tₙ h v j - T.semigroupStage S g tₙ h (u tₙ) j =
          S.realOperator (T.c j * h) (v - u tₙ) +
            (T.c j * h) • S.phiOperator 1 (T.c j * h) (g tₙ v - g tₙ (u tₙ)) +
            h • ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h
                (T.semigroupStageDefect S g tₙ h v l - T.semigroupStageDefect S g tₙ h (u tₙ) l)
            else 0 := by
        rw [ExpRKTableau.semigroupStage_eq, ExpRKTableau.semigroupStage_eq]
        have hsum_sub : (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h (T.semigroupStageDefect S g tₙ h v l) else 0) -
            (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h (T.semigroupStageDefect S g tₙ h (u tₙ) l) else 0) =
            ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
              evalPhiWeight (T.a j l) S h
                (T.semigroupStageDefect S g tₙ h v l - T.semigroupStageDefect S g tₙ h (u tₙ) l)
            else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp [map_sub]
        rw [← hsum_sub]
        simp only [map_sub, smul_sub]
        abel
      have ht1 : ‖S.realOperator (T.c j * h) (v - u tₙ)‖ ≤ B₀ * ‖v - u tₙ‖ :=
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hreal_bd (norm_nonneg _))
      have ht2 : ‖(T.c j * h) • S.phiOperator 1 (T.c j * h) (g tₙ v - g tₙ (u tₙ))‖ ≤
          B₀ * hs.M₁ * ‖v - u tₙ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc0 hh0.le)]
        have hch : T.c j * h ≤ 1 := (mul_le_of_le_one_left hh0.le hc1).trans hh1
        have hop := (le_opNorm _ _).trans (mul_le_mul hphi_bd hgv (norm_nonneg _) hB₀0)
        exact (mul_le_mul hch hop (norm_nonneg _) zero_le_one).trans_eq (by ring)
      have hterm : ∀ l : Fin s, h * ‖if (l : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j l) S h
              (T.semigroupStageDefect S g tₙ h v l - T.semigroupStageDefect S g tₙ h (u tₙ) l)
          else 0‖ ≤
          B₀ * hs.M₁ * ‖v - u tₙ‖ +
            β * (if (l : ℕ) < (j : ℕ) then α * (1 + β) ^ (l : ℕ) else 0) * ‖v - u tₙ‖ := by
        intro l
        by_cases hlj : (l : ℕ) < (j : ℕ)
        · simp only [hlj, ↓reduceIte]
          have ihl := ih (l : ℕ) hlj l rfl
          have htcl : tₙ + T.c l * h ∈ Set.Icc t₀ T₁ :=
            ⟨by nlinarith [(hT_unit l).1], by nlinarith [(hT_unit l).2]⟩
          have hu_cl := (hst tₙ h htₙ hh0 hhh_st htnh l).1.trans
            (by linarith [hs.hR] : hs.R / 2 ≤ hs.R)
          have hgl := strip_lipschitz hs htcl ihl.2 hu_cl
          have hdl : ‖T.semigroupStageDefect S g tₙ h v l -
              T.semigroupStageDefect S g tₙ h (u tₙ) l‖ ≤
              hs.M₁ * (α * (1 + β) ^ (l : ℕ) * ‖v - u tₙ‖) + hs.M₁ * ‖v - u tₙ‖ := by
            rw [ExpRKTableau.semigroupStageDefect_def, ExpRKTableau.semigroupStageDefect_def]
            have hsub : g (tₙ + T.c l * h) (T.semigroupStage S g tₙ h v l) - g tₙ v -
                (g (tₙ + T.c l * h) (T.semigroupStage S g tₙ h (u tₙ) l) - g tₙ (u tₙ)) =
                (g (tₙ + T.c l * h) (T.semigroupStage S g tₙ h v l) -
                  g (tₙ + T.c l * h) (T.semigroupStage S g tₙ h (u tₙ) l)) -
                (g tₙ v - g tₙ (u tₙ)) := by abel
            rw [hsub]
            exact (norm_sub_le _ _).trans (add_le_add (hgl.trans (mul_le_mul_of_nonneg_left
              ihl.1 hM₁)) hgv)
          have ha_bd := (le_opNorm _ _).trans (mul_le_mul (hBa j l) hdl (norm_nonneg _) hB₀0)
          exact (mul_le_mul hh1 ha_bd (norm_nonneg _) zero_le_one).trans_eq
            (by dsimp only [β]; ring)
        · simp only [hlj, ↓reduceIte, norm_zero, mul_zero]
          positivity
      have ht3 : ‖h • ∑ l : Fin s, if (l : ℕ) < (j : ℕ) then
            evalPhiWeight (T.a j l) S h
              (T.semigroupStageDefect S g tₙ h v l - T.semigroupStageDefect S g tₙ h (u tₙ) l)
          else 0‖ ≤
          ((s : ℝ) * B₀ * hs.M₁ +
            β * ∑ m ∈ Finset.range (j : ℕ), α * (1 + β) ^ m) * ‖v - u tₙ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hh0.le]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh0.le).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        have hiff : (∑ l : Fin s, if (l : ℕ) < (j : ℕ) then α * (1 + β) ^ (l : ℕ) else 0) =
            ∑ m ∈ Finset.range (j : ℕ), α * (1 + β) ^ m :=
          sum_fin_lt_eq_sum_range (fun m ↦ α * (1 + β) ^ m) j
        rw [hiff]
        exact le_of_eq (by ring)
      have htot : ‖T.semigroupStage S g tₙ h v j - T.semigroupStage S g tₙ h (u tₙ) j‖ ≤
          α * (1 + β) ^ (j : ℕ) * ‖v - u tₙ‖ := by
        rw [hdiff_eq]
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        refine (add_le_add (add_le_add ht1 ht2) ht3).trans_eq ?_
        rw [← geom_rec_eq α β (j : ℕ)]
        dsimp only [α]
        ring
      have hR : ‖T.semigroupStage S g tₙ h v j - u (tₙ + T.c j * h)‖ ≤ hs.R := by
        have hsp : T.semigroupStage S g tₙ h v j - u (tₙ + T.c j * h) =
            (T.semigroupStage S g tₙ h v j - T.semigroupStage S g tₙ h (u tₙ) j) +
            (T.semigroupStage S g tₙ h (u tₙ) j - u (tₙ + T.c j * h)) := by abel
        have hst_j := (hst tₙ h htₙ hh0 hhh_st htnh j).1
        have hpow : α * (1 + β) ^ (j : ℕ) ≤ C_stage := by
          dsimp only [C_stage]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1β j.isLt.le) (by positivity)
        have hcr : C_stage * r_stab = hs.R / 2 := by
          dsimp only [r_stab]
          exact mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one hCstage_ge1).ne'
        rw [hsp]
        have htotR : ‖T.semigroupStage S g tₙ h v j - T.semigroupStage S g tₙ h (u tₙ) j‖ ≤
            hs.R / 2 :=
          htot.trans ((mul_le_mul hpow hvr (norm_nonneg _) (by positivity)).trans_eq hcr)
        exact (norm_add_le _ _).trans ((add_le_add htotR hst_j).trans_eq (by ring))
      exact ⟨htot, hR⟩
  have hstage_all : ∀ i : Fin s,
      ‖T.semigroupStage S g tₙ h v i - T.semigroupStage S g tₙ h (u tₙ) i‖ ≤
        C_stage * ‖v - u tₙ‖ ∧
      ‖T.semigroupStage S g tₙ h v i - u (tₙ + T.c i * h)‖ ≤ hs.R := fun i ↦ by
    have hi := hstage (i : ℕ) i rfl
    have hpow : α * (1 + β) ^ (i : ℕ) ≤ C_stage := by
      dsimp only [C_stage]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1β i.isLt.le) (by positivity)
    exact ⟨hi.1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)), hi.2⟩
  have hstep_eq : T.semigroupStep S g tₙ h v - T.semigroupStep S g tₙ h (u tₙ) -
      S.realOperator h (v - u tₙ) =
      h • S.phiOperator 1 h (g tₙ v - g tₙ (u tₙ)) +
      h • ∑ i : Fin s, evalPhiWeight (T.b i) S h
        (T.semigroupStageDefect S g tₙ h v i - T.semigroupStageDefect S g tₙ h (u tₙ) i) := by
    rw [ExpRKTableau.semigroupStep_def, ExpRKTableau.semigroupStep_def]
    have hsum_sub : (∑ i : Fin s,
          evalPhiWeight (T.b i) S h (T.semigroupStageDefect S g tₙ h v i)) -
        (∑ i : Fin s,
          evalPhiWeight (T.b i) S h (T.semigroupStageDefect S g tₙ h (u tₙ) i)) =
        ∑ i : Fin s, evalPhiWeight (T.b i) S h
          (T.semigroupStageDefect S g tₙ h v i - T.semigroupStageDefect S g tₙ h (u tₙ) i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (map_sub _ _ _).symm
    rw [← hsum_sub]
    simp only [map_sub, smul_sub]
    abel
  have hp1 : ‖h • S.phiOperator 1 h (g tₙ v - g tₙ (u tₙ))‖ ≤ (B₀ * hs.M₁) * h * ‖v - u tₙ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    exact (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
      (mul_le_mul hphi1 hgv (norm_nonneg _) hB₀0)) hh0.le).trans_eq (by ring)
  have hp2 : ‖h • ∑ i : Fin s, evalPhiWeight (T.b i) S h
      (T.semigroupStageDefect S g tₙ h v i - T.semigroupStageDefect S g tₙ h (u tₙ) i)‖ ≤
      ((s : ℝ) * B₀ * hs.M₁ * (C_stage + 1)) * h * ‖v - u tₙ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
    have hdi : ∀ i : Fin s, ‖evalPhiWeight (T.b i) S h
        (T.semigroupStageDefect S g tₙ h v i - T.semigroupStageDefect S g tₙ h (u tₙ) i)‖ ≤
        B₀ * hs.M₁ * (C_stage + 1) * ‖v - u tₙ‖ := fun i ↦ by
      have htci : tₙ + T.c i * h ∈ Set.Icc t₀ T₁ :=
        ⟨by nlinarith [(hT_unit i).1], by nlinarith [(hT_unit i).2]⟩
      have hu_ci := (hst tₙ h htₙ hh0 hhh_st htnh i).1.trans
        (by linarith [hs.hR] : hs.R / 2 ≤ hs.R)
      have hgi := strip_lipschitz hs htci (hstage_all i).2 hu_ci
      have hdi_bd : ‖T.semigroupStageDefect S g tₙ h v i -
          T.semigroupStageDefect S g tₙ h (u tₙ) i‖ ≤ hs.M₁ * (C_stage + 1) * ‖v - u tₙ‖ := by
        rw [ExpRKTableau.semigroupStageDefect_def, ExpRKTableau.semigroupStageDefect_def]
        have hsub : g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h v i) - g tₙ v -
            (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i) - g tₙ (u tₙ)) =
            (g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h v i) -
              g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h (u tₙ) i)) -
            (g tₙ v - g tₙ (u tₙ)) := by abel
        rw [hsub]
        exact ((norm_sub_le _ _).trans (add_le_add (hgi.trans (mul_le_mul_of_nonneg_left
          (hstage_all i).1 hM₁)) hgv)).trans_eq (by ring)
      exact ((le_opNorm _ _).trans (mul_le_mul (hBb i) hdi_bd (norm_nonneg _) hB₀0)).trans_eq
        (by ring)
    have hsum : ‖∑ i : Fin s, evalPhiWeight (T.b i) S h
        (T.semigroupStageDefect S g tₙ h v i - T.semigroupStageDefect S g tₙ h (u tₙ) i)‖ ≤
        (s : ℝ) * B₀ * hs.M₁ * (C_stage + 1) * ‖v - u tₙ‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdi i).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    exact (mul_le_mul_of_nonneg_left hsum hh0.le).trans_eq (by ring)
  rw [hstep_eq]
  refine (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans ?_)
  have hle : B₀ * hs.M₁ + (s : ℝ) * B₀ * hs.M₁ * (C_stage + 1) ≤ K_stab := by
    dsimp only [K_stab]; linarith
  calc (B₀ * hs.M₁) * h * ‖v - u tₙ‖ + ((s : ℝ) * B₀ * hs.M₁ * (C_stage + 1)) * h * ‖v - u tₙ‖
      = (B₀ * hs.M₁ + (s : ℝ) * B₀ * hs.M₁ * (C_stage + 1)) * (h * ‖v - u tₙ‖) := by ring
    _ ≤ K_stab * (h * ‖v - u tₙ‖) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg hh0.le (norm_nonneg _))
    _ = K_stab * h * ‖v - u tₙ‖ := by ring

omit [CompleteSpace X] in
/-- Abstract semigroup variation-of-constants discrete Duhamel telescoping formula. -/
private theorem semigroup_discrete_duhamel (S : StronglyContinuousSemigroup X)
    {h : ℝ} (hh : 0 ≤ h) (e δ : ℕ → X) (he0 : e 0 = 0)
    (hrec : ∀ k : ℕ, e (k + 1) = S.realOperator h (e k) + δ k) :
    ∀ m : ℕ, e m = ∑ i ∈ Finset.range m, S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (δ i) := by
  intro m
  induction m with
  | zero => simp [he0]
  | succ m ih =>
    rw [hrec m, ih, Finset.sum_range_succ, map_sum, Nat.add_sub_cancel, Nat.sub_self,
      Nat.cast_zero, zero_mul, S.realOperator_zero_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hidx : m - i = 1 + (m - 1 - i) := by omega
    rw [hidx, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      S.realOperator_add_apply h (((m - 1 - i : ℕ) : ℝ) * h) hh (by positivity)]

/-- Exact semigroup global error recursion `(3.6)`/`(3.9)` matching Section 3 of
`arXiv:2009.12714v1`: propagating the stability defect, higher-order local remainder, and
Abel-summable `ψ_p` leading term over `Finset.range m`. -/
theorem global_error_recursion {s p : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hs : StripSmoothness g t₀ T₁ u p) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    let u_num := T.semigroupTrajectory S g t₀ h (u t₀)
    let e := fun k : ℕ ↦ u_num k - u (t₀ + (k : ℝ) * h)
    let Δ_stab := fun i : ℕ ↦ T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u_num i) -
      T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) - S.realOperator h (e i)
    let Δ_rem := fun i : ℕ ↦ T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) -
      u (t₀ + ((i + 1 : ℕ) : ℝ) * h) -
      (h ^ p) • evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h))
    e m =
      (∑ i ∈ Finset.range m, S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (Δ_stab i)) +
      (∑ i ∈ Finset.range m, S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (Δ_rem i)) +
      (h ^ p) • ∑ i ∈ Finset.range m, S.realOperator (((m - 1 - i : ℕ) : ℝ) * h)
        (evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h))) := by
  intro u_num e Δ_stab Δ_rem
  let δ := fun i : ℕ ↦ Δ_stab i + Δ_rem i +
    (h ^ p) • evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h))
  have hrec : ∀ k : ℕ, e (k + 1) = S.realOperator h (e k) + δ k := fun k ↦ by
    dsimp only [e, δ, Δ_stab, Δ_rem, u_num]
    rw [ExpRKTableau.semigroupTrajectory_succ]
    abel
  have he0 : e 0 = 0 := by simp [e, u_num]
  have htel := semigroup_discrete_duhamel S hh e δ he0 hrec m
  rw [htel]
  have hsplit : ∀ i ∈ Finset.range m,
      S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (δ i) =
        S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (Δ_stab i) +
        S.realOperator (((m - 1 - i : ℕ) : ℝ) * h) (Δ_rem i) +
        (h ^ p) • S.realOperator (((m - 1 - i : ℕ) : ℝ) * h)
          (evalPhiWeight (T.psi p) S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h))) := fun i _ ↦ by
    dsimp only [δ]
    rw [map_add, map_add, map_smul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.smul_sum]

end StripStabilityAndGlobal

/-- **Theorem 3.1**: Global order-$p$ convergence (`2 ≤ p ≤ 5`, bound `(3.7)`) of explicit
exponential Runge–Kutta methods satisfying `SatisfiesThm31OrderConditions` for analytic
$C_0$-semigroups on compact time intervals `[t₀, T₁]`. -/
theorem theorem_3_1 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X} {s p : ℕ} (T : ExpRKTableau s)
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u p)
    (hT_sc : T.HasNonnegScales) (hT_unit : T.HasUnitNodes)
    (hT_ord : ExpRKTableau.SatisfiesThm31OrderConditions.{u} T p) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖T.semigroupTrajectory S g t₀ h (u t₀) n - u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ p := by
  let T₀ : ℝ := T₁ - t₀
  have hT₀ : 0 < T₀ := sub_pos.mpr (isMildSolutionOn_iff.mp hmild).1
  have hp2 : 2 ≤ p := hT_ord.1
  obtain ⟨ω, M_S, _, hb, _, _⟩ := exists_tableau_op_bound S T hT_sc hT_unit
  obtain ⟨C_smooth, hCsmooth, habel⟩ :=
    exists_abel_bound_of_isAnalyticSemigroup S hS ha hT₀
  obtain ⟨hweak, C_loc, hCloc, h_loc, hh_loc, hh_loc1, hloc_eq⟩ :=
    local_truncation_eq_add_rem hT_sc hT_unit hT_ord S hmild hs
  obtain ⟨r_stab, hr_stab, K_stab, hK_stab, h_stab, hh_stab, hh_stab1, hstab_eq⟩ :=
    semigroupStage_step_strip_stability hT_sc hT_unit S hmild hp2 hs
  have hM0 : 0 ≤ M_S := zero_le_one.trans hb.one_le
  let B_S : ℝ := M_S * Real.exp (max ω 0 * T₀)
  have hB_S_pos : 0 < B_S := by
    dsimp only [B_S]
    exact mul_pos (zero_lt_one.trans_le hb.one_le) (Real.exp_pos _)
  let w : PhiWeight := T.psi p
  have hw_sc : w.HasNonnegScales := T.hasNonnegScales_psi hT_sc p
  have hw0 : w.scalarZero = 0 := ExpRKTableau.weakCond_iff.mp hweak
  have hws_sc : w.shift.HasNonnegScales := PhiWeight.hasNonnegScales_shift hw_sc
  let B_w : ℝ := M_S * Real.exp (max ω 0 * w.maxScale) * w.coeffBound
  let B_ws : ℝ := M_S * Real.exp (max ω 0 * w.shift.maxScale) * w.shift.coeffBound
  have hBw_nn : 0 ≤ B_w := mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) w.coeffBound_nonneg
  have hBws_nn : 0 ≤ B_ws :=
    mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) w.shift.coeffBound_nonneg
  let A_tot : ℝ := B_w * hs.M_f + C_smooth * B_ws * (hs.M_f + T₀ * hs.M_f) + B_S * C_loc * T₀
  have hAtot_pos : 0 < A_tot := by
    have h1 : 0 ≤ B_w * hs.M_f := mul_nonneg hBw_nn hs.hM_f
    have h2 : 0 ≤ C_smooth * B_ws * (hs.M_f + T₀ * hs.M_f) := by
      have hm := hs.hM_f
      positivity
    have h3 : 0 < B_S * C_loc * T₀ := mul_pos (mul_pos hB_S_pos hCloc) hT₀
    dsimp only [A_tot]
    linarith
  let C_glob : ℝ := max 1 (A_tot * Real.exp (B_S * K_stab * T₀))
  have hCglob_pos : 0 < C_glob := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h₀ : ℝ := min h_loc (min h_stab (min 1 (r_stab / C_glob)))
  have hh₀_pos : 0 < h₀ :=
    lt_min hh_loc (lt_min hh_stab (lt_min zero_lt_one (div_pos hr_stab hCglob_pos)))
  refine ⟨C_glob, hCglob_pos, h₀, hh₀_pos, fun {h n} hh0 hhh hnT ↦ ?_⟩
  have hhh_loc : h ≤ h_loc := hhh.trans (min_le_left _ _)
  have hhh_stab : h ≤ h_stab := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh1 : h ≤ 1 := hhh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hh_r : h ≤ r_stab / C_glob := hhh.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hnT₀ : (n : ℝ) * h ≤ T₀ := by dsimp only [T₀]; linarith
  have hw_bd : ‖evalPhiWeight w S h‖ ≤ B_w := by
    refine (norm_evalPhiWeight_le w hw_sc S hb hh0.le).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) w.coeffBound_nonneg
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right w.maxScale_nonneg hh1) (le_max_right ω 0))
  have hws_bd : ‖evalPhiWeight w.shift S h‖ ≤ B_ws := by
    refine (norm_evalPhiWeight_le w.shift hws_sc S hb hh0.le).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) w.shift.coeffBound_nonneg
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right w.shift.maxScale_nonneg hh1) (le_max_right ω 0))
  have hS_bd : ∀ {t : ℝ}, 0 ≤ t → t ≤ T₀ → ‖S.realOperator t‖ ≤ B_S := fun ht0 htT₀ ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le ht0 htT₀
  have hhp_le_h : h ^ p ≤ h := by
    calc h ^ p ≤ h ^ 1 := pow_le_pow_of_le_one hh0.le hh1 (by omega)
      _ = h := pow_one h
  let u_num : ℕ → X := T.semigroupTrajectory S g t₀ h (u t₀)
  let e : ℕ → X := fun k ↦ u_num k - u (t₀ + (k : ℝ) * h)
  have hmain : ∀ m : ℕ, m ≤ n → ‖e m‖ ≤ C_glob * h ^ p := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_n
      have hu_gronwall : ∀ k ≤ m,
          ‖e k‖ ≤ A_tot * h ^ p + (B_S * K_stab) * h * ∑ i ∈ Finset.range k, ‖e i‖ := by
        intro k hk_m
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [e, u_num, ExpRKTableau.semigroupTrajectory_zero, Nat.cast_zero, zero_mul,
            add_zero, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
          positivity
        · have hk_n : k ≤ n := hk_m.trans hm_n
          have hkT₀ : (k : ℝ) * h ≤ T₀ :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_n) hh0.le).trans hnT₀
          have hrec := global_error_recursion T S hs hh0.le k
          dsimp only at hrec
          change e k = _ at hrec
          rw [hrec]
          have hstab_sum : ‖∑ i ∈ Finset.range k, S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
              (T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u_num i) -
                T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) -
                S.realOperator h (e i))‖ ≤
              (B_S * K_stab) * h * ∑ i ∈ Finset.range k, ‖e i‖ := by
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ i ∈ Finset.range k,
                ‖S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
                  (T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u_num i) -
                    T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) -
                    S.realOperator h (e i))‖ ≤
                  (B_S * K_stab) * h * ‖e i‖ := fun i hi ↦ by
              rw [Finset.mem_range] at hi
              have hi_m : i < m := hi.trans_le hk_m
              have hi_n : i ≤ n := hi_m.le.trans hm_n
              have hei_r : ‖e i‖ ≤ r_stab := by
                have h1 : ‖e i‖ ≤ C_glob * h ^ p := ih i hi_m hi_n
                have h2 : C_glob * h ^ p ≤ C_glob * h :=
                  mul_le_mul_of_nonneg_left hhp_le_h hCglob_pos.le
                have h3 : C_glob * h ≤ C_glob * (r_stab / C_glob) :=
                  mul_le_mul_of_nonneg_left hh_r hCglob_pos.le
                exact (h1.trans h2).trans (h3.trans_eq (mul_div_cancel₀ _ hCglob_pos.ne'))
              have hti0 : t₀ ≤ t₀ + (i : ℝ) * h := le_add_of_nonneg_right (by positivity)
              have hti1 : t₀ + (i : ℝ) * h + h ≤ T₁ := by
                have hle : ((i + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh0.le
                push_cast at hle
                linarith
              have hS_i : ‖S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)‖ ≤ B_S :=
                hS_bd (by positivity) ((mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (by omega : k - 1 - i ≤ k)) hh0.le).trans hkT₀)
              have hst_i := hstab_eq (tₙ := t₀ + (i : ℝ) * h) (h := h) (v := u_num i)
                hti0 hh0 hhh_stab hti1 hei_r
              exact ((le_opNorm _ _).trans (mul_le_mul hS_i hst_i (norm_nonneg _)
                hB_S_pos.le)).trans_eq (by ring)
            exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum])
          have hrem_sum : ‖∑ i ∈ Finset.range k, S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
              (T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) -
                u (t₀ + ((i + 1 : ℕ) : ℝ) * h) -
                (h ^ p) • evalPhiWeight w S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h)))‖ ≤
              (B_S * C_loc * T₀) * h ^ p := by
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ i ∈ Finset.range k,
                ‖S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
                  (T.semigroupStep S g (t₀ + (i : ℝ) * h) h (u (t₀ + (i : ℝ) * h)) -
                    u (t₀ + ((i + 1 : ℕ) : ℝ) * h) -
                    (h ^ p) • evalPhiWeight w S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h)))‖ ≤
                  B_S * (C_loc * h ^ (p + 1)) := fun i hi ↦ by
              rw [Finset.mem_range] at hi
              have hti0 : t₀ ≤ t₀ + (i : ℝ) * h := le_add_of_nonneg_right (by positivity)
              have hti1 : t₀ + (i : ℝ) * h + h ≤ T₁ := by
                have hle : ((i + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh0.le
                push_cast at hle
                linarith
              have hS_i : ‖S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)‖ ≤ B_S :=
                hS_bd (by positivity) ((mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (by omega : k - 1 - i ≤ k)) hh0.le).trans hkT₀)
              have hloc_i := hloc_eq (t₀ + (i : ℝ) * h) h hti0 hh0 hhh_loc hti1
              rw [show t₀ + (i : ℝ) * h + h = t₀ + ((i + 1 : ℕ) : ℝ) * h by push_cast; ring]
                at hloc_i
              exact (le_opNorm _ _).trans (mul_le_mul hS_i hloc_i (norm_nonneg _) hB_S_pos.le)
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
            calc (k : ℝ) * (B_S * (C_loc * (h * h ^ p)))
                = B_S * C_loc * ((k : ℝ) * h) * h ^ p := by ring
              _ ≤ B_S * C_loc * T₀ * h ^ p := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkT₀ (mul_nonneg hB_S_pos.le hCloc.le))
                    (by positivity)
          have habel_sum : ‖(h ^ p) • ∑ i ∈ Finset.range k,
              S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
                (evalPhiWeight w S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h)))‖ ≤
              (B_w * hs.M_f + C_smooth * B_ws * (hs.M_f + T₀ * hs.M_f)) * h ^ p := by
            let y : ℕ → X := fun m' ↦ hs.f_deriv (p - 1) (t₀ + (m' : ℝ) * h)
            have hy₀ : ∀ m' < k, ‖y m'‖ ≤ hs.M_f := fun m' hm' ↦ by
              have hmem : t₀ + (m' : ℝ) * h ∈ Set.Icc t₀ T₁ := by
                refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
                have hle : (m' : ℝ) * h ≤ (k : ℝ) * h :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm'.le) hh0.le
                dsimp only [T₀] at hkT₀
                linarith
              exact hs.hf_bound (p - 1) (by omega) _ hmem
            have hy₁ : ∀ m', m' + 1 < k - 1 → ‖y (m' + 1) - y m'‖ ≤ hs.M_f * h := by
              intro m' hm'
              let a' : ℝ := t₀ + (m' : ℝ) * h
              let b' : ℝ := t₀ + ((m' + 1 : ℕ) : ℝ) * h
              have hab : a' ≤ b' := by
                dsimp only [a', b']
                push_cast
                linarith [hh0]
              have hsub : Set.Icc a' b' ⊆ Set.Icc t₀ T₁ := fun τ hτ ↦ by
                refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) hτ.1, ?_⟩
                have hle : ((m' + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh0.le
                dsimp only [b', T₀] at hτ hkT₀ ⊢
                linarith [hτ.2, hle, hkT₀]
              have hmvt := (convex_Icc a' b').norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := hs.f_deriv (p - 1)) (f' := hs.f_deriv p)
                (fun τ hτ ↦ by
                  have hd := (hs.hf_deriv (p - 1) (by omega) τ (hsub hτ)).hasDerivWithinAt
                    (s := Set.Icc a' b')
                  rwa [show p - 1 + 1 = p by omega] at hd)
                (fun τ hτ ↦ hs.hf_bound p le_rfl τ (hsub hτ))
                (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
              have hdist : ‖b' - a'‖ = h := by
                dsimp only [a', b']
                push_cast
                rw [show t₀ + ((m' : ℝ) + 1) * h - (t₀ + (m' : ℝ) * h) = h by ring,
                  Real.norm_of_nonneg hh0.le]
              simpa only [y, a', b', hdist] using hmvt
            have habel_k := habel w hw_sc hw0 hh0 hk_pos hkT₀ hs.hM_f hy₀ hy₁
            have hrefl : (∑ i ∈ Finset.range k, S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
                  (evalPhiWeight w S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h)))) =
                ∑ j ∈ Finset.range k, S.realOperator ((j : ℝ) * h)
                  (evalPhiWeight w S h (y (k - 1 - j))) := by
              rw [← Finset.sum_range_reflect (fun j ↦ S.realOperator ((j : ℝ) * h)
                (evalPhiWeight w S h (y (k - 1 - j)))) k]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              dsimp only [y]
              rw [show k - 1 - (k - 1 - i) = i by omega]
            have habel_bd : ‖∑ i ∈ Finset.range k, S.realOperator (((k - 1 - i : ℕ) : ℝ) * h)
                (evalPhiWeight w S h (hs.f_deriv (p - 1) (t₀ + (i : ℝ) * h)))‖ ≤
                B_w * hs.M_f + C_smooth * B_ws * (hs.M_f + T₀ * hs.M_f) := by
              rw [hrefl]
              refine habel_k.trans (add_le_add (mul_le_mul_of_nonneg_right hw_bd hs.hM_f) ?_)
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hws_bd hCsmooth.le) ?_
              have hm := hs.hM_f
              positivity
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh0.le p)]
            exact (mul_le_mul_of_nonneg_left habel_bd (pow_nonneg hh0.le p)).trans_eq (by ring)
          refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
          refine (add_le_add (add_le_add hstab_sum hrem_sum) habel_sum).trans_eq ?_
          dsimp only [A_tot]
          ring
      have hgr := _root_.discrete_gronwall_time_mesh (u := fun k ↦ ‖e k‖)
        (A := A_tot * h ^ p) (c := B_S * K_stab) (k := h) (j := m) (J := n)
        (mul_nonneg hAtot_pos.le (pow_nonneg hh0.le p))
        (mul_nonneg hB_S_pos.le hK_stab.le) hh0.le hm_n hu_gronwall
      refine hgr.trans ?_
      have hexp : Real.exp ((B_S * K_stab) * ((n : ℝ) * h)) ≤ Real.exp (B_S * K_stab * T₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT₀
          (mul_nonneg hB_S_pos.le hK_stab.le))
      calc (A_tot * h ^ p) * Real.exp ((B_S * K_stab) * ((n : ℝ) * h))
          ≤ (A_tot * h ^ p) * Real.exp (B_S * K_stab * T₀) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (A_tot * Real.exp (B_S * K_stab * T₀)) * h ^ p := by ring
        _ ≤ C_glob * h ^ p :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact hmain n le_rfl

/-! ### Unit-Node Lemmas and Concrete Method Convergence Corollaries -/

section ConcreteConvergence

/-- Unit-node admissibility `0 ≤ cᵢ ≤ 1` for `expRK2s2Tableau c₂`. -/
theorem expRK2s2Tableau_hasUnitNodes {c₂ : ℝ} (hc₀ : 0 ≤ c₂) (hc₁ : c₂ ≤ 1) :
    (expRK2s2Tableau c₂).HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]
  intro i
  fin_cases i
  · simp
  · simpa using ⟨hc₀, hc₁⟩

/-- Unit-node admissibility `0 ≤ cᵢ ≤ 1` for repaired `expRK3s3Tableau c₂`. -/
theorem expRK3s3Tableau_hasUnitNodes {c₂ : ℝ} (hc₀ : 0 ≤ c₂) (hc₁ : c₂ ≤ 1) :
    (expRK3s3Tableau c₂).HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]
  intro i
  fin_cases i
  · simp
  · simpa using ⟨hc₀, hc₁⟩
  · simp; norm_num

/-- Unit-node admissibility `0 ≤ cᵢ ≤ 1` for `expRK4s6Tableau`. -/
theorem expRK4s6Tableau_hasUnitNodes {c₂ c₃ c₄ c₅ c₆ : ℝ}
    (hc₂₀ : 0 ≤ c₂) (hc₂₁ : c₂ ≤ 1) (hc₃₀ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ 1)
    (hc₄₀ : 0 ≤ c₄) (hc₄₁ : c₄ ≤ 1) (hc₅₀ : 0 ≤ c₅) (hc₅₁ : c₅ ≤ 1)
    (hc₆₀ : 0 ≤ c₆) (hc₆₁ : c₆ ≤ 1) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]
  intro i
  fin_cases i <;> simp <;> constructor <;> linarith

/-- Unit-node admissibility `0 ≤ cᵢ ≤ 1` for repaired `expRK5s10Tableau`. -/
theorem expRK5s10Tableau_hasUnitNodes {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₂₀ : 0 ≤ c₂) (hc₂₁ : c₂ ≤ 1) (hc₃₀ : 0 ≤ c₃) (hc₃₁ : c₃ ≤ 1)
    (hc₄₀ : 0 ≤ c₄) (hc₄₁ : c₄ ≤ 1) (hc₅₀ : 0 ≤ c₅) (hc₅₁ : c₅ ≤ 1)
    (hc₆₀ : 0 ≤ c₆) (hc₆₁ : c₆ ≤ 1) (hc₇₀ : 0 ≤ c₇) (hc₇₁ : c₇ ≤ 1)
    (hc₈₀ : 0 ≤ c₈) (hc₈₁ : c₈ ≤ 1) (hc₉₀ : 0 ≤ c₉) (hc₉₁ : c₉ ≤ 1)
    (hc₁₀₀ : 0 ≤ c₁₀) (hc₁₀₁ : c₁₀ ≤ 1) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]
  intro i
  fin_cases i <;> simp <;> constructor <;> linarith

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Order-$2$ global convergence of `expRK2s2Tableau c₂` for `0 < c₂ ≤ 1`. -/
theorem expRK2s2Tableau_converges_order2
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 2)
    {c₂ : ℝ} (hc₀ : 0 < c₂) (hc₁ : c₂ ≤ 1) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖(expRK2s2Tableau c₂).semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 2 :=
  theorem_3_1 S hS ha (expRK2s2Tableau c₂) hmild hs (expRK2s2Tableau_hasNonnegScales c₂)
    (expRK2s2Tableau_hasUnitNodes hc₀.le hc₁) (expRK2s2Tableau_satisfiesThm31.{u} hc₀.ne')

/-- Order-$3$ global convergence of repaired `expRK3s3Tableau c₂` for `0 < c₂ ≤ 1`. -/
theorem expRK3s3Tableau_converges_order3
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 3)
    {c₂ : ℝ} (hc₀ : 0 < c₂) (hc₁ : c₂ ≤ 1) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖(expRK3s3Tableau c₂).semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 3 :=
  theorem_3_1 S hS ha (expRK3s3Tableau c₂) hmild hs (expRK3s3Tableau_hasNonnegScales c₂)
    (expRK3s3Tableau_hasUnitNodes hc₀.le hc₁) (expRK3s3Tableau_satisfiesThm31.{u} hc₀.ne')

/-- Order-$4$ global convergence of the parametric parallel-stage family `expRK4s6Tableau`
(Section 4.1). -/
theorem expRK4s6Tableau_converges_order4
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 4)
    {c₂ c₃ c₄ c₅ c₆ : ℝ}
    (hc₂₀ : 0 < c₂) (hc₂₁ : c₂ ≤ 1) (hc₃₀ : 0 < c₃) (hc₃₁ : c₃ ≤ 1)
    (hc₄₀ : 0 < c₄) (hc₄₁ : c₄ ≤ 1) (hc₃₄ : c₃ ≠ c₄)
    (hc₅₀ : 0 < c₅) (hc₅₁ : c₅ ≤ 1) (hc₆₀ : 0 < c₆) (hc₆₁ : c₆ ≤ 1)
    (hc₅₆ : c₅ ≠ c₆) (hden : 6 * c₆ - 4 ≠ 0) (h410 : c₅ = (4 * c₆ - 3) / (6 * c₆ - 4)) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖(expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 4 :=
  theorem_3_1 S hS ha (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆) hmild hs
    (expRK4s6Tableau_hasNonnegScales hc₃₀.le hc₄₀.le hc₅₀.le hc₆₀.le)
    (expRK4s6Tableau_hasUnitNodes hc₂₀.le hc₂₁ hc₃₀.le hc₃₁ hc₄₀.le hc₄₁
      hc₅₀.le hc₅₁ hc₆₀.le hc₆₁)
    (expRK4s6Tableau_satisfiesThm31.{u} hc₂₀.ne' hc₃₀.ne' hc₄₀.ne' hc₃₄ hc₅₀.ne' hc₆₀.ne'
      hc₅₆ hden h410)

/-- Order-$4$ global convergence of `expRK4s6Concrete`. -/
theorem expRK4s6Concrete_converges_order4
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 4) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖expRK4s6Concrete.semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 4 :=
  theorem_3_1 S hS ha expRK4s6Concrete hmild hs expRK4s6Concrete_hasNonnegScales
    expRK4s6Concrete_hasUnitNodes expRK4s6Concrete_satisfiesThm31.{u}

/-- Order-$5$ global convergence of the repaired parametric parallel-stage family
`expRK5s10Tableau` (Section 4.2). -/
theorem expRK5s10Tableau_converges_order5
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 5)
    {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₂₀ : 0 < c₂) (hc₂₁ : c₂ ≤ 1) (hc₃₀ : 0 < c₃) (hc₃₁ : c₃ ≤ 1)
    (hc₄₀ : 0 < c₄) (hc₄₁ : c₄ ≤ 1) (hc₃₄ : c₃ ≠ c₄)
    (hc₅₀ : 0 < c₅) (hc₅₁ : c₅ ≤ 1) (hc₆₀ : 0 < c₆) (hc₆₁ : c₆ ≤ 1)
    (hc₇₀ : 0 < c₇) (hc₇₁ : c₇ ≤ 1) (hc₅₆ : c₅ ≠ c₆) (hc₅₇ : c₅ ≠ c₇) (hc₆₇ : c₆ ≠ c₇)
    (hc₈₀ : 0 < c₈) (hc₈₁ : c₈ ≤ 1) (hc₉₀ : 0 < c₉) (hc₉₁ : c₉ ≤ 1)
    (hc₁₀₀ : 0 < c₁₀) (hc₁₀₁ : c₁₀ ≤ 1) (hc₈₉ : c₈ ≠ c₉) (hc₈₁₀ : c₈ ≠ c₁₀)
    (hc₉₁₀ : c₉ ≠ c₁₀)
    (h412 : (c₈ + c₉ + c₁₀) / 4 - (c₈ * c₉ + c₈ * c₁₀ + c₉ * c₁₀) / 3 +
      (c₈ * c₉ * c₁₀) / 2 = 1 / 5) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖(expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 5 :=
  theorem_3_1 S hS ha (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀) hmild hs
    (expRK5s10Tableau_hasNonnegScales hc₃₀.le hc₄₀.le hc₅₀.le hc₆₀.le
      hc₇₀.le hc₈₀.le hc₉₀.le hc₁₀₀.le)
    (expRK5s10Tableau_hasUnitNodes hc₂₀.le hc₂₁ hc₃₀.le hc₃₁ hc₄₀.le hc₄₁
      hc₅₀.le hc₅₁ hc₆₀.le hc₆₁ hc₇₀.le hc₇₁ hc₈₀.le hc₈₁ hc₉₀.le hc₉₁
      hc₁₀₀.le hc₁₀₁)
    (expRK5s10Tableau_satisfiesThm31.{u} hc₂₀.ne' hc₃₀.ne' hc₄₀.ne' hc₃₄ hc₅₀.ne' hc₆₀.ne'
      hc₇₀.ne' hc₅₆ hc₅₇ hc₆₇ hc₈₀.ne' hc₉₀.ne' hc₁₀₀.ne' hc₈₉ hc₈₁₀ hc₉₁₀ h412)

/-- Order-$5$ global convergence of `expRK5s10Concrete`. -/
theorem expRK5s10Concrete_converges_order5
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (ha : S.IsAnalyticSemigroup hS)
    {g : ℝ → X → X} {t₀ T₁ : ℝ} {u : ℝ → X}
    (hmild : IsMildSolutionOn S g t₀ T₁ u) (hs : StripSmoothness g t₀ T₁ u 5) :
    ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
      ‖expRK5s10Concrete.semigroupTrajectory S g t₀ h (u t₀) n -
        u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 5 :=
  theorem_3_1 S hS ha expRK5s10Concrete hmild hs expRK5s10Concrete_hasNonnegScales
    expRK5s10Concrete_hasUnitNodes expRK5s10Concrete_satisfiesThm31.{u}

end ConcreteConvergence

/-! ### Non-Vacuity Witness on an Unbounded-Growth Analytic Semigroup -/

section NonVacuity

private theorem expGrowthSemigroup_realOperator_complex (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    (StronglyContinuousSemigroup.expGrowthSemigroup ℂ).realOperator t z =
      ((Real.exp t : ℝ) : ℂ) * z := by
  have hgen : (StronglyContinuousSemigroup.expGrowthSemigroup ℂ).generator =
      ((ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).toPMap ⊤ := by
    rw [← StronglyContinuousSemigroup.complexGenerator_restrictScalars
      (StronglyContinuousSemigroup.expGrowthSemigroup ℂ)
      (StronglyContinuousSemigroup.isComplexLinear_expGrowthSemigroup ℂ),
      StronglyContinuousSemigroup.complexGenerator_expGrowthSemigroup ℂ]
    refine LinearPMap.ext (by ext x; simp) fun x _ _ ↦ ?_
    simp [LinearPMap.restrictScalars_apply]
  have hS_eq : StronglyContinuousSemigroup.expGrowthSemigroup ℂ =
      StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℂ) :=
    StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq _ hgen
  rw [hS_eq, StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht z]
  have hexp : NormedSpace.exp (t • ContinuousLinearMap.id ℝ ℂ) =
      Real.exp t • ContinuousLinearMap.id ℝ ℂ := by
    have halg : ∀ r : ℝ, r • ContinuousLinearMap.id ℝ ℂ = algebraMap ℝ (ℂ →L[ℝ] ℂ) r :=
      fun r ↦ (Algebra.algebraMap_eq_smul_one r).symm
    rw [halg t, ← NormedSpace.map_exp (algebraMap ℝ (ℂ →L[ℝ] ℂ)) (continuous_algebraMap ℝ _),
      ← Real.exp_eq_exp_ℝ, ← halg (Real.exp t)]
  rw [hexp, smul_apply, id_apply, Complex.real_smul]

/-- Joint non-vacuity witness for `theorem_3_1` at `p = 5`: instantiated on `X = ℂ` with the
unbounded-growth analytic semigroup `S = expGrowthSemigroup ℂ` (explicitly satisfying
`¬ S.IsBoundedAnalyticSemigroup`), nonlinear right-hand side `g(t, z) = z^2 + (e^{2t} - e^{4t})`,
exact solution `u(t) = e^{2t}`, and `expRK5s10Concrete` on `[0, 1]`. -/
theorem theorem_3_1_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
      S.IsAnalyticSemigroup hS ∧ ¬ S.IsBoundedAnalyticSemigroup hS ∧
      ∃ (g : ℝ → X → X) (t₀ T₁ : ℝ) (u : ℝ → X) (_ : StripSmoothness g t₀ T₁ u 5),
        IsMildSolutionOn S g t₀ T₁ u ∧
        expRK5s10Concrete.HasNonnegScales ∧
        expRK5s10Concrete.HasUnitNodes ∧
        ExpRKTableau.SatisfiesThm31OrderConditions.{0} expRK5s10Concrete 5 ∧
        ∃ C > 0, ∃ h₀ > 0, ∀ {h : ℝ} {n : ℕ}, 0 < h → h ≤ h₀ → t₀ + (n : ℝ) * h ≤ T₁ →
          ‖expRK5s10Concrete.semigroupTrajectory S g t₀ h (u t₀) n -
            u (t₀ + (n : ℝ) * h)‖ ≤ C * h ^ 5 := by
  let S := StronglyContinuousSemigroup.expGrowthSemigroup ℂ
  let hS := StronglyContinuousSemigroup.isComplexLinear_expGrowthSemigroup ℂ
  let ha := StronglyContinuousSemigroup.isAnalyticSemigroup_expGrowthSemigroup ℂ
  have hnot_ba : ¬ S.IsBoundedAnalyticSemigroup hS :=
    StronglyContinuousSemigroup.not_isBoundedAnalyticSemigroup_expGrowthSemigroup ℂ
  let u : ℝ → ℂ := fun t ↦ ((Real.exp (2 * t) : ℝ) : ℂ)
  let g : ℝ → ℂ → ℂ := fun t z ↦ z ^ 2 + ((Real.exp (2 * t) - Real.exp (4 * t) : ℝ) : ℂ)
  have hgu : ∀ t : ℝ, g t (u t) = ((Real.exp (2 * t) : ℝ) : ℂ) := fun t ↦ by
    dsimp only [g, u]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    rw [sq, ← Real.exp_add]
    ring_nf
  have hmild : IsMildSolutionOn S g 0 1 u := by
    rw [isMildSolutionOn_iff]
    refine ⟨zero_lt_one, ?_⟩
    refine StronglyContinuousSemigroup.isMildSolution_of_continuousOn S (by norm_num) ?_ ?_ ?_
    · refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.add continuous_id)))).continuousOn
    · have hfun : (fun s : ℝ ↦ g (0 + s) (u (0 + s))) = fun s ↦ ((Real.exp (2 * s) : ℝ) : ℂ) := by
        ext s; rw [zero_add, hgu]
      rw [hfun]
      exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · intro t ht
      rw [sub_zero] at ht
      have h0 : u 0 = 1 := by simp [u]
      rw [zero_add, h0, expGrowthSemigroup_realOperator_complex t ht.1 1, mul_one]
      have hcongr : Set.EqOn (fun s : ℝ ↦ S.realOperator (t - s) (g (0 + s) (u (0 + s))))
          (fun s : ℝ ↦ ((Real.exp t * Real.exp s : ℝ) : ℂ)) (Set.uIcc 0 t) := by
        intro s hs
        dsimp only
        rw [Set.uIcc_of_le ht.1] at hs
        rw [zero_add, hgu s, expGrowthSemigroup_realOperator_complex (t - s) (sub_nonneg.mpr hs.2)]
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, ← Complex.ofReal_add]
      dsimp only [u]
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
  let hs : StripSmoothness g 0 1 u 5 :=
    { R := 1
      hR := zero_lt_one
      M_f := 32 * Real.exp 2
      M₁ := 2 * (Real.exp 2 + 1)
      M₂ := 2
      M₃ := 0
      M₂t := 0
      M_G := 16 * Real.exp 2
      hM_f := by positivity
      hM₁ := by positivity
      hM₂ := by norm_num
      hM₃ := le_rfl
      hM₂t := le_rfl
      hM_G := by positivity
      f_deriv := fun k t ↦ (((2 : ℝ) ^ k * Real.exp (2 * t) : ℝ) : ℂ)
      hf0 := fun t _ ↦ by simpa [pow_zero, one_mul] using (hgu t).symm
      hf_deriv := fun k _ t _ ↦ by
        have hr : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ k * Real.exp (2 * s))
            ((2 : ℝ) ^ (k + 1) * Real.exp (2 * t)) t := by
          have h2 := (Real.hasDerivAt_exp (2 * t)).comp t
            (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
          exact (h2.const_mul ((2 : ℝ) ^ k)).congr_deriv (by rw [pow_succ']; ring)
        simpa [Function.comp_def, Complex.real_smul] using Complex.ofRealCLM.hasDerivAt.scomp t hr
      hf_cont := (Complex.continuous_ofReal.comp
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
      hf_bound := fun k hk t ht ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hpow : (2 : ℝ) ^ k ≤ 32 := by
          have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 5 :=
            pow_le_pow_right₀ (by norm_num) hk
          linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
        have hexp : Real.exp (2 * t) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      D₁ := fun _ w ↦ (2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ w
      D₂ := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ
      hg_fderiv := fun t _ w _ ↦ by
        have hcd : HasDerivAt (fun z : ℂ ↦ z ^ 2 + ((Real.exp (2 * t) - Real.exp (4 * t) : ℝ) : ℂ))
            (2 * w) w := by
          simpa using (hasDerivAt_pow 2 w).add_const
            ((Real.exp (2 * t) - Real.exp (4 * t) : ℝ) : ℂ)
        have hrf := hcd.hasFDerivAt.restrictScalars ℝ
        refine hrf.congr_fderiv ?_
        ext z
        simp [Complex.real_smul]
        ring
      hD₁_bound := fun t ht w hw ↦ by
        have hmul : ‖(2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ w‖ ≤ 2 * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          have hmw : ‖ContinuousLinearMap.mul ℝ ℂ w‖ ≤ ‖w‖ :=
            ((ContinuousLinearMap.mul ℝ ℂ).le_opNorm w).trans
              ((mul_le_mul_of_nonneg_right
                (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℂ))
                (norm_nonneg w)).trans_eq (one_mul _))
          exact mul_le_mul_of_nonneg_left hmw (by norm_num)
        have hw_bd : ‖w‖ ≤ Real.exp 2 + 1 := by
          have hu_bd : ‖u t‖ ≤ Real.exp 2 := by
            dsimp only [u]
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (by linarith [ht.2])
          have htri : ‖w‖ ≤ ‖u t‖ + ‖w - u t‖ := by
            simpa [sub_add_cancel] using norm_add_le (w - u t) (u t) |>.trans_eq (add_comm _ _)
          linarith
        exact hmul.trans (mul_le_mul_of_nonneg_left hw_bd (by norm_num))
      hD₁_fderiv := fun _ _ w _ ↦ ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt
      hD₂_bound := fun _ _ _ _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℂ))
          (by norm_num)).trans_eq (mul_one 2)
      hD₂_lip := fun _ _ _ _ ↦ by simp
      hD₂_time := fun _ _ _ _ ↦ by simp
      G₁_deriv := fun k t ↦
        ((2 : ℝ) ^ (k + 1) * Real.exp (2 * t)) • ContinuousLinearMap.id ℝ ℂ
      hG0 := fun t _ ↦ by
        ext z
        simp only [smul_apply, id_apply, Complex.real_smul, mul_apply']
        dsimp only [u]
        push_cast
        ring
      hG_deriv := fun j _ t _ ↦ by
        have hr : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (j + 1) * Real.exp (2 * s))
            ((2 : ℝ) ^ (j + 2) * Real.exp (2 * t)) t := by
          have h2 := (Real.hasDerivAt_exp (2 * t)).comp t
            (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
          exact (h2.const_mul ((2 : ℝ) ^ (j + 1))).congr_deriv
            (by rw [pow_succ' _ (j + 1)]; ring)
        simpa [show j + 1 + 1 = j + 2 by omega] using hr.smul_const (ContinuousLinearMap.id ℝ ℂ)
      hG_cont := (Continuous.smul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        continuous_const).continuousOn
      hG_bound := fun k hk t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpow : (2 : ℝ) ^ (k + 1) ≤ 16 := by
          have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
        have hexp : Real.exp (2 * t) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        have hid : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        calc (2 : ℝ) ^ (k + 1) * Real.exp (2 * t) * ‖ContinuousLinearMap.id ℝ ℂ‖
            ≤ (2 : ℝ) ^ (k + 1) * Real.exp (2 * t) * 1 :=
              mul_le_mul_of_nonneg_left hid (by positivity)
          _ ≤ 16 * Real.exp 2 := by
              rw [mul_one]
              exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity) }
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, S, hS, ha, hnot_ba,
    g, 0, 1, u, hs, hmild, expRK5s10Concrete_hasNonnegScales, expRK5s10Concrete_hasUnitNodes,
    expRK5s10Concrete_satisfiesThm31.{0},
    expRK5s10Concrete_converges_order5 S hS ha hmild hs⟩

end NonVacuity

end Papers.arxiv_2009_12714
