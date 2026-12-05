/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2012_07705.ControlledTrajectory
public import «Papers».arxiv_2012_07705.ViscosityComparison

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Horizon Optimal Stopping: Continuity, Dynamic Programming, and HJB Existence

Optimal-stopping cost, value function, regularity, dynamic programming principle, and viscosity
solution existence (`arXiv:2012.07705`, Section 2.3):
1. **Optimal-stopping cost, value function, and first hitting time**: `stoppingCost`,
   `stoppingValue`, basic nonnegativity/upper-bound/terminal API, and `optimalStoppingTime`.
2. **Continuity and boundedness (`Proposition 1`)**: `isBoundedUniformContinuousOn_stoppingValue`.
3. **Dynamic programming principle (`Proposition 2`)**: `stoppingValue_le_obstacle`,
   `stoppingValue_le_integral_add_stoppingValue`, and
   `exists_pos_forall_stoppingValue_eq_sInf`.
4. **Viscosity solution existence (`Theorem 2.1`)**: `isStoppingHJViscositySolution_stoppingValue`.

## Main declarations

* `stoppingCost`, `stoppingValue`, `stoppingCost_nonneg`, `stoppingCost_le_bound`,
  `bddBelow_stoppingCost`, `nonempty_stoppingCost`, `stoppingValue_nonneg`,
  `stoppingValue_le_stoppingCost`, `stoppingValue_le_obstacle`, `stoppingValue_terminal`.
* `optimalStoppingTime`, `optimalStoppingTime_mem_Icc`, `eq_obstacle_at_optimalStoppingTime`.
* `isBoundedUniformContinuousOn_stoppingValue`.
* `stoppingValue_le_integral_add_stoppingValue`, `exists_pos_forall_stoppingValue_eq_sInf`.
* `isStoppingHJViscositySolution_stoppingValue`.

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2.3):
* Cost `J(x, t, \alpha, \tau)` and value function `V(x, t)` (`\eqref{funzionevaloretime}`,
  lines 336–351): `stoppingCost`, `stoppingValue`.
* Proposition 1 (`\label{contofv}`, lines 354–382): `isBoundedUniformContinuousOn_stoppingValue`.
* Proposition 2 (`\label{dynproggen}`, lines 385–483): `stoppingValue_le_obstacle`,
  `stoppingValue_le_integral_add_stoppingValue`, `exists_pos_forall_stoppingValue_eq_sInf`.
* Theorem 2.1 (`\label{pbl1}`, lines 490–587): `isStoppingHJViscositySolution_stoppingValue`.
* First hitting time `\tau^*_{(x, t)}(\alpha)` (`\eqref{star}`, lines 940–946):
  `optimalStoppingTime`, `optimalStoppingTime_mem_Icc`, `eq_obstacle_at_optimalStoppingTime`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Optimal-Stopping Cost, Value Function, and First Hitting Time -/

/-- Discounted finite-horizon optimal-stopping cost $J(x, t, \alpha, \tau)$
(`\eqref{funzionevaloretime}`). -/
noncomputable def stoppingCost {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T «λ» : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) (τ : ℝ) : ℝ :=
  (∫ s in t..τ, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
    Real.exp (-«λ» * (τ - t)) * ψ (trajectory f T x t α τ) τ

/-- Optimal-stopping value function
$V(x, t) = \inf_{(\alpha \in \mathcal{A},\, \tau \in [t, T])} J(x, t, \alpha, \tau)$. -/
noncomputable def stoppingValue {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T «λ» : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
    v = stoppingCost f ℓ ψ T «λ» x t α τ}

/-- Definitional unfolding of `stoppingCost`. -/
theorem stoppingCost_def {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T «λ» : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    stoppingCost f ℓ ψ T «λ» x t α τ =
      (∫ s in t..τ, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
        Real.exp (-«λ» * (τ - t)) * ψ (trajectory f T x t α τ) τ := by rw [stoppingCost]

/-- Definitional unfolding of `stoppingValue`. -/
theorem stoppingValue_def {d m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T «λ» : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    stoppingValue A f ℓ ψ T «λ» x t =
      sInf {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
        v = stoppingCost f ℓ ψ T «λ» x t α τ} := by rw [stoppingValue]

section BasicAPI

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
  {ℓ : Euc d → Euc m → ℝ → ℝ} {ψ : Euc d → ℝ → ℝ} {T «λ» t t₁ τ : ℝ}
  {x : Euc d} {α : ℝ → Euc m}

private lemma exists_nonneg_bound_of_isBounded {α' : Type*} {S : Set α'} {g : α' → ℝ}
    (hg : Bornology.IsBounded (g '' S)) : ∃ K ≥ 0, ∀ z ∈ S, |g z| ≤ K := by
  obtain ⟨R, hR⟩ := hg.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
  have hm := hR (Set.mem_image_of_mem g hz)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left R 0)

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact h a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
        abs_of_nonneg (sub_nonneg.mpr hba)]; exact h b a hb hba
  intro u v hu huv
  have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hfac]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
    (by linarith [Real.add_one_le_exp (-(v - u))])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one).trans_eq (one_mul _)

private lemma one_sub_exp_neg_le {a : ℝ} (ha : 0 ≤ a) : 1 - Real.exp (-a) ≤ a := by
  have habs := abs_exp_neg_sub_exp_neg_le le_rfl ha
  rwa [neg_zero, Real.exp_zero, zero_sub, abs_neg, abs_of_nonneg ha,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))] at habs

private lemma exp_mul_sub_le {a u v δ : ℝ} (ha : 0 ≤ a) (huv : u - v ≤ δ) (hδ : 0 ≤ δ) :
    Real.exp (-a) * (u - v) ≤ δ := by
  rcases le_or_gt (u - v) 0 with hle0 | hgt0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hle0).trans hδ
  · exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) huv hgt0.le zero_le_one).trans_eq
      (one_mul _)

/-- Discounted running cost along an admissible trajectory is integrable on `[t, T]`. -/
theorem integrableOn_discounted_cost (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hα : α ∈ admissibleControls A) :
    IntegrableOn (fun s ↦ Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s)
      (Set.Icc t T) := by
  let y := trajectory f T x t α
  have hy_cont := continuousOn_trajectory (x := x) hf_cont hf_bdd hf_lip ht0 htT hα
  let yMap : C(Set.Icc t T, Euc d) :=
    ⟨Set.domRestrict (Set.Icc t T) y, continuousOn_iff_continuous_domRestrict.mp hy_cont⟩
  have hℓ_sub_cont : Continuous (fun q : Euc d × A × ℝ ↦ ℓ q.1 q.2.1 (max t (min q.2.2 T))) :=
    hℓ_cont.comp_continuous (continuous_fst.prodMk ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.max ((continuous_snd.comp continuous_snd).min continuous_const))))
      fun q ↦ ⟨trivial, q.2.1.2, ht0.trans (le_max_left t _), max_le htT (min_le_right q.2.2 T)⟩
  have hα_sub : Measurable (fun s : ℝ ↦ (⟨α (max s 0), hα.2 (le_max_right s 0)⟩ : A)) :=
    Measurable.subtype_mk (h := fun s ↦ hα.2 (le_max_right s 0))
      (hα.1.comp (Measurable.subtype_mk (h := fun s ↦ le_max_right s 0)
        (measurable_id.max measurable_const)))
  have hℓ_meas :
      AEStronglyMeasurable (fun s ↦ ℓ (y s) (α s) s) (volume.restrict (Set.Icc t T)) := by
    refine (hℓ_sub_cont.measurable.comp
      ((yMap.continuous.Icc_extend' (h := htT)).measurable.prodMk
        (hα_sub.prodMk measurable_id))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hy_s : IccExtend htT yMap s = y s := IccExtend_of_mem htT yMap hs
    simp only [Function.comp_apply, id_eq, hy_s, max_eq_left (ht0.trans hs.1),
      min_eq_left hs.2, max_eq_right hs.1]
  have hexp_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-«λ» * (s - t)))
      (volume.restrict (Set.Icc t T)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
  obtain ⟨K_ℓ, _, hK_ℓ⟩ := exists_nonneg_bound_of_isBounded hℓ_bdd
  refine (integrableOn_const (C := Real.exp (|«λ»| * (T - t)) * K_ℓ)
    (hs := isCompact_Icc.measure_lt_top.ne)).mono' (hexp_meas.mul hℓ_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs _)
    (sub_nonneg.mpr hs.1)).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t)
    (abs_nonneg _)))) (hK_ℓ (y s, α s, s) ⟨trivial, hα.2 (ht0.trans hs.1),
    ht0.trans hs.1, hs.2⟩) (abs_nonneg _) (Real.exp_nonneg _)

/-- Stopping immediately at `τ = t` recovers the obstacle value `ψ x t`. -/
@[simp] theorem stoppingCost_self (f : Euc d → Euc m → Euc d) (ℓ : Euc d → Euc m → ℝ → ℝ)
    (ψ : Euc d → ℝ → ℝ) (T «λ» : ℝ) (x : Euc d) (t : ℝ) (α : ℝ → Euc m) :
    stoppingCost f ℓ ψ T «λ» x t α t = ψ x t := by simp [stoppingCost_def]

/-- Nonnegativity of `stoppingCost` when running and terminal costs are nonnegative. -/
theorem stoppingCost_nonneg (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s) (hα : α ∈ admissibleControls A) :
    0 ≤ stoppingCost f ℓ ψ T «λ» x t α τ := by
  rw [stoppingCost_def]
  exact add_nonneg (intervalIntegral.integral_nonneg htτ fun s hs ↦
    mul_nonneg (Real.exp_nonneg _) (hℓ_nn _ _ (hα.2 (ht0.trans hs.1)) _
      ⟨ht0.trans hs.1, hs.2.trans hτT⟩))
    (mul_nonneg (Real.exp_nonneg _) (hψ_nn _ _ ⟨ht0.trans htτ, hτT⟩))

/-- Uniform upper bound `stoppingCost ≤ K_ℓ * (T - t) + K_ψ` under nonnegative discount `λ ≥ 0`. -/
theorem stoppingCost_le_bound {K_ℓ K_ψ : ℝ} (hlam : 0 ≤ «λ») (ht0 : 0 ≤ t)
    (htτ : t ≤ τ) (hτT : τ ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hℓ_le : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, ℓ x a s ≤ K_ℓ)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s)
    (hψ_le : ∀ x, ∀ s ∈ Set.Icc 0 T, ψ x s ≤ K_ψ)
    (hα : α ∈ admissibleControls A) :
    stoppingCost f ℓ ψ T «λ» x t α τ ≤ K_ℓ * (T - t) + K_ψ := by
  rw [stoppingCost_def]
  have hint_i := (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
    ((integrableOn_discounted_cost (x := x) («λ» := «λ») ht0 (htτ.trans hτT)
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα).mono_set (Icc_subset_Icc_right hτT))
  have hint : (∫ s in t..τ, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) ≤
      K_ℓ * (T - t) := by
    have h1 := intervalIntegral.integral_mono_on htτ hint_i intervalIntegrable_const fun s hs ↦
      (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hlam (sub_nonneg.mpr hs.1)]))
        (hℓ_le _ _ (hα.2 (ht0.trans hs.1)) _ ⟨ht0.trans hs.1, hs.2.trans hτT⟩)
        (hℓ_nn _ _ (hα.2 (ht0.trans hs.1)) _ ⟨ht0.trans hs.1, hs.2.trans hτT⟩) zero_le_one).trans_eq
        (one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hK_nn : 0 ≤ K_ℓ := (hℓ_nn x (α t) (hα.2 ht0) t ⟨ht0, htτ.trans hτT⟩).trans
      (hℓ_le x (α t) (hα.2 ht0) t ⟨ht0, htτ.trans hτT⟩)
    exact h1.trans (by nlinarith [htτ, hτT, hK_nn])
  have hexp_le : Real.exp (-«λ» * (τ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam (sub_nonneg.mpr htτ))
  have hterm : Real.exp (-«λ» * (τ - t)) * ψ (trajectory f T x t α τ) τ ≤ K_ψ :=
    (mul_le_mul hexp_le (hψ_le _ _ ⟨ht0.trans htτ, hτT⟩) (hψ_nn _ _ ⟨ht0.trans htτ, hτT⟩)
      zero_le_one).trans_eq (one_mul _)
  linarith

/-- Splitting identity for `stoppingCost` at an intermediate time `t₁ ∈ [t, τ]`. -/
theorem stoppingCost_split (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁τ : t₁ ≤ τ) (hτT : τ ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hα : α ∈ admissibleControls A) :
    stoppingCost f ℓ ψ T «λ» x t α τ =
      (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
        Real.exp (-«λ» * (t₁ - t)) *
          stoppingCost f ℓ ψ T «λ» (trajectory f T x t α t₁) t₁ α τ := by
  have hint := integrableOn_discounted_cost (x := x) («λ» := «λ») ht0 ((htt₁.trans ht₁τ).trans hτT)
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le htt₁).mpr
    (hint.mono_set (Icc_subset_Icc_right (ht₁τ.trans hτT)))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁τ).mpr
    (hint.mono_set (Icc_subset_Icc htt₁ hτT))
  rw [stoppingCost_def, stoppingCost_def,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, mul_add, ← add_assoc]
  congr 1
  · congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₁τ] at hs
    rw [trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht0 htt₁ (ht₁τ.trans hτT) hα
      ⟨hs.1, hs.2.trans hτT⟩, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht0 htt₁ (ht₁τ.trans hτT) hα ⟨ht₁τ, hτT⟩,
      ← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Splitting identity for `stoppingCost` under `concatControl t₁ α α'`. -/
theorem stoppingCost_concatControl {α' : ℝ → Euc m}
    (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁τ : t₁ ≤ τ) (hτT : τ ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hα : α ∈ admissibleControls A) (hα' : α' ∈ admissibleControls A) :
    stoppingCost f ℓ ψ T «λ» x t (concatControl t₁ α α') τ =
      (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
        Real.exp (-«λ» * (t₁ - t)) *
          stoppingCost f ℓ ψ T «λ» (trajectory f T x t α t₁) t₁ α' τ := by
  have ht₁T : t₁ ≤ T := ht₁τ.trans hτT
  have hcat := concatControl_mem_admissibleControls t₁ hα hα'
  rw [stoppingCost_split ht0 htt₁ ht₁τ hτT hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hcat,
    trajectory_concatControl_left hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hα hα' ⟨htt₁, le_rfl⟩]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₁ by simp [ae_iff, measure_singleton]] with s hne hs
    rw [uIoc_of_le htt₁] at hs; have hslt : s < t₁ := hs.2.lt_of_ne hne
    rw [trajectory_concatControl_left hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hα hα'
      ⟨hs.1.le, hslt.le⟩, concatControl_of_lt α α' hslt]
  · congr 1; rw [stoppingCost_def, stoppingCost_def]
    have hy_congr : ∀ s ∈ Set.Icc t₁ τ,
        trajectory f T (trajectory f T x t α t₁) t₁ (concatControl t₁ α α') s =
          trajectory f T (trajectory f T x t α t₁) t₁ α' s := fun s hs ↦
      trajectory_congr_Ico hf_cont hf_bdd hf_lip (ht0.trans htt₁) ht₁T hcat hα'
        (fun r hr ↦ concatControl_of_ge α α' hr.1) ⟨hs.1, hs.2.trans hτT⟩
    congr 1
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₁τ] at hs; rw [hy_congr s hs, concatControl_of_ge α α' hs.1]
    · rw [hy_congr τ ⟨ht₁τ, le_rfl⟩]

/-- Boundedness below of the admissible cost set defining `stoppingValue`. -/
theorem bddBelow_stoppingCost (ht0 : 0 ≤ t) (_htT : t ≤ T)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s) :
    BddBelow {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
      v = stoppingCost f ℓ ψ T «λ» x t α τ} :=
  ⟨0, by rintro _ ⟨α, hα, τ, hτ, rfl⟩; exact stoppingCost_nonneg ht0 hτ.1 hτ.2 hℓ_nn hψ_nn hα⟩

/-- Nonemptiness of the admissible cost set defining `stoppingValue`. -/
theorem nonempty_stoppingCost (hA_ne : A.Nonempty) (htT : t ≤ T) :
    {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
      v = stoppingCost f ℓ ψ T «λ» x t α τ}.Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  exact ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, t, ⟨le_rfl, htT⟩, rfl⟩

/-- Nonnegativity of `stoppingValue` when `ℓ ≥ 0` and `ψ ≥ 0`. -/
theorem stoppingValue_nonneg (hA_ne : A.Nonempty) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s) : 0 ≤ stoppingValue A f ℓ ψ T «λ» x t :=
  le_csInf (nonempty_stoppingCost hA_ne htT) fun _ ⟨_, hα, _, hτ, hv⟩ ↦
    hv ▸ stoppingCost_nonneg ht0 hτ.1 hτ.2 hℓ_nn hψ_nn hα

/-- Every admissible pair `(α, τ)` upper-bounds `stoppingValue`. -/
theorem stoppingValue_le_stoppingCost (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s)
    (hα : α ∈ admissibleControls A) (hτ : τ ∈ Set.Icc t T) :
    stoppingValue A f ℓ ψ T «λ» x t ≤ stoppingCost f ℓ ψ T «λ» x t α τ :=
  csInf_le (bddBelow_stoppingCost ht0 htT hℓ_nn hψ_nn) ⟨α, hα, τ, hτ, rfl⟩

/-- Proposition 2 `(i)`: `V(x, t) ≤ ψ(x, t)` on `ℝ^d × [0, T]`. -/
theorem stoppingValue_le_obstacle (hA_ne : A.Nonempty) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nn : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s) : stoppingValue A f ℓ ψ T «λ» x t ≤ ψ x t := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  exact (stoppingValue_le_stoppingCost ht0 htT hℓ_nn hψ_nn
    (constControl_mem_admissibleControls ha₀) ⟨le_rfl, htT⟩).trans_eq
    (stoppingCost_self f ℓ ψ T «λ» x t (constControl a₀))

/-- Terminal boundary value `V(x, T) = ψ(x, T)` at `t = T`. -/
theorem stoppingValue_terminal (hA_ne : A.Nonempty) (x : Euc d) :
    stoppingValue A f ℓ ψ T «λ» x T = ψ x T := by
  rw [stoppingValue_def]
  have hne := nonempty_stoppingCost (f := f) (ℓ := ℓ) (ψ := ψ) («λ» := «λ»)
    (x := x) (t := T) (T := T) hA_ne le_rfl
  have hbdd : BddBelow {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc T T,
      v = stoppingCost f ℓ ψ T «λ» x T α τ} :=
    ⟨ψ x T, by rintro _ ⟨_, _, τ, hτ, rfl⟩; rw [le_antisymm hτ.2 hτ.1, stoppingCost_self]⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨_, _, τ, hτ, hv⟩ ↦ by
    rw [hv, le_antisymm hτ.2 hτ.1, stoppingCost_self])
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hmem : stoppingCost f ℓ ψ T «λ» x T (constControl a₀) T ∈
      {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc T T,
        v = stoppingCost f ℓ ψ T «λ» x T α τ} :=
    ⟨constControl a₀, constControl_mem_admissibleControls ha₀, T, ⟨le_rfl, le_rfl⟩, rfl⟩
  exact (csInf_le hbdd hmem).trans_eq (stoppingCost_self _ _ _ _ _ _ _ _)

/-- First hitting time
$\tau^*_{(x, t)}(\alpha) =
\inf\{\tau \in [t, T] : u(y_{(x, t)}(\tau; \alpha), \tau) = \psi(y_{(x, t)}(\tau; \alpha), \tau)\}$
(`\eqref{star}`). -/
noncomputable def optimalStoppingTime (f : Euc d → Euc m → Euc d)
    (ψ u : Euc d → ℝ → ℝ) (T : ℝ) (x : Euc d) (t : ℝ) (α : ℝ → Euc m) : ℝ :=
  sInf {τ ∈ Set.Icc t T | u (trajectory f T x t α τ) τ = ψ (trajectory f T x t α τ) τ}

/-- Definitional unfolding of `optimalStoppingTime`. -/
theorem optimalStoppingTime_def (f : Euc d → Euc m → Euc d)
    (ψ u : Euc d → ℝ → ℝ) (T : ℝ) (x : Euc d) (t : ℝ) (α : ℝ → Euc m) :
    optimalStoppingTime f ψ u T x t α =
      sInf {τ ∈ Set.Icc t T | u (trajectory f T x t α τ) τ = ψ (trajectory f T x t α τ) τ} := by
  rw [optimalStoppingTime]

private lemma optimalStoppingTime_mem_hitSet {u : Euc d → ℝ → ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (huT : ∀ z, u z T = ψ z T) (hα : α ∈ admissibleControls A) :
    optimalStoppingTime f ψ u T x t α ∈
      {τ ∈ Set.Icc t T | u (trajectory f T x t α τ) τ = ψ (trajectory f T x t α τ) τ} := by
  let S := {τ ∈ Set.Icc t T | u (trajectory f T x t α τ) τ = ψ (trajectory f T x t α τ) τ}
  have hy_cont := continuousOn_trajectory (x := x) hf_cont hf_bdd hf_lip ht0 htT hα
  have hdiff_cont : ContinuousOn
      (fun τ ↦ u (trajectory f T x t α τ) τ - ψ (trajectory f T x t α τ) τ) (Set.Icc t T) :=
    ((hu_cont.comp (hy_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨trivial, ht0.trans hτ.1, hτ.2⟩).sub
      (hψ_cont.comp (hy_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨trivial, ht0.trans hτ.1, hτ.2⟩))
  have hS_eq : S = Set.Icc t T ∩
      (fun τ ↦ u (trajectory f T x t α τ) τ - ψ (trajectory f T x t α τ) τ) ⁻¹' {0} := by
    ext τ; simp [S, sub_eq_zero]
  have hS_closed : IsClosed S := by
    rw [hS_eq]; exact hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact hS_closed.csInf_mem ⟨T, ⟨htT, le_rfl⟩, huT _⟩ ⟨t, fun _ h ↦ h.1.1⟩

/-- The first hitting time `optimalStoppingTime f ψ u T x t α` belongs to `[t, T]`. -/
theorem optimalStoppingTime_mem_Icc {u : Euc d → ℝ → ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (huT : ∀ z, u z T = ψ z T) (hα : α ∈ admissibleControls A) :
    optimalStoppingTime f ψ u T x t α ∈ Set.Icc t T :=
  (optimalStoppingTime_mem_hitSet ht0 htT hf_cont hf_bdd hf_lip hu_cont hψ_cont huT hα).1

/-- At `τ* = optimalStoppingTime f ψ u T x t α`, `u` coincides with the obstacle `ψ`. -/
theorem eq_obstacle_at_optimalStoppingTime {u : Euc d → ℝ → ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T))
    (huT : ∀ z, u z T = ψ z T) (hα : α ∈ admissibleControls A) :
    u (trajectory f T x t α (optimalStoppingTime f ψ u T x t α))
        (optimalStoppingTime f ψ u T x t α) =
      ψ (trajectory f T x t α (optimalStoppingTime f ψ u T x t α))
        (optimalStoppingTime f ψ u T x t α) :=
  (optimalStoppingTime_mem_hitSet ht0 htT hf_cont hf_bdd hf_lip hu_cont hψ_cont huT hα).2

end BasicAPI

/-! ### Section 2: Continuity and Boundedness of the Value Function (Proposition 1) -/

section ValueRegularity

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
  {ℓ : Euc d → Euc m → ℝ → ℝ} {ψ : Euc d → ℝ → ℝ} {T «λ» : ℝ}

/-- **Proposition 1**: Under standing drift, running-cost, and obstacle
assumptions, `V ∈ \mathrm{BUC}(\mathbb{R}^d \times [0, T])`. -/
theorem isBoundedUniformContinuousOn_stoppingValue
    (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (_hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, 0 ≤ ℓ x a t)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, |ℓ x a t - ℓ y a t| < ε)
    (hψ_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry ψ))
    (hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t) :
    IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
      (Function.uncurry (stoppingValue A f ℓ ψ T «λ»)) := by
  let S : Set (Euc d × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  obtain ⟨K_ℓ, hK_ℓ0, hK_ℓ⟩ := exists_nonneg_bound_of_isBounded hℓ_bdd
  obtain ⟨K_ψ, hK_ψ0, hK_ψ⟩ := exists_nonneg_bound_of_isBounded hψ_buc.1
  have hV_bdd : Bornology.IsBounded (Function.uncurry (stoppingValue A f ℓ ψ T «λ») '' S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]; refine ⟨K_ψ, ?_⟩
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, Function.uncurry,
      abs_of_nonneg (stoppingValue_nonneg hA_ne ht.1 ht.2 hℓ_nonneg hψ_nonneg)]
    exact (stoppingValue_le_obstacle hA_ne ht.1 ht.2 hℓ_nonneg hψ_nonneg).trans
      (by simpa [abs_of_nonneg (hψ_nonneg x t ht)] using hK_ψ (x, t) ⟨trivial, ht⟩)
  refine ⟨hV_bdd, Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, hlip⟩ := hf_lip
  obtain ⟨ω_ℓ, hω0, hω_cont, hω_mono, hω_nn, hω_le⟩ :=
    (uniformContinuousInState_iff_exists_modulus hA_ne hT hℓ_bdd).mp hℓ_uc_x
  let M : ℝ := driftBound A f; have hM0 : 0 ≤ M := driftBound_nonneg A f
  let eLT : ℝ := Real.exp (L * T); let ε₁ : ℝ := ε / (16 * (T + 1))
  obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.continuousWithinAt_iff.mp hω_cont ε₁ (by positivity)
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ :=
    Metric.uniformContinuousOn_iff.mp hψ_buc.2 (ε / 16) (by positivity)
  let δ₀ : ℝ := min δ_ω δ_ψ; have hδ₀_pos : 0 < δ₀ := lt_min hδ_ω_pos hδ_ψ_pos
  let C_lip : ℝ := eLT * (M + 1); have hC_lip_pos : 0 < C_lip := by positivity
  let C_t : ℝ := K_ℓ + «λ» * K_ψ + T * «λ» * K_ℓ + 1; have hC_t_pos : 0 < C_t := by positivity
  let δ : ℝ := min (δ₀ / (2 * C_lip)) (ε / (16 * C_t))
  have hδ_pos : 0 < δ := lt_min (div_pos hδ₀_pos (by positivity)) (div_pos hε (by positivity))
  have hone_sided : ∀ p ∈ S, ∀ q ∈ S, dist p q < δ →
      stoppingValue A f ℓ ψ T «λ» p.1 p.2 ≤ stoppingValue A f ℓ ψ T «λ» q.1 q.2 + ε / 2 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩ ⟨z, t'⟩ ⟨_, ht'⟩ hpq
    have hx_lt : ‖x - z‖ < δ :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, ← dist_eq_norm] using hpq)
    have ht_lt : |t - t'| < δ :=
      (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hpq)
    have hpert_lt : eLT * (‖x - z‖ + M * |t - t'|) < δ₀ := by
      calc eLT * (‖x - z‖ + M * |t - t'|) ≤ C_lip * max ‖x - z‖ |t - t'| := by
            dsimp [C_lip]; rw [mul_assoc]; gcongr
            nlinarith [le_max_left ‖x - z‖ |t - t'|, le_max_right ‖x - z‖ |t - t'|]
        _ ≤ C_lip * (δ₀ / (2 * C_lip)) := mul_le_mul_of_nonneg_left
            ((max_le hx_lt.le ht_lt.le).trans (min_le_left _ _)) hC_lip_pos.le
        _ = δ₀ / 2 := by field_simp [hC_lip_pos.ne']
        _ < δ₀ := half_lt_self hδ₀_pos
    have hω_bound : ω_ℓ (eLT * (‖x - z‖ + M * |t - t'|)) < ε₁ := by
      have hr_nn : 0 ≤ eLT * (‖x - z‖ + M * |t - t'|) := by positivity
      have h := hδ_ω hr_nn (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
        exact hpert_lt.trans_le (min_le_left _ _))
      rw [hω0, Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn _ hr_nn)] at h
      exact h
    have hCt_bound : C_t * |t - t'| ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_left (ht_lt.le.trans (min_le_right _ _)) hC_t_pos.le).trans_eq
        (by field_simp [hC_t_pos.ne'])
    obtain ⟨_, ⟨α, hα, τ', hτ', rfl⟩, hJ_near⟩ :=
      (csInf_lt_iff (bddBelow_stoppingCost ht'.1 ht'.2 hℓ_nonneg hψ_nonneg)
        (nonempty_stoppingCost hA_ne ht'.2)).mp (by linarith : stoppingValue A f ℓ ψ T «λ» z t' <
          stoppingValue A f ℓ ψ T «λ» z t' + ε / 4)
    let τ := max t τ'
    have hV_le_J := stoppingValue_le_stoppingCost (f := f) (x := x) («λ» := «λ») ht.1 ht.2
      hℓ_nonneg hψ_nonneg hα ⟨le_max_left t τ', max_le ht.2 hτ'.2⟩
    suffices hJ_diff : stoppingCost f ℓ ψ T «λ» x t α τ -
        stoppingCost f ℓ ψ T «λ» z t' α τ' ≤ ε / 4 by linarith
    rcases le_or_gt τ' t with hτ'_le | ht_lt_τ'
    · rw [show τ = t from max_eq_left hτ'_le, stoppingCost_self, stoppingCost_def]
      have hint_nn : 0 ≤ ∫ s in t'..τ', Real.exp (-«λ» * (s - t')) *
          ℓ (trajectory f T z t' α s) (α s) s := by
        exact intervalIntegral.integral_nonneg hτ'.1 fun s hs ↦
          mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht'.1.trans hs.1)) _
            ⟨ht'.1.trans hs.1, hs.2.trans hτ'.2⟩)
      have hy_dist : ‖x - trajectory f T z t' α τ'‖ ≤ ‖x - z‖ + M * |t - t'| := by
        have hy_z := norm_trajectory_sub_le (x := z) hf_cont hf_bdd ⟨L, hL, hlip⟩
          ht'.1 ht'.2 hα hτ'
        have htri : ‖x - trajectory f T z t' α τ'‖ ≤
            ‖x - z‖ + ‖trajectory f T z t' α τ' - z‖ := by
          simpa only [show (x - z) - (trajectory f T z t' α τ' - z) =
            x - trajectory f T z t' α τ' by abel] using
            norm_sub_le (x - z) (trajectory f T z t' α τ' - z)
        have hτ'_t' : τ' - t' ≤ |t - t'| := (sub_le_sub_right hτ'_le t').trans (le_abs_self _)
        nlinarith [hM0]
      have hψ_close : ψ x t - ψ (trajectory f T z t' α τ') τ' < ε / 16 := by
        have hd_prod : dist (x, t) (trajectory f T z t' α τ', τ') < δ_ψ := by
          rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
          refine max_lt ((hy_dist.trans (le_mul_of_one_le_left (by positivity)
            (Real.one_le_exp (by positivity)))).trans_lt (hpert_lt.trans_le (min_le_right _ _))) ?_
          have hdt : |t - τ'| ≤ |t - t'| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hτ'_le)]
            exact (sub_le_sub_left hτ'.1 t).trans (le_abs_self _)
          exact hdt.trans_lt (ht_lt.trans_le ((min_le_left _ _).trans
            ((div_le_self hδ₀_pos.le (by
              have : 1 ≤ eLT := Real.one_le_exp (mul_nonneg hL.le hT)
              dsimp [C_lip]; nlinarith [hM0])).trans (min_le_right _ _))))
        have h := hδ_ψ (x, t) ⟨trivial, ht⟩ (trajectory f T z t' α τ', τ')
          ⟨trivial, ht'.1.trans hτ'.1, hτ'.2⟩ hd_prod
        rw [Real.dist_eq, Function.uncurry, Function.uncurry] at h; exact (abs_lt.mp h).2
      have hψ_τ'_le : ψ (trajectory f T z t' α τ') τ' ≤ K_ψ := by
        have h := hK_ψ (trajectory f T z t' α τ', τ') ⟨trivial, ht'.1.trans hτ'.1, hτ'.2⟩
        rwa [Function.uncurry, abs_of_nonneg (hψ_nonneg _ _ ⟨ht'.1.trans hτ'.1, hτ'.2⟩)] at h
      have hexp_ψ : (1 - Real.exp (-«λ» * (τ' - t'))) *
          ψ (trajectory f T z t' α τ') τ' ≤ «λ» * K_ψ * |t - t'| := by
        rw [neg_mul]
        exact (mul_le_mul ((one_sub_exp_neg_le (mul_nonneg hlam (sub_nonneg.mpr hτ'.1))).trans
          (mul_le_mul_of_nonneg_left ((sub_le_sub_right hτ'_le t').trans (le_abs_self _)) hlam))
          hψ_τ'_le (hψ_nonneg _ _ ⟨ht'.1.trans hτ'.1, hτ'.2⟩)
          (mul_nonneg hlam (abs_nonneg _))).trans_eq (by ring)
      have hsplit_obs : ψ x t - Real.exp (-«λ» * (τ' - t')) * ψ (trajectory f T z t' α τ') τ' =
          (ψ x t - ψ (trajectory f T z t' α τ') τ') +
            (1 - Real.exp (-«λ» * (τ' - t'))) * ψ (trajectory f T z t' α τ') τ' := by ring
      have hCt_sub : «λ» * K_ψ * |t - t'| ≤ C_t * |t - t'| :=
        mul_le_mul_of_nonneg_right
          (by dsimp [C_t]; linarith [mul_nonneg (mul_nonneg hT hlam) hK_ℓ0])
          (abs_nonneg _)
      linarith
    · rw [show τ = τ' from max_eq_right ht_lt_τ'.le, stoppingCost_def, stoppingCost_def]
      let m₀ := max t t'
      have htm₀ : t ≤ m₀ := le_max_left t t'; have ht'm₀ : t' ≤ m₀ := le_max_right t t'
      have hm₀τ' : m₀ ≤ τ' := max_le ht_lt_τ'.le hτ'.1
      have hint_x := integrableOn_discounted_cost (x := x) («λ» := «λ») ht.1 ht.2
        hf_cont hf_bdd ⟨L, hL, hlip⟩ hℓ_cont hℓ_bdd hα
      have hint_z := integrableOn_discounted_cost (x := z) («λ» := «λ») ht'.1 ht'.2
        hf_cont hf_bdd ⟨L, hL, hlip⟩ hℓ_cont hℓ_bdd hα
      have hix1 := (intervalIntegrable_iff_integrableOn_Icc_of_le htm₀).mpr
        (hint_x.mono_set (Icc_subset_Icc_right (hm₀τ'.trans hτ'.2)))
      have hix2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hm₀τ').mpr
        (hint_x.mono_set (Icc_subset_Icc htm₀ hτ'.2))
      have hiz1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht'm₀).mpr
        (hint_z.mono_set (Icc_subset_Icc_right (hm₀τ'.trans hτ'.2)))
      have hiz2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hm₀τ').mpr
        (hint_z.mono_set (Icc_subset_Icc ht'm₀ hτ'.2))
      rw [← intervalIntegral.integral_add_adjacent_intervals hix1 hix2,
        ← intervalIntegral.integral_add_adjacent_intervals hiz1 hiz2]
      have hhead_le : (∫ s in t..m₀, Real.exp (-«λ» * (s - t)) *
          ℓ (trajectory f T x t α s) (α s) s) ≤ K_ℓ * |t - t'| := by
        have h1 :=
          intervalIntegral.integral_mono_on htm₀ hix1 intervalIntegrable_const fun s hs ↦ by
          have hs_0T : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1, hs.2.trans (hm₀τ'.trans hτ'.2)⟩
          have hℓs := hK_ℓ (trajectory f T x t α s, α s, s) ⟨trivial, hα.2 hs_0T.1, hs_0T⟩
          rw [abs_of_nonneg (hℓ_nonneg _ _ (hα.2 hs_0T.1) _ hs_0T)] at hℓs
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) hℓs
            (hℓ_nonneg _ _ (hα.2 hs_0T.1) _ hs_0T) zero_le_one).trans_eq (one_mul _)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hm₀_sub : m₀ - t ≤ |t - t'| := by
          rcases le_total t t' with htt' | ht't
          · rw [show m₀ = t' from max_eq_right htt', abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr htt')]
          · rw [show m₀ = t from max_eq_left ht't, sub_self]; exact abs_nonneg _
        exact h1.trans (by nlinarith)
      have hz_head_nn : 0 ≤ ∫ s in t'..m₀,
          Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s :=
        intervalIntegral.integral_nonneg ht'm₀ fun s hs ↦
          mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht'.1.trans hs.1)) _
            ⟨ht'.1.trans hs.1, hs.2.trans (hm₀τ'.trans hτ'.2)⟩)
      have htraj_bound : ∀ s ∈ Set.Icc m₀ τ',
          ‖trajectory f T x t α s - trajectory f T z t' α s‖ ≤
            eLT * (‖x - z‖ + M * |t - t'|) := fun s hs ↦
        (norm_trajectory_sub_trajectory_le (x := x) (z := z) ht ht' hf_cont hf_bdd hL hlip hα
          ⟨hs.1, hs.2.trans hτ'.2⟩).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            ((sub_le_sub_left (ht.1.trans htm₀) T).trans_eq (sub_zero T)) hL.le))
          (add_nonneg (norm_nonneg _) (mul_nonneg hM0 (abs_nonneg _))))
      have hexp_diff_le : ∀ s ∈ Set.Icc m₀ τ',
          Real.exp (-«λ» * (s - t)) - Real.exp (-«λ» * (s - t')) ≤ «λ» * |t - t'| := fun s hs ↦ by
        rw [neg_mul, neg_mul]
        have habs := abs_exp_neg_sub_exp_neg_le
          (mul_nonneg hlam (sub_nonneg.mpr (htm₀.trans hs.1)))
          (mul_nonneg hlam (sub_nonneg.mpr (ht'm₀.trans hs.1)))
        have harg : |«λ» * (s - t) - «λ» * (s - t')| = «λ» * |t - t'| := by
          rw [show «λ» * (s - t) - «λ» * (s - t') = -«λ» * (t - t') by ring,
            abs_mul, abs_neg, abs_of_nonneg hlam]
        exact (le_abs_self _).trans (habs.trans_eq harg)
      have hr_nn : 0 ≤ eLT * (‖x - z‖ + M * |t - t'|) :=
        mul_nonneg (Real.exp_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg hM0 (abs_nonneg _)))
      have hmid_le : (∫ s in m₀..τ', Real.exp (-«λ» * (s - t)) *
          ℓ (trajectory f T x t α s) (α s) s) -
          (∫ s in m₀..τ', Real.exp (-«λ» * (s - t')) *
            ℓ (trajectory f T z t' α s) (α s) s) ≤
          T * «λ» * K_ℓ * |t - t'| + T * ε₁ := by
        rw [← intervalIntegral.integral_sub hix2 hiz2]
        have h1 : (∫ s in m₀..τ',
            (Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s -
              Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s)) ≤
            ∫ _ in m₀..τ', («λ» * K_ℓ * |t - t'| + ω_ℓ (eLT * (‖x - z‖ + M * |t - t'|))) :=
          intervalIntegral.integral_mono_on hm₀τ' (hix2.sub hiz2) intervalIntegrable_const
            fun s hs ↦ by
              have hs_x : s ∈ Set.Icc 0 T := ⟨(ht.1.trans htm₀).trans hs.1, hs.2.trans hτ'.2⟩
              have hℓx_le : ℓ (trajectory f T x t α s) (α s) s ≤ K_ℓ := by
                have h := hK_ℓ (trajectory f T x t α s, α s, s) ⟨trivial, hα.2 hs_x.1, hs_x⟩
                rwa [abs_of_nonneg (hℓ_nonneg _ _ (hα.2 hs_x.1) _ hs_x)] at h
              have hℓ_diff := ((le_abs_self _).trans (hω_le _ _ (α s) (hα.2 hs_x.1) s hs_x)).trans
                (hω_mono (norm_nonneg _) hr_nn (htraj_bound s hs))
              have hdecomp : Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s -
                  Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s =
                  (Real.exp (-«λ» * (s - t)) - Real.exp (-«λ» * (s - t'))) *
                    ℓ (trajectory f T x t α s) (α s) s +
                  Real.exp (-«λ» * (s - t')) *
                    (ℓ (trajectory f T x t α s) (α s) s - ℓ (trajectory f T z t' α s) (α s) s) := by
                ring
              rw [hdecomp]
              have ht1 := (mul_le_mul (hexp_diff_le s hs) hℓx_le
                (hℓ_nonneg _ _ (hα.2 hs_x.1) _ hs_x) (mul_nonneg hlam (abs_nonneg _))).trans_eq
                (by ring : («λ» * |t - t'|) * K_ℓ = «λ» * K_ℓ * |t - t'|)
              have ht2 : Real.exp (-«λ» * (s - t')) *
                  (ℓ (trajectory f T x t α s) (α s) s - ℓ (trajectory f T z t' α s) (α s) s) ≤
                  ω_ℓ (eLT * (‖x - z‖ + M * |t - t'|)) := by
                rw [neg_mul]
                exact exp_mul_sub_le (mul_nonneg hlam (sub_nonneg.mpr (ht'm₀.trans hs.1)))
                  hℓ_diff (hω_nn _ hr_nn)
              linarith only [ht1, ht2]
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hconst_nn : 0 ≤ «λ» * K_ℓ * |t - t'| + ω_ℓ (eLT * (‖x - z‖ + M * |t - t'|)) :=
          add_nonneg (mul_nonneg (mul_nonneg hlam hK_ℓ0) (abs_nonneg _)) (hω_nn _ hr_nn)
        calc (∫ s in m₀..τ',
              (Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s -
                Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s))
            ≤ (τ' - m₀) * («λ» * K_ℓ * |t - t'| + ω_ℓ (eLT * (‖x - z‖ + M * |t - t'|))) := h1
          _ ≤ T * («λ» * K_ℓ * |t - t'| + ε₁) :=
              mul_le_mul (by linarith only [ht.1, htm₀, hτ'.2])
                (add_le_add_right hω_bound.le _) hconst_nn hT
          _ = T * «λ» * K_ℓ * |t - t'| + T * ε₁ := by ring
      have hobs_le : Real.exp (-«λ» * (τ' - t)) * ψ (trajectory f T x t α τ') τ' -
          Real.exp (-«λ» * (τ' - t')) * ψ (trajectory f T z t' α τ') τ' ≤
          «λ» * K_ψ * |t - t'| + ε / 16 := by
        have hτ'_x : τ' ∈ Set.Icc 0 T := ⟨ht.1.trans ht_lt_τ'.le, hτ'.2⟩
        have hψx_le : ψ (trajectory f T x t α τ') τ' ≤ K_ψ := by
          have h := hK_ψ (trajectory f T x t α τ', τ') ⟨trivial, hτ'_x⟩
          rwa [Function.uncurry, abs_of_nonneg (hψ_nonneg _ _ hτ'_x)] at h
        have hψ_diff : ψ (trajectory f T x t α τ') τ' - ψ (trajectory f T z t' α τ') τ' <
            ε / 16 := by
          have hd_prod :
              dist (trajectory f T x t α τ', τ') (trajectory f T z t' α τ', τ') < δ_ψ := by
            rw [Prod.dist_eq, dist_eq_norm, dist_self, max_eq_left (norm_nonneg _)]
            exact (htraj_bound τ' ⟨hm₀τ', le_rfl⟩).trans_lt (hpert_lt.trans_le (min_le_right _ _))
          have h := hδ_ψ (trajectory f T x t α τ', τ') ⟨trivial, hτ'_x⟩
            (trajectory f T z t' α τ', τ') ⟨trivial, ht'.1.trans hτ'.1, hτ'.2⟩ hd_prod
          rw [Real.dist_eq, Function.uncurry, Function.uncurry] at h; exact (abs_lt.mp h).2
        have hdecomp : Real.exp (-«λ» * (τ' - t)) * ψ (trajectory f T x t α τ') τ' -
            Real.exp (-«λ» * (τ' - t')) * ψ (trajectory f T z t' α τ') τ' =
            (Real.exp (-«λ» * (τ' - t)) - Real.exp (-«λ» * (τ' - t'))) *
              ψ (trajectory f T x t α τ') τ' +
            Real.exp (-«λ» * (τ' - t')) *
              (ψ (trajectory f T x t α τ') τ' - ψ (trajectory f T z t' α τ') τ') := by ring
        rw [hdecomp]
        have ht1 := (mul_le_mul (hexp_diff_le τ' ⟨hm₀τ', le_rfl⟩) hψx_le
          (hψ_nonneg _ _ hτ'_x) (mul_nonneg hlam (abs_nonneg _))).trans_eq
          (by ring : («λ» * |t - t'|) * K_ψ = «λ» * K_ψ * |t - t'|)
        have ht2 : Real.exp (-«λ» * (τ' - t')) *
            (ψ (trajectory f T x t α τ') τ' - ψ (trajectory f T z t' α τ') τ') ≤ ε / 16 := by
          rw [neg_mul]
          exact exp_mul_sub_le (mul_nonneg hlam (sub_nonneg.mpr hτ'.1)) hψ_diff.le (by positivity)
        linarith only [ht1, ht2]
      have hTε₁ : T * ε₁ ≤ ε / 16 :=
        (mul_le_mul_of_nonneg_right (by linarith only : T ≤ T + 1)
          (by positivity : 0 ≤ ε₁)).trans_eq
          (by dsimp [ε₁]; field_simp [show T + 1 ≠ 0 by linarith only [hT]])
      have hCt_sum : K_ℓ * |t - t'| + T * «λ» * K_ℓ * |t - t'| + «λ» * K_ψ * |t - t'| ≤
          C_t * |t - t'| :=
        (by ring : K_ℓ * |t - t'| + T * «λ» * K_ℓ * |t - t'| + «λ» * K_ψ * |t - t'| =
          (K_ℓ + T * «λ» * K_ℓ + «λ» * K_ψ) * |t - t'|).trans_le
          (mul_le_mul_of_nonneg_right (by dsimp [C_t]; linarith only) (abs_nonneg _))
      dsimp only
      calc ((∫ s in t..m₀, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
              ∫ s in m₀..τ', Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
            Real.exp (-«λ» * (τ' - t)) * ψ (trajectory f T x t α τ') τ' -
            (((∫ s in t'..m₀, Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s) +
              ∫ s in m₀..τ', Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s) +
            Real.exp (-«λ» * (τ' - t')) * ψ (trajectory f T z t' α τ') τ')
          = (∫ s in t..m₀, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) -
            (∫ s in t'..m₀, Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s) +
            ((∫ s in m₀..τ', Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) -
              ∫ s in m₀..τ', Real.exp (-«λ» * (s - t')) * ℓ (trajectory f T z t' α s) (α s) s) +
            (Real.exp (-«λ» * (τ' - t)) * ψ (trajectory f T x t α τ') τ' -
              Real.exp (-«λ» * (τ' - t')) * ψ (trajectory f T z t' α τ') τ') := by ring
        _ ≤ (K_ℓ * |t - t'| - 0) + (T * «λ» * K_ℓ * |t - t'| + T * ε₁) +
              («λ» * K_ψ * |t - t'| + ε / 16) :=
            add_le_add (add_le_add (sub_le_sub hhead_le hz_head_nn) hmid_le) hobs_le
        _ = (K_ℓ * |t - t'| + T * «λ» * K_ℓ * |t - t'| + «λ» * K_ψ * |t - t'|) +
              T * ε₁ + ε / 16 := by ring
        _ ≤ C_t * |t - t'| + ε / 16 + ε / 16 :=
            add_le_add (add_le_add hCt_sum hTε₁) le_rfl
        _ ≤ ε / 16 + ε / 16 + ε / 16 := add_le_add (add_le_add hCt_bound le_rfl) le_rfl
        _ ≤ ε / 4 := by linarith only [hε]
  refine ⟨δ, hδ_pos, fun p hp q hq hpq ↦ ?_⟩
  rw [Real.dist_eq, Function.uncurry, Function.uncurry, abs_lt]
  exact ⟨by linarith [hone_sided q hq p hp (dist_comm p q ▸ hpq)],
    by linarith [hone_sided p hp q hq hpq]⟩

end ValueRegularity

/-! ### Section 3: Dynamic Programming Principle (Proposition 2) -/

section DynamicProgramming

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
  {ℓ : Euc d → Euc m → ℝ → ℝ} {ψ : Euc d → ℝ → ℝ} {T «λ» : ℝ}

/-- **Proposition 2 `(ii)`**: Suboptimality inequality along any
admissible control `α ∈ \mathcal{A}` and intermediate horizon `t₁ ∈ [t, T]`. -/
theorem stoppingValue_le_integral_add_stoppingValue
    (hA_ne : A.Nonempty) {t t₁ : ℝ} (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_nonneg : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s)
    {x : Euc d} {α : ℝ → Euc m} (hα : α ∈ admissibleControls A) :
    stoppingValue A f ℓ ψ T «λ» x t ≤
      (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
        Real.exp (-«λ» * (t₁ - t)) *
          stoppingValue A f ℓ ψ T «λ» (trajectory f T x t α t₁) t₁ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let z := trajectory f T x t α t₁
  have hexp_pos : 0 < Real.exp (-«λ» * (t₁ - t)) := Real.exp_pos _
  obtain ⟨_, ⟨α', hα', τ', hτ', rfl⟩, hnear⟩ :=
    (csInf_lt_iff (bddBelow_stoppingCost (ht0.trans htt₁) ht₁T hℓ_nonneg hψ_nonneg)
      (nonempty_stoppingCost hA_ne ht₁T)).mp (by linarith [div_pos hε hexp_pos] :
        stoppingValue A f ℓ ψ T «λ» z t₁ <
          stoppingValue A f ℓ ψ T «λ» z t₁ + ε / Real.exp (-«λ» * (t₁ - t)))
  have hle := stoppingValue_le_stoppingCost (f := f) (x := x) («λ» := «λ») ht0 (htt₁.trans ht₁T)
    hℓ_nonneg hψ_nonneg (concatControl_mem_admissibleControls t₁ hα hα')
    ⟨htt₁.trans hτ'.1, hτ'.2⟩
  rw [stoppingCost_concatControl ht0 htt₁ hτ'.1 hτ'.2 hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd
    hα hα'] at hle
  have hmul : Real.exp (-«λ» * (t₁ - t)) * stoppingCost f ℓ ψ T «λ» z t₁ α' τ' ≤
      Real.exp (-«λ» * (t₁ - t)) * stoppingValue A f ℓ ψ T «λ» z t₁ + ε :=
    (mul_le_mul_of_nonneg_left hnear.le hexp_pos.le).trans_eq
      (by rw [mul_add, mul_div_cancel₀ _ hexp_pos.ne'])
  linarith

/-- **Proposition 2 `(iii)`**: When `V(x, t) < ψ(x, t)`, stopping is
strictly suboptimal on a positive time window `[t, t + t₀]`, so the Bellman dynamic programming
equation holds for every `ζ ∈ [t, t + t₀]`. -/
theorem exists_pos_forall_stoppingValue_eq_sInf
    (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (_hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a s)
    (hψ_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry ψ))
    (hψ_nonneg : ∀ x, ∀ s ∈ Set.Icc 0 T, 0 ≤ ψ x s)
    {x : Euc d} {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hlt : stoppingValue A f ℓ ψ T «λ» x t < ψ x t) :
    ∃ t₀ > 0, t + t₀ ≤ T ∧ ∀ ζ ∈ Set.Icc t (t + t₀),
      stoppingValue A f ℓ ψ T «λ» x t =
        sInf {v : ℝ | ∃ α ∈ admissibleControls A,
          v = (∫ s in t..ζ, Real.exp (-«λ» * (s - t)) *
                ℓ (trajectory f T x t α s) (α s) s) +
              Real.exp (-«λ» * (ζ - t)) *
                stoppingValue A f ℓ ψ T «λ» (trajectory f T x t α ζ) ζ} := by
  have htT_lt : t < T := lt_of_le_of_ne ht.2 fun heq ↦ by
    subst heq; rw [stoppingValue_terminal hA_ne] at hlt; exact lt_irrefl _ hlt
  let η : ℝ := ψ x t - stoppingValue A f ℓ ψ T «λ» x t
  have hη_pos : 0 < η := sub_pos.mpr hlt
  obtain ⟨K_ψ, _, hK_ψ⟩ := exists_nonneg_bound_of_isBounded hψ_buc.1
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ :=
    Metric.uniformContinuousOn_iff.mp hψ_buc.2 (η / 4) (by positivity)
  let M : ℝ := driftBound A f; have hM0 : 0 ≤ M := driftBound_nonneg A f
  let t₀ : ℝ := min ((T - t) / 2)
    (min (δ_ψ / (M + 1)) (min (δ_ψ / 2) (η / (4 * («λ» * K_ψ + 1)))))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos (sub_pos.mpr htT_lt))
    (lt_min (div_pos hδ_ψ_pos (by positivity))
      (lt_min (half_pos hδ_ψ_pos) (div_pos hη_pos (by positivity))))
  have ht₀_T : t + t₀ ≤ T := by
    have h1 : t₀ ≤ (T - t) / 2 := min_le_left _ _; linarith [sub_pos.mpr htT_lt]
  refine ⟨t₀, ht₀_pos, ht₀_T, fun ζ hζ ↦ ?_⟩
  let S_ζ : Set ℝ := {v : ℝ | ∃ α ∈ admissibleControls A,
    v = (∫ s in t..ζ, Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α s) (α s) s) +
        Real.exp (-«λ» * (ζ - t)) *
          stoppingValue A f ℓ ψ T «λ» (trajectory f T x t α ζ) ζ}
  have hS_ne : S_ζ.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    exact ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, rfl⟩
  have hS_bdd : BddBelow S_ζ := ⟨0, by
    rintro _ ⟨α, hα, rfl⟩
    exact add_nonneg (intervalIntegral.integral_nonneg hζ.1 fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht.1.trans hs.1)) _
        ⟨ht.1.trans hs.1, hs.2.trans (hζ.2.trans ht₀_T)⟩))
      (mul_nonneg (Real.exp_nonneg _) (stoppingValue_nonneg (x := trajectory f T x t α ζ)
        («λ» := «λ») hA_ne (ht.1.trans hζ.1) (hζ.2.trans ht₀_T) hℓ_nonneg hψ_nonneg))⟩
  refine le_antisymm (le_csInf hS_ne (by
    rintro _ ⟨α, hα, rfl⟩
    exact stoppingValue_le_integral_add_stoppingValue hA_ne ht.1 hζ.1 (hζ.2.trans ht₀_T)
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hψ_nonneg hα))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let ε' : ℝ := min ε (η / 2); have hε'_pos : 0 < ε' := lt_min hε (half_pos hη_pos)
  obtain ⟨_, ⟨α, hα, τ, hτ, rfl⟩, hJ_near⟩ :=
    (csInf_lt_iff (bddBelow_stoppingCost ht.1 ht.2 hℓ_nonneg hψ_nonneg)
      (nonempty_stoppingCost hA_ne ht.2)).mp (by linarith :
        stoppingValue A f ℓ ψ T «λ» x t < stoppingValue A f ℓ ψ T «λ» x t + ε')
  have hτ_ge_t₀ : t + t₀ ≤ τ := by
    by_contra hlt_t₀; push Not at hlt_t₀
    have hτ_sub : τ - t < t₀ := by linarith
    have hint_nn : 0 ≤ ∫ s in t..τ, Real.exp (-«λ» * (s - t)) *
        ℓ (trajectory f T x t α s) (α s) s := by
      exact intervalIntegral.integral_nonneg hτ.1 fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg (trajectory f T x t α s) (α s)
          (hα.2 (ht.1.trans hs.1)) s ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩)
    have hy_dist : ‖(x, t) - (trajectory f T x t α τ, τ)‖ < δ_ψ := by
      rw [Prod.norm_def]; dsimp only [Prod.fst_sub, Prod.snd_sub]; refine max_lt ?_ ?_
      · rw [norm_sub_rev]
        calc ‖trajectory f T x t α τ - x‖ ≤ (M + 1) * (τ - t) :=
              (norm_trajectory_sub_le (x := x) hf_cont hf_bdd hf_lip ht.1 ht.2 hα hτ).trans
                (by nlinarith [sub_nonneg.mpr hτ.1])
          _ < (M + 1) * t₀ := mul_lt_mul_of_pos_left hτ_sub (by positivity)
          _ ≤ (M + 1) * (δ_ψ / (M + 1)) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
          _ = δ_ψ := by field_simp [show M + 1 ≠ 0 by positivity]
      · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        exact hτ_sub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (half_lt_self hδ_ψ_pos).le)))
    have hψ_close : ψ x t - ψ (trajectory f T x t α τ) τ < η / 4 := by
      have h := hδ_ψ (x, t) ⟨trivial, ht⟩ (trajectory f T x t α τ, τ)
        ⟨trivial, ht.1.trans hτ.1, hτ.2⟩ (by simpa [dist_eq_norm] using hy_dist)
      rw [Real.dist_eq, Function.uncurry, Function.uncurry] at h; exact (abs_lt.mp h).2
    have hψx_le : ψ x t ≤ K_ψ := by
      have h := hK_ψ (x, t) ⟨trivial, ht⟩
      rwa [Function.uncurry, abs_of_nonneg (hψ_nonneg x t ht)] at h
    have hK_ψ0 : 0 ≤ K_ψ := (hψ_nonneg x t ht).trans hψx_le
    have hlin_ψ : («λ» * (τ - t)) * K_ψ ≤ («λ» * K_ψ + 1) * (τ - t) := by
      have h1 : («λ» * (τ - t)) * K_ψ = («λ» * K_ψ) * (τ - t) := by ring
      linarith [sub_nonneg.mpr hτ.1]
    have hexp_term : (1 - Real.exp (-«λ» * (τ - t))) * ψ x t < η / 4 := by
      calc (1 - Real.exp (-«λ» * (τ - t))) * ψ x t ≤ («λ» * K_ψ + 1) * (τ - t) := by
            rw [neg_mul]
            exact (mul_le_mul (one_sub_exp_neg_le (mul_nonneg hlam (sub_nonneg.mpr hτ.1))) hψx_le
              (hψ_nonneg x t ht) (mul_nonneg hlam (sub_nonneg.mpr hτ.1))).trans hlin_ψ
        _ < («λ» * K_ψ + 1) * t₀ := mul_lt_mul_of_pos_left hτ_sub (by positivity)
        _ ≤ («λ» * K_ψ + 1) * (η / (4 * («λ» * K_ψ + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
        _ = η / 4 := by field_simp [show «λ» * K_ψ + 1 ≠ 0 by positivity]
    have hdecomp : ψ x t - Real.exp (-«λ» * (τ - t)) * ψ (trajectory f T x t α τ) τ =
        (1 - Real.exp (-«λ» * (τ - t))) * ψ x t +
          Real.exp (-«λ» * (τ - t)) * (ψ x t - ψ (trajectory f T x t α τ) τ) := by ring
    have hsecond := exp_mul_sub_le (mul_nonneg hlam (sub_nonneg.mpr hτ.1)) hψ_close.le
      (by positivity)
    have hJ_ge : ψ x t - η / 2 < stoppingCost f ℓ ψ T «λ» x t α τ := by
      rw [stoppingCost_def]; rw [← neg_mul] at hsecond
      linarith only [hint_nn, hexp_term, hdecomp, hsecond]
    have hε'_le : ε' ≤ η / 2 := min_le_right _ _
    dsimp [η] at hJ_ge hε'_le; linarith
  have hζτ : ζ ≤ τ := hζ.2.trans hτ_ge_t₀
  have hsplit := stoppingCost_split (ψ := ψ) (x := x) («λ» := «λ») ht.1 hζ.1 hζτ hτ.2
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα
  have hV_tail := stoppingValue_le_stoppingCost (f := f) (x := trajectory f T x t α ζ) («λ» := «λ»)
    (ht.1.trans hζ.1) (hζτ.trans hτ.2) hℓ_nonneg hψ_nonneg hα ⟨hζτ, hτ.2⟩
  have hsInf_le := csInf_le hS_bdd ⟨α, hα, rfl⟩
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hmul_tail := mul_le_mul_of_nonneg_left hV_tail (Real.exp_nonneg (-«λ» * (ζ - t)))
  linarith

end DynamicProgramming

/-! ### Section 4: Viscosity Solution Existence (Theorem 2.1) -/

section ViscosityExistence

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
  {ℓ : Euc d → Euc m → ℝ → ℝ} {ψ : Euc d → ℝ → ℝ} {T «λ» : ℝ}

private lemma fderiv_uncurry_apply {φ : Euc d → ℝ → ℝ} {x₀ : Euc d} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀)) (v : Euc d) (r : ℝ) :
    fderiv ℝ (Function.uncurry φ) (x₀, t₀) (v, r) =
      inner ℝ (gradient (fun x ↦ φ x t₀) x₀) v + deriv (fun t ↦ φ x₀ t) t₀ * r := by
  have hfd : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (x₀, t₀)) (x₀, t₀) :=
    (hφ.differentiableAt (by simp)).hasFDerivAt
  have hprod : HasFDerivAt (fun x : Euc d ↦ (x, t₀))
      ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t₀ x₀)
  have hp : HasDerivAt (fun t : ℝ ↦ (x₀, t)) ((0 : Euc d), (1 : ℝ)) t₀ :=
    (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
  have hx : fderiv ℝ (fun x ↦ φ x t₀) x₀ =
      fderiv ℝ (Function.uncurry φ) (x₀, t₀) ∘SL (ContinuousLinearMap.id ℝ (Euc d)).prod 0 :=
    (HasFDerivAt.comp (g := Function.uncurry φ) (f := fun x : Euc d ↦ (x, t₀)) x₀ hfd hprod).fderiv
  have ht : HasDerivAt (fun t ↦ φ x₀ t)
      (fderiv ℝ (Function.uncurry φ) (x₀, t₀) ((0 : Euc d), (1 : ℝ))) t₀ :=
    hfd.comp_hasDerivAt t₀ hp
  have hdecomp : (v, r) = (v, (0 : ℝ)) + r • ((0 : Euc d), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul, gradient, InnerProductSpace.toDual_symm_apply,
    hx, ht.deriv]
  simp [mul_comm]

/-- **Theorem 2.1**: Under the hypotheses of Proposition 2 and `0 < T`, the
value function `V = stoppingValue A f ℓ ψ T «λ»` is a viscosity solution of the finite-horizon
optimal-stopping Hamilton–Jacobi variational inequality `\eqref{VIOT}`. -/
theorem isStoppingHJViscositySolution_stoppingValue
    (hT : 0 < T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, 0 ≤ ℓ x a t)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, |ℓ x a t - ℓ y a t| < ε)
    (hψ_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry ψ))
    (hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t) :
    IsStoppingHJViscositySolution A f ℓ ψ T «λ» (stoppingValue A f ℓ ψ T «λ») := by
  let V := stoppingValue A f ℓ ψ T «λ»
  have hV_buc := isBoundedUniformContinuousOn_stoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg
  have hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Icc 0 T) := hV_buc.continuousOn
  have hV_cont_Ico : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Ico 0 T) :=
    hV_cont.mono (Set.prod_mono Subset.rfl Set.Ico_subset_Icc_self)
  refine ⟨hV_cont, ⟨hV_cont_Ico, ?_⟩, ⟨hV_cont_Ico, ?_⟩, fun x ↦ stoppingValue_terminal hA_ne x⟩
  · intro x₀ _ t₀ ht₀ φ hφ hmax
    refine max_le (sub_nonpos.mpr (stoppingValue_le_obstacle hA_ne ht₀.1 ht₀.2.le
      hℓ_nonneg hψ_nonneg)) ?_
    have hfx_cont : ContinuousOn (fun a ↦ f x₀ a) A :=
      hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha ↦ ⟨trivial, ha⟩
    have hℓx_cont : ContinuousOn (fun a ↦ ℓ x₀ a t₀) A :=
      hℓ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun _ ha ↦ ⟨trivial, ha, ht₀.1, ht₀.2.le⟩
    suffices hH : stoppingHamiltonian A f ℓ x₀ t₀ (gradient (fun x ↦ φ x t₀) x₀) ≤
        deriv (fun t ↦ φ x₀ t) t₀ - «λ» * V x₀ t₀ by linarith
    rw [stoppingHamiltonian_le_iff hA_comp hA_ne hfx_cont hℓx_cont]
    intro a ha
    let y := trajectory f T x₀ t₀ (constControl a)
    have hy_cont := continuousOn_trajectory (x := x₀) hf_cont hf_bdd hf_lip ht₀.1 ht₀.2.le
      (constControl_mem_admissibleControls ha)
    let g (s : ℝ) : ℝ := Real.exp (-«λ» * (s - t₀)) * ℓ (y s) a s
    have hg_cont : ContinuousOn g (Set.Icc t₀ T) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
        (hℓ_cont.comp (hy_cont.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun s hs ↦ ⟨trivial, ha, ht₀.1.trans hs.1, hs.2⟩)
    let gMap : C(Set.Icc t₀ T, ℝ) :=
      ⟨Set.domRestrict (Set.Icc t₀ T) g, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
    let gExt : ℝ → ℝ := IccExtend ht₀.2.le gMap
    have hgExt_t₀ : gExt t₀ = ℓ x₀ a t₀ := by
      have h1 := IccExtend_of_mem ht₀.2.le gMap (left_mem_Icc.mpr ht₀.2.le)
      change gExt t₀ = g t₀ at h1; simp [h1, g, y, trajectory_initial]
    have hd_int : HasDerivAt (fun r ↦ ∫ s in t₀..r, gExt s) (ℓ x₀ a t₀) t₀ := by
      have h0 : HasDerivAt (fun u ↦ ∫ s in t₀..u, gExt s) (gExt t₀) t₀ :=
        (gMap.continuous.Icc_extend'.integral_hasStrictDerivAt t₀ t₀).hasDerivAt
      rwa [hgExt_t₀] at h0
    have hd_y := hasDerivWithinAt_trajectory_constControl_Ici (x := x₀)
      hf_cont hf_bdd hf_lip ht₀.1 ht₀.2 ha
    let γ : ℝ → Euc d × ℝ := fun s ↦ (y s, s)
    have hpair_d : HasDerivWithinAt γ (f x₀ a, (1 : ℝ)) (Set.Ici t₀) t₀ :=
      hd_y.prodMk (hasDerivAt_id t₀).hasDerivWithinAt
    have hd_φ : HasDerivWithinAt (fun s ↦ φ (y s) s)
        (fderiv ℝ (Function.uncurry φ) (x₀, t₀) (f x₀ a, 1)) (Set.Ici t₀) t₀ := by
      have hy0 : y t₀ = x₀ := trajectory_initial f T x₀ t₀ (constControl a)
      have hfd0 : HasFDerivAt (Function.uncurry φ)
          (fderiv ℝ (Function.uncurry φ) (x₀, t₀)) (γ t₀) := by
        change HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (x₀, t₀)) (y t₀, t₀)
        rw [hy0]; exact (hφ.differentiableAt (by simp)).hasFDerivAt
      exact hfd0.comp_hasDerivWithinAt (x := t₀) hpair_d
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (-«λ» * (s - t₀))) (-«λ») t₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -«λ» * (s - t₀)) (-«λ») t₀ := by
        simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul (-«λ»)
      have h2 := (Real.hasDerivAt_exp (-«λ» * (t₀ - t₀))).comp t₀ h1
      simpa [Function.comp_def] using h2
    let hSeq (n : ℕ) : ℝ := (T - t₀) / ((n : ℝ) + 2)
    have hh_pos (n : ℕ) : 0 < hSeq n := div_pos (sub_pos.mpr ht₀.2) (by positivity)
    have hh_lim : Tendsto hSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let sSeq (n : ℕ) : ℝ := t₀ + hSeq n
    have hs_Ioo (n : ℕ) : sSeq n ∈ Set.Ioo t₀ T := ⟨by linarith [hh_pos n], by
      have hle : hSeq n ≤ (T - t₀) / 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀.2.le)
        zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [sub_pos.mpr ht₀.2]⟩
    have hs_lim : Tendsto sSeq atTop (𝓝 t₀) := by simpa using tendsto_const_nhds.add hh_lim
    have hy_lim : Tendsto (fun n ↦ y (sSeq n)) atTop (𝓝 x₀) := by
      have hy0 : y t₀ = x₀ := trajectory_initial f T x₀ t₀ (constControl a)
      have hc := (hy_cont t₀ (left_mem_Icc.mpr ht₀.2.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hs_Ioo n)))
      change Tendsto (fun n ↦ y (sSeq n)) atTop (𝓝 (y t₀)) at hc
      rwa [hy0] at hc
    have hV_lim : Tendsto (fun n ↦ V (y (sSeq n)) (sSeq n)) atTop (𝓝 (V x₀ t₀)) := by
      have hc := (hV_cont (x₀, t₀) ⟨trivial, ht₀.1, ht₀.2.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.univ ×ˢ Set.Icc 0 T)
          _ (hy_lim.prodMk_nhds hs_lim)
          (.of_forall fun n ↦ ⟨trivial, ht₀.1.trans (hs_Ioo n).1.le, (hs_Ioo n).2.le⟩))
      exact hc
    have hev_max : ∀ᶠ n in atTop,
        V (y (sSeq n)) (sSeq n) - φ (y (sSeq n)) (sSeq n) ≤ V x₀ t₀ - φ x₀ t₀ :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.univ ×ˢ Set.Ico 0 T)
        _ (hy_lim.prodMk_nhds hs_lim)
        (.of_forall fun n ↦ ⟨trivial, ht₀.1.trans (hs_Ioo n).1.le, (hs_Ioo n).2⟩)).eventually
        hmax
    have hslope_φ : Tendsto (fun n ↦ (hSeq n)⁻¹ * (φ (y (sSeq n)) (sSeq n) - φ x₀ t₀)) atTop
        (𝓝 (fderiv ℝ (Function.uncurry φ) (x₀, t₀) (f x₀ a, 1))) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp hd_φ).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.Ici t₀ \ {t₀})
          _ hs_lim (.of_forall fun n ↦ ⟨(hs_Ioo n).1.le, (hs_Ioo n).1.ne'⟩))).congr fun n ↦ by
        simp only [Function.comp_apply, slope_def_field, div_eq_inv_mul, sSeq, add_sub_cancel_left,
          y, trajectory_initial]
    have hs_nhdsNE : Tendsto sSeq atTop (𝓝[≠] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := {t₀}ᶜ) _ hs_lim
        (.of_forall fun n ↦ (hs_Ioo n).1.ne')
    have hslope_int : Tendsto (fun n ↦ (hSeq n)⁻¹ *
        ((∫ s in t₀..sSeq n, gExt s) - (∫ s in t₀..t₀, gExt s))) atTop (𝓝 (ℓ x₀ a t₀)) :=
      ((hd_int.tendsto_slope).comp hs_nhdsNE).congr fun n ↦ by
        simp only [Function.comp_apply, slope_def_field, div_eq_inv_mul, sSeq, add_sub_cancel_left]
    have hslope_exp : Tendsto (fun n ↦ (hSeq n)⁻¹ *
        (Real.exp (-«λ» * (sSeq n - t₀)) - 1)) atTop (𝓝 (-«λ»)) :=
      ((hd_exp.tendsto_slope).comp hs_nhdsNE).congr fun n ↦ by
        simp only [Function.comp_apply, slope_def_field, div_eq_inv_mul, sSeq, add_sub_cancel_left,
          sub_self, mul_zero, Real.exp_zero]
    have hlim_nn := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hslope_φ.add hslope_int).add (hslope_exp.mul hV_lim)) (by
        filter_upwards [hev_max] with n hmax_n
        have hdpp := stoppingValue_le_integral_add_stoppingValue (x := x₀) («λ» := «λ»)
          hA_ne ht₀.1 (hs_Ioo n).1.le (hs_Ioo n).2.le hf_cont hf_bdd hf_lip
          hℓ_cont hℓ_bdd hℓ_nonneg hψ_nonneg (constControl_mem_admissibleControls ha)
        have hint_eq : (∫ s in t₀..sSeq n, Real.exp (-«λ» * (s - t₀)) *
            ℓ (y s) (constControl a s) s) = ∫ s in t₀..sSeq n, gExt s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (hs_Ioo n).1.le] at hs
          have h1 := IccExtend_of_mem ht₀.2.le gMap ⟨hs.1, hs.2.trans (hs_Ioo n).2.le⟩
          change gExt s = g s at h1; simp [h1, g]
        rw [hint_eq] at hdpp
        simp only [intervalIntegral.integral_same, sub_zero]
        change V x₀ t₀ ≤ (∫ s in t₀..sSeq n, gExt s) +
          Real.exp (-«λ» * (sSeq n - t₀)) * V (y (sSeq n)) (sSeq n) at hdpp
        have hstep_nn : 0 ≤ (φ (y (sSeq n)) (sSeq n) - φ x₀ t₀) +
            (∫ s in t₀..sSeq n, gExt s) +
            (Real.exp (-«λ» * (sSeq n - t₀)) - 1) * V (y (sSeq n)) (sSeq n) := by
          linarith only [hmax_n, hdpp]
        have hprod_nn := mul_nonneg (inv_nonneg.mpr (hh_pos n).le) hstep_nn
        exact hprod_nn.trans_eq (by ring))
    rw [fderiv_uncurry_apply hφ (f x₀ a) 1, mul_one, real_inner_comm, neg_mul] at hlim_nn
    linarith only [hlim_nn]
  · intro x₀ _ t₀ ht₀ φ hφ hmin
    rcases (stoppingValue_le_obstacle hA_ne ht₀.1 ht₀.2.le hℓ_nonneg hψ_nonneg).eq_or_lt with
      heq | hlt
    · exact le_max_of_le_left (by change V x₀ t₀ - ψ x₀ t₀ ≥ 0; linarith)
    · refine le_max_of_le_right (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨t₀', ht₀'_pos, _, hdpp_eq⟩ := exists_pos_forall_stoppingValue_eq_sInf
        hT.le hlam hA_comp hA_ne hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg
        hψ_buc hψ_nonneg ⟨ht₀.1, ht₀.2.le⟩ hlt
      obtain ⟨L, hL, hlip⟩ := hf_lip
      obtain ⟨K_ℓ, _, hK_ℓ⟩ := exists_nonneg_bound_of_isBounded hℓ_bdd
      obtain ⟨ω_ℓ, hω0, hω_cont, hω_mono, hω_nn, hω_le⟩ :=
        (uniformContinuousInState_iff_exists_modulus hA_ne hT.le hℓ_bdd).mp hℓ_uc_x
      let M : ℝ := driftBound A f; have hM0 : 0 ≤ M := driftBound_nonneg A f
      let g_x : Euc d := gradient (fun x ↦ φ x t₀) x₀
      let d_t : ℝ := deriv (fun t ↦ φ x₀ t) t₀
      have hfd_φ : HasFDerivAt (Function.uncurry φ)
          (fderiv ℝ (Function.uncurry φ) (x₀, t₀)) (x₀, t₀) :=
        (hφ.differentiableAt (by simp)).hasFDerivAt
      let η_φ : ℝ := ε / (8 * (M + 1))
      obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := Metric.eventually_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hfd_φ.isLittleO (show 0 < η_φ by positivity))
      obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ :=
        Metric.continuousWithinAt_iff.mp hω_cont (ε / 8) (by positivity)
      have hℓ_uc_t : UniformContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
          ({x₀} ×ˢ A ×ˢ Set.Icc 0 T) :=
        ((isCompact_singleton (x := x₀)).prod
          (hA_comp.prod isCompact_Icc)).uniformContinuousOn_of_continuous
          (hℓ_cont.mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))
      obtain ⟨δ_ℓt, hδ_ℓt_pos, hδ_ℓt⟩ :=
        Metric.uniformContinuousOn_iff.mp hℓ_uc_t (ε / 8) (by positivity)
      obtain ⟨r_min, hr_min_pos, hr_min⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hmin
      obtain ⟨r_V, hr_V_pos, hr_V⟩ := Metric.continuousWithinAt_iff.mp
        (hV_cont (x₀, t₀) ⟨trivial, ht₀.1, ht₀.2.le⟩) (ε / (8 * («λ» + 1))) (by positivity)
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-«λ» * r)) (-«λ») 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -«λ» * r) (-«λ») 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-«λ»)
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-«λ» * 0)).comp 0 h1
      obtain ⟨r_exp, hr_exp_pos, hr_exp⟩ := Metric.eventually_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hexp_d.hasFDerivAt.isLittleO
          (show 0 < ε / (8 * (|V x₀ t₀| + 1)) by positivity))
      let r_all : ℝ := min (min r_min r_V) (min δ_φ (min δ_ℓt r_exp))
      have hr_all_pos : 0 < r_all :=
        lt_min (lt_min hr_min_pos hr_V_pos) (lt_min hδ_φ_pos (lt_min hδ_ℓt_pos hr_exp_pos))
      let C_h : ℝ := ‖g_x‖ * L * M + «λ» * K_ℓ + 1; have hC_h_pos : 0 < C_h := by positivity
      let h : ℝ := min (t₀' / 2) (min ((T - t₀) / 2)
        (min (r_all / (2 * (M + 1))) (min (δ_ω / (2 * (M + 1))) (ε / (8 * C_h)))))
      have hh_pos : 0 < h := lt_min (half_pos ht₀'_pos)
        (lt_min (half_pos (sub_pos.mpr ht₀.2))
          (lt_min (div_pos hr_all_pos (by positivity))
            (lt_min (div_pos hδ_ω_pos (by positivity)) (div_pos hε (by positivity)))))
      let ζ : ℝ := t₀ + h
      have hζ_Icc : ζ ∈ Set.Icc t₀ (t₀ + t₀') := ⟨by dsimp [ζ]; linarith, by
        have h1 : h ≤ t₀' / 2 := min_le_left _ _; dsimp [ζ]; linarith [half_lt_self ht₀'_pos]⟩
      have hζ_lt_T : ζ < T := by
        have h1 : h ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [ζ]; linarith [sub_pos.mpr ht₀.2]
      have hζ_T : ζ ≤ T := hζ_lt_T.le
      have hMh_lt : (M + 1) * h < r_all := by
        have h1 : h ≤ r_all / (2 * (M + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        calc (M + 1) * h ≤ (M + 1) * (r_all / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = r_all / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
          _ < r_all := half_lt_self hr_all_pos
      have hh_lt_r : h < r_all := by nlinarith
      rw [hdpp_eq ζ hζ_Icc] at hlt ⊢
      let S_ζ : Set ℝ := {v : ℝ | ∃ α ∈ admissibleControls A,
        v = (∫ s in t₀..ζ, Real.exp (-«λ» * (s - t₀)) *
              ℓ (trajectory f T x₀ t₀ α s) (α s) s) +
            Real.exp (-«λ» * (ζ - t₀)) * V (trajectory f T x₀ t₀ α ζ) ζ}
      have hS_ne : S_ζ.Nonempty := by
        obtain ⟨a₀, ha₀⟩ := hA_ne
        exact ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, rfl⟩
      have hS_bdd : BddBelow S_ζ := ⟨0, by
        rintro _ ⟨α, hα, rfl⟩
        exact add_nonneg (intervalIntegral.integral_nonneg hζ_Icc.1 fun s hs ↦
          mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht₀.1.trans hs.1)) _
            ⟨ht₀.1.trans hs.1, hs.2.trans hζ_T⟩))
          (mul_nonneg (Real.exp_nonneg _) (stoppingValue_nonneg (x := trajectory f T x₀ t₀ α ζ)
            («λ» := «λ») hA_ne (ht₀.1.trans hζ_Icc.1) hζ_T hℓ_nonneg hψ_nonneg))⟩
      obtain ⟨_, ⟨α, hα, rfl⟩, hdpp_α⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
        (by linarith [mul_pos hh_pos (by positivity : 0 < ε / 8)] :
          sInf S_ζ < sInf S_ζ + h * (ε / 8))
      let y := trajectory f T x₀ t₀ α
      have hy_step : ∀ s ∈ Set.Icc t₀ ζ, ‖y s - x₀‖ ≤ M * h := fun s hs ↦
        (norm_trajectory_sub_le (x := x₀) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht₀.1 ht₀.2.le hα
          ⟨hs.1, hs.2.trans hζ_T⟩).trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM0)
      have hyζ_dist : dist (y ζ, ζ) (x₀, t₀) < r_all := by
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, show ζ - t₀ = h by ring, abs_of_pos hh_pos]
        exact max_lt ((hy_step ζ ⟨hζ_Icc.1, le_rfl⟩).trans_lt (by nlinarith)) hh_lt_r
      have hloc_min : V x₀ t₀ - φ x₀ t₀ ≤ V (y ζ) ζ - φ (y ζ) ζ :=
        hr_min ⟨Metric.mem_ball.mpr (hyζ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
          ⟨trivial, ht₀.1.trans hζ_Icc.1, hζ_lt_T⟩⟩
      have hφ_taylor : inner ℝ g_x (y ζ - x₀) + d_t * h - (ε / 8) * h ≤ φ (y ζ) ζ - φ x₀ t₀ := by
        have hrem := hδ_φ (hyζ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hdiff_eq : ((y ζ, ζ) - (x₀, t₀) : Euc d × ℝ) = (y ζ - x₀, h) := by ext <;> simp [ζ]
        rw [hdiff_eq, fderiv_uncurry_apply hφ (y ζ - x₀) h] at hrem
        have hnorm_prod : ‖(y ζ - x₀, h)‖ ≤ (M + 1) * h := by
          rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hh_pos]
          exact max_le ((hy_step ζ ⟨hζ_Icc.1, le_rfl⟩).trans (by nlinarith)) (by nlinarith)
        have hη_bound : η_φ * ‖(y ζ - x₀, h)‖ ≤ (ε / 8) * h :=
          (mul_le_mul_of_nonneg_left hnorm_prod (by positivity)).trans_eq
            (by dsimp [η_φ]; field_simp [show M + 1 ≠ 0 by positivity])
        have hrem' : |φ (y ζ) ζ - φ x₀ t₀ - (inner ℝ g_x (y ζ - x₀) + d_t * h)| ≤
            η_φ * ‖(y ζ - x₀, h)‖ := by
          simpa only [Function.uncurry, Real.norm_eq_abs] using hrem
        linarith only [(abs_le.mp hrem').1, hη_bound]
      have hcara := isCaratheodoryLipschitzOn_control ht₀.1 ht₀.2.le hf_cont hf_bdd hL.le hlip hα
      have hint_f : IntervalIntegrable (fun s ↦ f (y s) (α s)) volume t₀ ζ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hζ_Icc.1).mpr
          ((hcara.integrableOn_comp (continuousOn_trajectory (x := x₀) hf_cont hf_bdd
            ⟨L, hL, hlip⟩ ht₀.1 ht₀.2.le hα)).mono_set (Icc_subset_Icc_right hζ_T))
      have hinner_eq : inner ℝ g_x (y ζ - x₀) = ∫ s in t₀..ζ, inner ℝ g_x (f (y s) (α s)) := by
        have hy_int := trajectory_eq_add_intervalIntegral (x := x₀) hf_cont hf_bdd ⟨L, hL, hlip⟩
          ht₀.1 ht₀.2.le hα ζ ⟨hζ_Icc.1, hζ_T⟩
        rw [show y ζ - x₀ = ∫ s in t₀..ζ, f (y s) (α s) by
          change trajectory f T x₀ t₀ α ζ - x₀ = _; rw [hy_int]; abel]
        simpa [innerSL_apply_apply] using ((innerSL ℝ g_x).intervalIntegral_comp_comm hint_f).symm
      have hint_cost := (intervalIntegrable_iff_integrableOn_Icc_of_le hζ_Icc.1).mpr
        ((integrableOn_discounted_cost (x := x₀) («λ» := «λ») ht₀.1 ht₀.2.le
          hf_cont hf_bdd ⟨L, hL, hlip⟩ hℓ_cont hℓ_bdd hα).mono_set (Icc_subset_Icc_right hζ_T))
      have hint_inner : IntervalIntegrable (fun s ↦ inner ℝ g_x (f (y s) (α s))) volume t₀ ζ :=
        ⟨(innerSL ℝ g_x).integrable_comp hint_f.1, (innerSL ℝ g_x).integrable_comp hint_f.2⟩
      have hsum_int := intervalIntegral.integral_mono_on
        (f := fun _ ↦ -stoppingHamiltonian A f ℓ x₀ t₀ g_x -
          (‖g_x‖ * L * M * h + «λ» * K_ℓ * h + ε / 8 + ε / 8))
        (g := fun s ↦ Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s + inner ℝ g_x (f (y s) (α s)))
        hζ_Icc.1 intervalIntegrable_const (hint_cost.add hint_inner) fun s hs ↦ by
        have hs_0T : s ∈ Set.Icc 0 T := ⟨ht₀.1.trans hs.1, hs.2.trans hζ_T⟩
        have hαs : α s ∈ A := hα.2 hs_0T.1
        have hfx_cont : ContinuousOn (fun a ↦ f x₀ a) A :=
          hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun _ ha ↦ ⟨trivial, ha⟩
        have hℓx_cont : ContinuousOn (fun a ↦ ℓ x₀ a t₀) A :=
          hℓ_cont.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun _ ha ↦ ⟨trivial, ha, ht₀.1, ht₀.2.le⟩
        have hH_le :=
          le_stoppingHamiltonian (x := x₀) (t := t₀) (ξ := g_x) hA_comp hfx_cont hℓx_cont hαs
        rw [real_inner_comm] at hH_le
        have hf_lip_s : inner ℝ g_x (f x₀ (α s)) - inner ℝ g_x (f (y s) (α s)) ≤
            ‖g_x‖ * L * M * h := by
          rw [← inner_sub_right]
          exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
            ((hlip _ _ _ hαs).trans (mul_le_mul_of_nonneg_left
              (by simpa [norm_sub_rev] using hy_step s hs) hL.le))
            (norm_nonneg _)).trans_eq (by ring))
        have hexp_s : ℓ (y s) (α s) s - Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s ≤
            «λ» * K_ℓ * h := by
          have hsub_nn : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1
          have hsub_le : s - t₀ ≤ h := by dsimp [ζ] at hs; linarith [hs.2]
          have h1 : 1 - Real.exp (-«λ» * (s - t₀)) ≤ «λ» * (s - t₀) := by
            rw [neg_mul]
            exact one_sub_exp_neg_le (mul_nonneg hlam hsub_nn)
          have hℓ_le_K : ℓ (y s) (α s) s ≤ K_ℓ :=
            (le_abs_self _).trans (hK_ℓ (y s, α s, s) ⟨trivial, hαs, hs_0T⟩)
          have hK_nn : 0 ≤ K_ℓ := (hℓ_nonneg _ _ hαs _ hs_0T).trans hℓ_le_K
          have hprod := mul_le_mul h1 hℓ_le_K (hℓ_nonneg _ _ hαs _ hs_0T) (mul_nonneg hlam hsub_nn)
          have h2 : («λ» * (s - t₀)) * K_ℓ ≤ «λ» * K_ℓ * h := by
            calc («λ» * (s - t₀)) * K_ℓ = «λ» * K_ℓ * (s - t₀) := by ring
              _ ≤ «λ» * K_ℓ * h := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hlam hK_nn)
          linarith [show (1 - Real.exp (-«λ» * (s - t₀))) * ℓ (y s) (α s) s =
            ℓ (y s) (α s) s - Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s by ring]
        have hℓ_x_close : ℓ x₀ (α s) s - ℓ (y s) (α s) s ≤ ε / 8 := by
          have hMh_nn : 0 ≤ M * h := mul_nonneg hM0 hh_pos.le
          have h1 := ((le_abs_self _).trans (hω_le x₀ (y s) (α s) hαs s hs_0T)).trans
            (hω_mono (norm_nonneg _) hMh_nn (by simpa [norm_sub_rev] using hy_step s hs))
          have hMh_ω : dist (M * h) 0 < δ_ω := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hMh_nn]
            have h1' : h ≤ δ_ω / (2 * (M + 1)) := (min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            calc M * h ≤ (M + 1) * (δ_ω / (2 * (M + 1))) := by
                  nlinarith [mul_le_mul_of_nonneg_left h1' (show 0 ≤ M + 1 by positivity)]
              _ = δ_ω / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
              _ < δ_ω := half_lt_self hδ_ω_pos
          have h3 := hδ_ω hMh_nn hMh_ω
          rw [hω0, Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn _ hMh_nn)] at h3; linarith
        have hℓ_t_close : ℓ x₀ (α s) t₀ - ℓ x₀ (α s) s ≤ ε / 8 := by
          have hd_t : dist (x₀, α s, t₀) (x₀, α s, s) < δ_ℓt := by
            rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
              max_eq_right dist_nonneg, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact (by linarith [hs.2] : s - t₀ ≤ h).trans_lt (hh_lt_r.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          have h := hδ_ℓt (x₀, α s, t₀) ⟨rfl, hαs, ht₀.1, ht₀.2.le⟩
            (x₀, α s, s) ⟨rfl, hαs, hs_0T⟩ hd_t
          rw [Real.dist_eq] at h; exact (abs_lt.mp h).2.le
        linarith
      rw [intervalIntegral.integral_add hint_cost hint_inner, intervalIntegral.integral_const,
        smul_eq_mul, add_sub_cancel_left t₀ h] at hsum_int
      have hV_close : |V (y ζ) ζ - V x₀ t₀| < ε / (8 * («λ» + 1)) := by
        simpa [Real.dist_eq, Function.uncurry] using hr_V ⟨trivial, ht₀.1.trans hζ_Icc.1, hζ_T⟩
          (hyζ_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hexp_lin : |Real.exp (-«λ» * h) - 1 - (-«λ») * h| ≤
          (ε / (8 * (|V x₀ t₀| + 1))) * h := by
        have h1 := hr_exp (show dist h 0 < r_exp by
          rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
          exact hh_lt_r.trans_le ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
        simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
          Real.norm_eq_abs, abs_of_pos hh_pos, mul_zero, Real.exp_zero] at h1
        simpa [sub_neg_eq_add, mul_comm] using h1
      have hV_sInf : V x₀ t₀ = sInf S_ζ := hdpp_eq ζ hζ_Icc
      change (∫ s in t₀..ζ, Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s) +
        Real.exp (-«λ» * (ζ - t₀)) * V (y ζ) ζ < sInf S_ζ + h * (ε / 8) at hdpp_α
      rw [add_sub_cancel_left t₀ h] at hdpp_α
      change h * (-stoppingHamiltonian A f ℓ x₀ t₀ g_x -
        (‖g_x‖ * L * M * h + «λ» * K_ℓ * h + ε / 8 + ε / 8)) ≤
        (∫ s in t₀..ζ, Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s) +
        ∫ s in t₀..ζ, inner ℝ g_x (f (y s) (α s)) at hsum_int
      set v₀ : ℝ := V x₀ t₀
      set v₁ : ℝ := V (y ζ) ζ
      set Ic : ℝ := ∫ s in t₀..ζ, Real.exp (-«λ» * (s - t₀)) * ℓ (y s) (α s) s
      set Ii : ℝ := ∫ s in t₀..ζ, inner ℝ g_x (f (y s) (α s))
      clear_value v₀ v₁ Ic Ii
      have hdisc_bound : Real.exp (-«λ» * h) * v₁ - v₁ ≥ (-«λ» * v₀ - ε / 4) * h := by
        have hdecomp : Real.exp (-«λ» * h) * v₁ - v₁ =
            (Real.exp (-«λ» * h) - 1 - (-«λ») * h) * v₀ + (-«λ» * h) * v₀ +
            (Real.exp (-«λ» * h) - 1) * (v₁ - v₀) := by ring
        have ht1 : -(ε / 8) * h ≤ (Real.exp (-«λ» * h) - 1 - (-«λ») * h) * v₀ := by
          have hmul_eq : ((ε / (8 * (|v₀| + 1))) * h) * (|v₀| + 1) = (ε / 8) * h := by
            field_simp [show |v₀| + 1 ≠ 0 by positivity]
          have habs : |(Real.exp (-«λ» * h) - 1 - (-«λ») * h) * v₀| ≤ (ε / 8) * h := by
            rw [abs_mul]
            exact (mul_le_mul hexp_lin (le_add_of_nonneg_right zero_le_one)
              (abs_nonneg v₀) (by positivity)).trans_eq hmul_eq
          linarith only [(abs_le.mp habs).1]
        have ht3 : -(ε / 8) * h ≤ (Real.exp (-«λ» * h) - 1) * (v₁ - v₀) := by
          have hexp_1 : |Real.exp (-«λ» * h) - 1| ≤ («λ» + 1) * h := by
            have habs := abs_exp_neg_sub_exp_neg_le le_rfl (mul_nonneg hlam hh_pos.le)
            rw [neg_zero, Real.exp_zero, abs_sub_comm, zero_sub, abs_neg,
              abs_of_nonneg (mul_nonneg hlam hh_pos.le), ← neg_mul] at habs
            exact habs.trans (by linarith only [hh_pos])
          have hmul_eq : ((«λ» + 1) * h) * (ε / (8 * («λ» + 1))) = (ε / 8) * h := by
            field_simp [show «λ» + 1 ≠ 0 by positivity]
          have habs : |(Real.exp (-«λ» * h) - 1) * (v₁ - v₀)| ≤ (ε / 8) * h := by
            rw [abs_mul]
            exact (mul_le_mul hexp_1 hV_close.le (abs_nonneg (v₁ - v₀)) (by positivity)).trans_eq
              hmul_eq
          linarith only [(abs_le.mp habs).1]
        rw [hdecomp]; linarith only [ht1, ht3]
      have hCh_bound : (‖g_x‖ * L * M + «λ» * K_ℓ) * h ≤ ε / 8 := by
        have h1 : h ≤ ε / (8 * C_h) := (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hmul_eq : C_h * (ε / (8 * C_h)) = ε / 8 := by field_simp [hC_h_pos.ne']
        exact (mul_le_mul (by dsimp [C_h]; linarith) h1 hh_pos.le hC_h_pos.le).trans_eq hmul_eq
      have hCh_bound2 : h * (‖g_x‖ * L * M * h + «λ» * K_ℓ * h) ≤ h * (ε / 8) := by
        calc h * (‖g_x‖ * L * M * h + «λ» * K_ℓ * h) =
              ((‖g_x‖ * L * M + «λ» * K_ℓ) * h) * h := by ring
          _ ≤ (ε / 8) * h := mul_le_mul_of_nonneg_right hCh_bound hh_pos.le
          _ = h * (ε / 8) := by ring
      suffices 0 ≤ -d_t + «λ» * v₀ + stoppingHamiltonian A f ℓ x₀ t₀ g_x + ε by
        change 0 ≤ -d_t + «λ» * sInf S_ζ + stoppingHamiltonian A f ℓ x₀ t₀ g_x + ε
        rwa [← hV_sInf]
      have hring_s : h * (-stoppingHamiltonian A f ℓ x₀ t₀ g_x -
          (‖g_x‖ * L * M * h + «λ» * K_ℓ * h + ε / 8 + ε / 8)) =
          h * (-stoppingHamiltonian A f ℓ x₀ t₀ g_x) -
            h * (‖g_x‖ * L * M * h + «λ» * K_ℓ * h) - h * (ε / 8) - h * (ε / 8) := by ring
      rw [hring_s] at hsum_int
      have hrem_nn : 0 ≤ h * ε - (h * (ε / 8) + h * (ε / 8) + h * (ε / 8) +
          (ε / 8) * h + (ε / 4) * h + (ε / 8) * h) := by
        rw [show h * ε - (h * (ε / 8) + h * (ε / 8) + h * (ε / 8) +
          (ε / 8) * h + (ε / 4) * h + (ε / 8) * h) = h * (ε / 8) by ring]
        exact mul_nonneg hh_pos.le (by linarith only [hε])
      have hmul_pos : 0 ≤ h * (-d_t + «λ» * v₀ + stoppingHamiltonian A f ℓ x₀ t₀ g_x + ε) := by
        have hlin : h * (-d_t + «λ» * v₀ + stoppingHamiltonian A f ℓ x₀ t₀ g_x + ε) =
            (h * ε - (h * (ε / 8) + h * (ε / 8) + h * (ε / 8) + (ε / 8) * h + (ε / 4) * h +
              (ε / 8) * h)) +
            ((v₁ - φ (y ζ) ζ) - (v₀ - φ x₀ t₀)) +
            (φ (y ζ) ζ - φ x₀ t₀ - (inner ℝ g_x (y ζ - x₀) + d_t * h - (ε / 8) * h)) +
            (Real.exp (-«λ» * h) * v₁ - v₁ - (-«λ» * v₀ - ε / 4) * h) +
            ((sInf S_ζ + h * (ε / 8)) - (Ic + Real.exp (-«λ» * h) * v₁)) +
            ((Ic + Ii) - (h * (-stoppingHamiltonian A f ℓ x₀ t₀ g_x) -
              h * (‖g_x‖ * L * M * h + «λ» * K_ℓ * h) - h * (ε / 8) - h * (ε / 8))) +
            (h * (ε / 8) - h * (‖g_x‖ * L * M * h + «λ» * K_ℓ * h)) := by
          rw [← hinner_eq, ← hV_sInf]; ring
        rw [hlin]
        linarith only [hrem_nn, hloc_min, hφ_taylor, hdisc_bound, hdpp_α, hsum_int, hCh_bound2]
      exact nonneg_of_mul_nonneg_right hmul_pos hh_pos

end ViscosityExistence

end Papers.arxiv_2012_07705
