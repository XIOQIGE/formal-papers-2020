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

public import «Papers».arxiv_2012_07705.OptimalStopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscosity Uniqueness and Optimal Stopping Realization (Theorem 2.3)

Formalization of Theorem 2.3 (`\label{unicmodo1}`, lines 933–1013) of Bagagiolo, Festa, and
Marzufero (`arXiv:2012.07705`) for the finite-horizon time-dependent optimal stopping problem:
1. **Viscosity uniqueness (`eq_stoppingValue_of_isStoppingHJViscositySolution`)**:
   every bounded uniformly continuous viscosity solution `u` of `\eqref{VIOT}` agrees with the
   value function `V = stoppingValue A f ℓ ψ T «λ»` on `\mathbb{R}^d \times [0, T]`.
2. **Optimal stopping time representation
   (`isStoppingHJViscositySolution_eq_sInf_optimalStoppingTime`)**:
   for every `(x, t) \in \mathbb{R}^d \times [0, T]`,
   $$u(x, t) = \inf_{\alpha \in \mathcal{A}} J(x, t, \alpha, \tau^*_{(x, t)}(\alpha)) = V(x, t),$$
   where `\tau^*_{(x, t)}(\alpha) = optimalStoppingTime f ψ u T x t α` (`\eqref{star}`).

3. **Intended-domain 1D viscosity benchmarks**:
   `isStoppingHJViscositySolution_zero_linearObstacle` and
   `not_isStoppingHJSubsolutionOn_linearObstacle`.

## Main declarations

* `eq_stoppingValue_of_isStoppingHJViscositySolution`
* `stoppingValue_eq_sInf_optimalStoppingTime`
* `isStoppingHJViscositySolution_eq_sInf_optimalStoppingTime`
* `isStoppingHJViscositySolution_zero_linearObstacle`
* `not_isStoppingHJSubsolutionOn_linearObstacle`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2.3):
* Theorem 2.3 (`\label{unicmodo1}`, lines 933–1013):
  `eq_stoppingValue_of_isStoppingHJViscositySolution`,
  `stoppingValue_eq_sInf_optimalStoppingTime`, and
  `isStoppingHJViscositySolution_eq_sInf_optimalStoppingTime`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

section OptimalStoppingUniqueness

variable {d m : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
  {ℓ : Euc d → Euc m → ℝ → ℝ} {ψ : Euc d → ℝ → ℝ} {T «λ» : ℝ}

private lemma exists_nonneg_bound_of_isBounded' {α' : Type*} {S : Set α'} {g : α' → ℝ}
    (hg : Bornology.IsBounded (g '' S)) : ∃ K ≥ 0, ∀ z ∈ S, |g z| ≤ K := by
  obtain ⟨R, hR⟩ := hg.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
  have hm := hR (Set.mem_image_of_mem g hz)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left R 0)

private lemma one_sub_exp_neg_le' (a : ℝ) : 1 - Real.exp (-a) ≤ a := by
  have h1 : Real.exp (-a) ≥ 1 - a := by linarith only [Real.add_one_le_exp (-a)]
  linarith only [h1]

private lemma exp_mul_sub_le' {a u v δ : ℝ} (ha : 0 ≤ a) (huv : u - v ≤ δ) (hδ : 0 ≤ δ) :
    Real.exp (-a) * (u - v) ≤ δ := by
  rcases le_or_gt (u - v) 0 with hle0 | hgt0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hle0).trans hδ
  · exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [ha])) huv hgt0.le
      zero_le_one).trans_eq (one_mul _)

/-- Uniform positive Bellman-window lower bound on any region where `T - s ≥ τ₀ > 0` and
`ψ z s - V z s ≥ η₀ > 0`. -/
private lemma exists_pos_uniform_bellman_step
    (_hT : 0 < T) (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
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
    {η₀ τ₀ : ℝ} (hη₀ : 0 < η₀) (hτ₀ : 0 < τ₀) :
    ∃ c > 0, ∀ (z : Euc d) (s : ℝ), s ∈ Set.Icc 0 T → τ₀ ≤ T - s →
      η₀ ≤ ψ z s - stoppingValue A f ℓ ψ T «λ» z s →
      s + c ≤ T ∧
        stoppingValue A f ℓ ψ T «λ» z s =
          sInf {v : ℝ | ∃ α ∈ admissibleControls A,
            v = (∫ r in s..(s + c), Real.exp (-«λ» * (r - s)) *
                  ℓ (trajectory f T z s α r) (α r) r) +
                Real.exp (-«λ» * ((s + c) - s)) *
                  stoppingValue A f ℓ ψ T «λ» (trajectory f T z s α (s + c)) (s + c)} := by
  let V := stoppingValue A f ℓ ψ T «λ»
  obtain ⟨K_ψ, _, hK_ψ⟩ := exists_nonneg_bound_of_isBounded' hψ_buc.1
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ :=
    Metric.uniformContinuousOn_iff.mp hψ_buc.2 (η₀ / 4) (by positivity)
  let M : ℝ := driftBound A f; have hM0 : 0 ≤ M := driftBound_nonneg A f
  let c : ℝ := min (τ₀ / 2)
    (min (δ_ψ / (M + 1)) (min (δ_ψ / 2) (η₀ / (4 * («λ» * K_ψ + 1)))))
  have hc_pos : 0 < c := lt_min (half_pos hτ₀)
    (lt_min (div_pos hδ_ψ_pos (by positivity))
      (lt_min (half_pos hδ_ψ_pos) (div_pos hη₀ (by positivity))))
  refine ⟨c, hc_pos, fun z s hs hTs hη_ge ↦ ?_⟩
  have hsc_T : s + c ≤ T := by
    have h1 : c ≤ τ₀ / 2 := min_le_left _ _; linarith only [h1, hTs, hτ₀]
  refine ⟨hsc_T, ?_⟩
  let ζ := s + c
  let S_ζ : Set ℝ := {v : ℝ | ∃ α ∈ admissibleControls A,
    v = (∫ r in s..ζ, Real.exp (-«λ» * (r - s)) * ℓ (trajectory f T z s α r) (α r) r) +
        Real.exp (-«λ» * (ζ - s)) * V (trajectory f T z s α ζ) ζ}
  have hS_ne : S_ζ.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    exact ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, rfl⟩
  have hS_bdd : BddBelow S_ζ := ⟨0, by
    rintro _ ⟨α, hα, rfl⟩
    exact add_nonneg (intervalIntegral.integral_nonneg (by linarith only [hc_pos]) fun r hr ↦
      mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (hs.1.trans hr.1)) _
        ⟨hs.1.trans hr.1, hr.2.trans hsc_T⟩))
      (mul_nonneg (Real.exp_nonneg _) (stoppingValue_nonneg (x := trajectory f T z s α ζ)
        («λ» := «λ») hA_ne (by linarith only [hs.1, hc_pos]) hsc_T hℓ_nonneg hψ_nonneg))⟩
  refine le_antisymm (le_csInf hS_ne (by
    rintro _ ⟨α, hα, rfl⟩
    exact stoppingValue_le_integral_add_stoppingValue hA_ne hs.1 (by linarith only [hc_pos]) hsc_T
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hψ_nonneg hα))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let ε' : ℝ := min ε (η₀ / 2); have hε'_pos : 0 < ε' := lt_min hε (half_pos hη₀)
  obtain ⟨_, ⟨α, hα, τ, hτ, rfl⟩, hJ_near⟩ :=
    (csInf_lt_iff (bddBelow_stoppingCost hs.1 hs.2 hℓ_nonneg hψ_nonneg)
      (nonempty_stoppingCost hA_ne hs.2)).mp (by linarith only [hε'_pos] :
        V z s < V z s + ε')
  have hζ_le_τ : ζ ≤ τ := by
    by_contra hlt_ζ; push Not at hlt_ζ
    have hτ_sub : τ - s < c := by dsimp [ζ] at hlt_ζ; linarith only [hlt_ζ]
    have hint_nn : 0 ≤ ∫ r in s..τ, Real.exp (-«λ» * (r - s)) *
        ℓ (trajectory f T z s α r) (α r) r :=
      intervalIntegral.integral_nonneg hτ.1 fun r hr ↦
        mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (hs.1.trans hr.1)) _
          ⟨hs.1.trans hr.1, hr.2.trans hτ.2⟩)
    have hy_dist : ‖(z, s) - (trajectory f T z s α τ, τ)‖ < δ_ψ := by
      rw [Prod.norm_def]; dsimp only [Prod.fst_sub, Prod.snd_sub]; refine max_lt ?_ ?_
      · rw [norm_sub_rev]
        calc ‖trajectory f T z s α τ - z‖ ≤ (M + 1) * (τ - s) :=
              (norm_trajectory_sub_le (x := z) hf_cont hf_bdd hf_lip hs.1 hs.2 hα hτ).trans
                (by nlinarith [sub_nonneg.mpr hτ.1])
          _ < (M + 1) * c := mul_lt_mul_of_pos_left hτ_sub (by positivity)
          _ ≤ (M + 1) * (δ_ψ / (M + 1)) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
          _ = δ_ψ := by field_simp [show M + 1 ≠ 0 by positivity]
      · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        exact hτ_sub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (half_lt_self hδ_ψ_pos).le)))
    have hψ_close : ψ z s - ψ (trajectory f T z s α τ) τ < η₀ / 4 := by
      have h := hδ_ψ (z, s) ⟨trivial, hs⟩ (trajectory f T z s α τ, τ)
        ⟨trivial, hs.1.trans hτ.1, hτ.2⟩ (by simpa [dist_eq_norm] using hy_dist)
      rw [Real.dist_eq, Function.uncurry, Function.uncurry] at h; exact (abs_lt.mp h).2
    have hψz_le : ψ z s ≤ K_ψ := by
      have h := hK_ψ (z, s) ⟨trivial, hs⟩
      rwa [Function.uncurry, abs_of_nonneg (hψ_nonneg z s hs)] at h
    have hK_ψ0 : 0 ≤ K_ψ := (hψ_nonneg z s hs).trans hψz_le
    have hlin_ψ : («λ» * (τ - s)) * K_ψ ≤ («λ» * K_ψ + 1) * (τ - s) := by
      have h1 : («λ» * (τ - s)) * K_ψ = («λ» * K_ψ) * (τ - s) := by ring
      linarith [sub_nonneg.mpr hτ.1]
    have hexp_term : (1 - Real.exp (-«λ» * (τ - s))) * ψ z s < η₀ / 4 := by
      calc (1 - Real.exp (-«λ» * (τ - s))) * ψ z s ≤ («λ» * K_ψ + 1) * (τ - s) := by
            rw [neg_mul]
            exact (mul_le_mul (one_sub_exp_neg_le' («λ» * (τ - s))) hψz_le
              (hψ_nonneg z s hs) (mul_nonneg hlam (sub_nonneg.mpr hτ.1))).trans hlin_ψ
        _ < («λ» * K_ψ + 1) * c := mul_lt_mul_of_pos_left hτ_sub (by positivity)
        _ ≤ («λ» * K_ψ + 1) * (η₀ / (4 * («λ» * K_ψ + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
        _ = η₀ / 4 := by field_simp [show «λ» * K_ψ + 1 ≠ 0 by positivity]
    have hdecomp : ψ z s - Real.exp (-«λ» * (τ - s)) * ψ (trajectory f T z s α τ) τ =
        (1 - Real.exp (-«λ» * (τ - s))) * ψ z s +
          Real.exp (-«λ» * (τ - s)) * (ψ z s - ψ (trajectory f T z s α τ) τ) := by ring
    have hsecond : Real.exp (-«λ» * (τ - s)) * (ψ z s - ψ (trajectory f T z s α τ) τ) ≤ η₀ / 4 := by
      rw [neg_mul]
      exact exp_mul_sub_le' (mul_nonneg hlam (sub_nonneg.mpr hτ.1)) hψ_close.le (by positivity)
    have hJ_ge : ψ z s - η₀ / 2 < stoppingCost f ℓ ψ T «λ» z s α τ := by
      rw [stoppingCost_def]; linarith only [hint_nn, hexp_term, hdecomp, hsecond]
    have hε'_le : ε' ≤ η₀ / 2 := min_le_right _ _
    linarith only [hη_ge, hJ_near, hJ_ge, hε'_le]
  have hsplit := stoppingCost_split (ψ := ψ) (x := z) («λ» := «λ») hs.1
    (by linarith only [hc_pos]) hζ_le_τ hτ.2 hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα
  have hV_tail := stoppingValue_le_stoppingCost (f := f) (x := trajectory f T z s α ζ) («λ» := «λ»)
    (by linarith only [hs.1, hc_pos]) (hζ_le_τ.trans hτ.2) hℓ_nonneg hψ_nonneg hα ⟨hζ_le_τ, hτ.2⟩
  have hsInf_le := csInf_le hS_bdd ⟨α, hα, rfl⟩
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hmul_tail := mul_le_mul_of_nonneg_left hV_tail (Real.exp_nonneg (-«λ» * (ζ - s)))
  linarith only [hsInf_le, hsplit, hmul_tail, hJ_near, hε'_le_ε]

private lemma inv_two_pow_sum_lt (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1)) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hgeom : (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
      clear ih
      induction k with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]; ring
    rw [hgeom]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hpow : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    linarith only [hpos, hpow]

/-- **Theorem 2.3 (`\label{unicmodo1}`, Part 1 — Viscosity Uniqueness)**: Every bounded uniformly
continuous viscosity solution `u` of `\eqref{VIOT}` equals `V = stoppingValue A f ℓ ψ T «λ»` on
`\mathbb{R}^d \times [0, T]`. -/
theorem eq_stoppingValue_of_isStoppingHJViscositySolution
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
    (hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t)
    {u : Euc d → ℝ → ℝ}
    (hu_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hu_sol : IsStoppingHJViscositySolution A f ℓ ψ T «λ» u) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t = stoppingValue A f ℓ ψ T «λ» x t := by
  have hV_buc := isBoundedUniformContinuousOn_stoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg
  have hV_sol := isStoppingHJViscositySolution_stoppingValue hT hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg
  exact eq_of_isStoppingHJViscositySolution hT hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hψ_buc.2 hu_buc.1 hu_buc.2 hV_buc.1 hV_buc.2 hu_sol hV_sol

/-- **Theorem 2.3 (`\label{unicmodo1}`, Part 2 — Optimal Stopping Time Representation for `V`)**:
The optimal stopping value function `V = stoppingValue A f ℓ ψ T «λ»` is realized by stopping each
controlled trajectory at its first hitting time `\tau^*_{(x, t)}(\alpha)` (`\eqref{star}`). -/
theorem stoppingValue_eq_sInf_optimalStoppingTime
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
    (hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t)
    (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stoppingValue A f ℓ ψ T «λ» x t =
      sInf {v : ℝ | ∃ α ∈ admissibleControls A,
        v = stoppingCost f ℓ ψ T «λ» x t α
          (optimalStoppingTime f ψ (stoppingValue A f ℓ ψ T «λ») T x t α)} := by
  classical
  let V := stoppingValue A f ℓ ψ T «λ»
  change V x t = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
    v = stoppingCost f ℓ ψ T «λ» x t α (optimalStoppingTime f ψ V T x t α)}
  have hV_buc := isBoundedUniformContinuousOn_stoppingValue hT.le hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg
  have hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Icc 0 T) := hV_buc.continuousOn
  have hψ_cont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Icc 0 T) :=
    hψ_buc.continuousOn
  have hVT : ∀ z, V z T = ψ z T := fun z ↦ stoppingValue_terminal hA_ne z
  have hV_nn : ∀ z, ∀ s ∈ Set.Icc 0 T, 0 ≤ V z s :=
    fun z s hs ↦ stoppingValue_nonneg hA_ne hs.1 hs.2 hℓ_nonneg hψ_nonneg
  have hV_le_obs : ∀ z, ∀ s ∈ Set.Icc 0 T, V z s ≤ ψ z s :=
    fun z s hs ↦ stoppingValue_le_obstacle hA_ne hs.1 hs.2 hℓ_nonneg hψ_nonneg
  have hV_le_J : ∀ z, ∀ s ∈ Set.Icc 0 T, ∀ α ∈ admissibleControls A, ∀ τ ∈ Set.Icc s T,
      V z s ≤ stoppingCost f ℓ ψ T «λ» z s α τ :=
    fun z s hs α hα τ hτ ↦ stoppingValue_le_stoppingCost hs.1 hs.2 hℓ_nonneg hψ_nonneg hα hτ
  have hV_dpp_tail : ∀ z, ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc s T, ∀ α ∈ admissibleControls A,
      V z s ≤ (∫ r in s..u, Real.exp (-«λ» * (r - s)) * ℓ (trajectory f T z s α r) (α r) r) +
        Real.exp (-«λ» * (u - s)) * V (trajectory f T z s α u) u :=
    fun z s hs u hu α hα ↦ stoppingValue_le_integral_add_stoppingValue hA_ne hs.1 hu.1 hu.2
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hψ_nonneg hα
  have hstep_local : ∀ (z : Euc d) (s : ℝ), s ∈ Set.Icc 0 T → V z s < ψ z s →
      ∃ ζ ∈ Set.Ioc s T,
        V z s = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
          v = (∫ r in s..ζ, Real.exp (-«λ» * (r - s)) *
                ℓ (trajectory f T z s α r) (α r) r) +
              Real.exp (-«λ» * (ζ - s)) * V (trajectory f T z s α ζ) ζ} := by
    intro z s hs hlt_zs
    obtain ⟨t₀, ht₀_pos, ht₀_T, hbell⟩ := exists_pos_forall_stoppingValue_eq_sInf hT.le hlam
      hA_comp hA_ne hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hψ_buc hψ_nonneg hs hlt_zs
    exact ⟨s + t₀, ⟨by linarith only [ht₀_pos], ht₀_T⟩,
      hbell (s + t₀) ⟨by linarith only [ht₀_pos], by linarith only [ht₀_pos]⟩⟩
  have hbell_unif : ∀ (η₀ τ₀ : ℝ), 0 < η₀ → 0 < τ₀ →
      ∃ c > 0, ∀ (z : Euc d) (s : ℝ), s ∈ Set.Icc 0 T → τ₀ ≤ T - s →
        η₀ ≤ ψ z s - V z s →
        s + c ≤ T ∧
          V z s = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
            v = (∫ r in s..(s + c), Real.exp (-«λ» * (r - s)) *
                  ℓ (trajectory f T z s α r) (α r) r) +
                Real.exp (-«λ» * ((s + c) - s)) *
                  V (trajectory f T z s α (s + c)) (s + c)} :=
    fun η₀ τ₀ hη₀ hτ₀ ↦ exists_pos_uniform_bellman_step hT hlam hA_ne
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hψ_buc hψ_nonneg hη₀ hτ₀
  clear_value V
  obtain ⟨a₀, ha₀⟩ := hA_ne
  let S_star : Set ℝ := {v : ℝ | ∃ α ∈ admissibleControls A,
    v = stoppingCost f ℓ ψ T «λ» x t α (optimalStoppingTime f ψ V T x t α)}
  have hS_ne : S_star.Nonempty :=
    ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, rfl⟩
  have hS_bdd : BddBelow S_star := ⟨0, by
    rintro _ ⟨α, hα, rfl⟩
    have hτ := optimalStoppingTime_mem_Icc (x := x) ht.1 ht.2 hf_cont hf_bdd hf_lip
      hV_cont hψ_cont hVT hα
    exact stoppingCost_nonneg ht.1 hτ.1 hτ.2 hℓ_nonneg hψ_nonneg hα⟩
  refine le_antisymm (le_csInf hS_ne ?_) ?_
  · rintro _ ⟨α, hα, rfl⟩
    have hτ := optimalStoppingTime_mem_Icc (x := x) ht.1 ht.2 hf_cont hf_bdd hf_lip
      hV_cont hψ_cont hVT hα
    exact hV_le_J x t ht α hα _ hτ
  · rcases eq_or_lt_of_le (hV_le_obs x t ht) with heq | hlt
    · let α₀ := constControl a₀
      have hα₀ := constControl_mem_admissibleControls ha₀
      have hτ_le : optimalStoppingTime f ψ V T x t α₀ ≤ t := by
        rw [optimalStoppingTime_def]
        refine csInf_le ⟨t, fun _ h ↦ h.1.1⟩ ⟨⟨le_rfl, ht.2⟩, ?_⟩
        rw [trajectory_initial]; exact heq
      have hτ_eq : optimalStoppingTime f ψ V T x t α₀ = t :=
        le_antisymm hτ_le (optimalStoppingTime_mem_Icc (x := x) ht.1 ht.2 hf_cont hf_bdd hf_lip
          hV_cont hψ_cont hVT hα₀).1
      refine (csInf_le hS_bdd ⟨α₀, hα₀, rfl⟩).trans_eq ?_
      rw [hτ_eq, stoppingCost_self]; exact heq.symm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      -- Build a sequence of Bellman-near-optimal steps concatenated via `seqConcatControl`
      let StepState := {q : Euc d × ℝ // q.2 ∈ Set.Icc t T}
      have hex_next : ∀ (k : ℕ) (st : StepState),
          ∃ (st' : StepState) (αk : ℝ → Euc m),
            st.1.2 ≤ st'.1.2 ∧ αk ∈ admissibleControls A ∧
            st'.1.1 = trajectory f T st.1.1 st.1.2 αk st'.1.2 ∧
            (∫ r in st.1.2..st'.1.2, Real.exp (-«λ» * (r - st.1.2)) *
              ℓ (trajectory f T st.1.1 st.1.2 αk r) (αk r) r) +
              Real.exp (-«λ» * (st'.1.2 - st.1.2)) * V st'.1.1 st'.1.2 ≤
              V st.1.1 st.1.2 + ε * (1 / 2 : ℝ) ^ (k + 1) ∧
            (∀ (η₀ τ₀ c : ℝ), 0 < η₀ → 0 < τ₀ → 0 < c →
              (∀ (z : Euc d) (s : ℝ), s ∈ Set.Icc 0 T → τ₀ ≤ T - s →
                η₀ ≤ ψ z s - V z s →
                s + c ≤ T ∧
                  V z s = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
                    v = (∫ r in s..(s + c), Real.exp (-«λ» * (r - s)) *
                          ℓ (trajectory f T z s α r) (α r) r) +
                        Real.exp (-«λ» * ((s + c) - s)) *
                          V (trajectory f T z s α (s + c)) (s + c)}) →
              τ₀ ≤ T - st.1.2 → η₀ ≤ ψ st.1.1 st.1.2 - V st.1.1 st.1.2 →
              c / 2 ≤ st'.1.2 - st.1.2) := by
        intro k st
        rcases eq_or_lt_of_le (hV_le_obs st.1.1 st.1.2 ⟨ht.1.trans st.2.1, st.2.2⟩) with
          heq_st | hlt_st
        · refine ⟨st, constControl a₀, le_rfl, constControl_mem_admissibleControls ha₀,
            (trajectory_initial _ _ _ _ _).symm, ?_, ?_⟩
          · simp only [intervalIntegral.integral_same, sub_self, mul_zero, Real.exp_zero,
              zero_add, one_mul]
            have hpos : 0 ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by positivity
            linarith only [hpos]
          · intro η₀ _ _ hη₀ _ _ _ _ hη_ge
            linarith only [heq_st, hη₀, hη_ge]
        · -- Choose ζ > st.1.2 attaining the Bellman equation and sufficiently large
          let W : Set ℝ := {ζ ∈ Set.Ioc st.1.2 T |
            V st.1.1 st.1.2 = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
              v = (∫ r in st.1.2..ζ, Real.exp (-«λ» * (r - st.1.2)) *
                    ℓ (trajectory f T st.1.1 st.1.2 α r) (α r) r) +
                  Real.exp (-«λ» * (ζ - st.1.2)) *
                    V (trajectory f T st.1.1 st.1.2 α ζ) ζ}}
          obtain ⟨ζ₀, hζ₀⟩ := hstep_local st.1.1 st.1.2 ⟨ht.1.trans st.2.1, st.2.2⟩ hlt_st
          have hW_ne : W.Nonempty := ⟨ζ₀, hζ₀⟩
          have hW_bdd : BddAbove W := ⟨T, fun _ h ↦ h.1.2⟩
          let ζ_sup := sSup W
          have hζ_sup_gt : st.1.2 < ζ_sup := lt_of_lt_of_le hζ₀.1.1 (le_csSup hW_bdd hζ₀)
          have hζ_sup_le : ζ_sup ≤ T := csSup_le hW_ne fun _ h ↦ h.1.2
          obtain ⟨ζ, hζW, hζ_half⟩ := (lt_csSup_iff hW_bdd hW_ne).mp
            (show (st.1.2 + ζ_sup) / 2 < ζ_sup by linarith only [hζ_sup_gt])
          let S_ζ : Set ℝ := {v : ℝ | ∃ α ∈ admissibleControls A,
            v = (∫ r in st.1.2..ζ, Real.exp (-«λ» * (r - st.1.2)) *
                  ℓ (trajectory f T st.1.1 st.1.2 α r) (α r) r) +
                Real.exp (-«λ» * (ζ - st.1.2)) * V (trajectory f T st.1.1 st.1.2 α ζ) ζ}
          have hSζ_ne : S_ζ.Nonempty :=
            ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, rfl⟩
          have hSζ_bdd : BddBelow S_ζ := ⟨0, by
            rintro _ ⟨α, hα, rfl⟩
            exact add_nonneg (intervalIntegral.integral_nonneg hζW.1.1.le fun r hr ↦
              mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 ((ht.1.trans st.2.1).trans hr.1))
                _ ⟨(ht.1.trans st.2.1).trans hr.1, hr.2.trans hζW.1.2⟩))
              (mul_nonneg (Real.exp_nonneg _)
                (hV_nn _ ζ ⟨(ht.1.trans st.2.1).trans hζW.1.1.le, hζW.1.2⟩))⟩
          obtain ⟨_, ⟨αk, hαk, rfl⟩, hnear⟩ := (csInf_lt_iff hSζ_bdd hSζ_ne).mp (by
            have hpos : 0 < ε * (1 / 2 : ℝ) ^ (k + 1) := by positivity
            calc sInf S_ζ = V st.1.1 st.1.2 := hζW.2.symm
              _ < V st.1.1 st.1.2 + ε * (1 / 2 : ℝ) ^ (k + 1) := by linarith only [hpos])
          refine ⟨⟨(trajectory f T st.1.1 st.1.2 αk ζ, ζ),
            ⟨st.2.1.trans hζW.1.1.le, hζW.1.2⟩⟩, αk, hζW.1.1.le, hαk, rfl, hnear.le, ?_⟩
          intro η₀ τ₀ c _ _ hc_pos hbell_c hTs hη_ge
          have hmem_c : st.1.2 + c ∈ W :=
            ⟨⟨by linarith only [hc_pos], (hbell_c st.1.1 st.1.2
              ⟨ht.1.trans st.2.1, st.2.2⟩ hTs hη_ge).1⟩,
              (hbell_c st.1.1 st.1.2 ⟨ht.1.trans st.2.1, st.2.2⟩ hTs hη_ge).2⟩
          have hc_le_sup : st.1.2 + c ≤ ζ_sup := le_csSup hW_bdd hmem_c
          dsimp only
          linarith only [hc_le_sup, hζ_half]
      let seq : ℕ → StepState × (ℝ → Euc m) :=
        Nat.rec (⟨(x, t), ⟨le_rfl, ht.2⟩⟩, constControl a₀) fun k p ↦
          (Classical.choose (hex_next k p.1),
            Classical.choose (Classical.choose_spec (hex_next k p.1)))
      let st (k : ℕ) : StepState := (seq k).1
      let αs (k : ℕ) : ℝ → Euc m := (seq k).2
      have hst_spec (k : ℕ) :
          (st k).1.2 ≤ (st (k + 1)).1.2 ∧ αs (k + 1) ∈ admissibleControls A ∧
          (st (k + 1)).1.1 = trajectory f T (st k).1.1 (st k).1.2 (αs (k + 1)) (st (k + 1)).1.2 ∧
          (∫ r in (st k).1.2..(st (k + 1)).1.2, Real.exp (-«λ» * (r - (st k).1.2)) *
            ℓ (trajectory f T (st k).1.1 (st k).1.2 (αs (k + 1)) r) (αs (k + 1) r) r) +
            Real.exp (-«λ» * ((st (k + 1)).1.2 - (st k).1.2)) *
              V (st (k + 1)).1.1 (st (k + 1)).1.2 ≤
            V (st k).1.1 (st k).1.2 + ε * (1 / 2 : ℝ) ^ (k + 1) ∧
          (∀ (η₀ τ₀ c : ℝ), 0 < η₀ → 0 < τ₀ → 0 < c →
            (∀ (z : Euc d) (s : ℝ), s ∈ Set.Icc 0 T → τ₀ ≤ T - s →
              η₀ ≤ ψ z s - V z s →
              s + c ≤ T ∧
                V z s = sInf {v : ℝ | ∃ α ∈ admissibleControls A,
                  v = (∫ r in s..(s + c), Real.exp (-«λ» * (r - s)) *
                        ℓ (trajectory f T z s α r) (α r) r) +
                      Real.exp (-«λ» * ((s + c) - s)) *
                        V (trajectory f T z s α (s + c)) (s + c)}) →
            τ₀ ≤ T - (st k).1.2 → η₀ ≤ ψ (st k).1.1 (st k).1.2 - V (st k).1.1 (st k).1.2 →
            c / 2 ≤ (st (k + 1)).1.2 - (st k).1.2) :=
        Classical.choose_spec (Classical.choose_spec (hex_next k (st k)))
      let ts (k : ℕ) : ℝ := (st k).1.2
      have hts_mono : Monotone ts := monotone_nat_of_le_succ fun k ↦ (hst_spec k).1
      let α_star : ℝ → Euc m := seqConcatControl ts (fun k ↦ αs (k + 1)) a₀
      have hα_star : α_star ∈ admissibleControls A :=
        seqConcatControl_mem_admissibleControls hts_mono (fun k ↦ (hst_spec k).2.1) ha₀
      have hy_step : ∀ k : ℕ,
          trajectory f T x t α_star (ts k) = (st k).1.1 ∧
          ∀ r ∈ Set.Icc (ts k) (ts (k + 1)),
            trajectory f T x t α_star r = trajectory f T (st k).1.1 (ts k) (αs (k + 1)) r := by
        intro k
        induction k with
        | zero =>
          refine ⟨trajectory_initial _ _ _ _ _, fun r hr ↦ ?_⟩
          have hst0_x : (st 0).1.1 = x := rfl
          have hts0 : ts 0 = t := rfl
          rw [hst0_x, hts0]
          rw [← trajectory_horizon_congr (x := x) hf_cont hf_bdd hf_lip ht.1 (hst_spec 0).1
            (st 1).2.2 hα_star hr, ← trajectory_horizon_congr (x := x) hf_cont hf_bdd hf_lip ht.1
            (hst_spec 0).1 (st 1).2.2 (hst_spec 0).2.1 hr]
          exact trajectory_congr_Ico hf_cont hf_bdd hf_lip ht.1 (hst_spec 0).1
            hα_star (hst_spec 0).2.1
            (fun u hu ↦ seqConcatControl_of_mem_Ico hts_mono (fun j ↦ αs (j + 1)) a₀ (k := 0) hu)
            hr
        | succ k ih =>
          have hy_k1 : trajectory f T x t α_star (ts (k + 1)) = (st (k + 1)).1.1 :=
            (ih.2 (ts (k + 1)) ⟨(hst_spec k).1, le_rfl⟩).trans (hst_spec k).2.2.1.symm
          refine ⟨hy_k1, fun r hr ↦ ?_⟩
          have htsk_0 : 0 ≤ ts (k + 1) := ht.1.trans (st (k + 1)).2.1
          rw [← trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht.1 (st (k + 1)).2.1
            (st (k + 1)).2.2 hα_star ⟨hr.1, hr.2.trans (st (k + 2)).2.2⟩, hy_k1]
          rw [← trajectory_horizon_congr (x := (st (k + 1)).1.1) hf_cont hf_bdd hf_lip htsk_0
            (hst_spec (k + 1)).1 (st (k + 2)).2.2 hα_star hr,
            ← trajectory_horizon_congr (x := (st (k + 1)).1.1) hf_cont hf_bdd hf_lip htsk_0
            (hst_spec (k + 1)).1 (st (k + 2)).2.2 (hst_spec (k + 1)).2.1 hr]
          exact trajectory_congr_Ico hf_cont hf_bdd hf_lip htsk_0 (hst_spec (k + 1)).1
            hα_star (hst_spec (k + 1)).2.1
            (fun u hu ↦ seqConcatControl_of_mem_Ico hts_mono (fun j ↦ αs (j + 1)) a₀
              (k := k + 1) hu) hr
      have htele : ∀ k : ℕ,
          (∫ r in t..(ts k), Real.exp (-«λ» * (r - t)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r) +
            Real.exp (-«λ» * (ts k - t)) * V (trajectory f T x t α_star (ts k)) (ts k) ≤
            V x t + ε * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) := by
        intro k
        induction k with
        | zero =>
          have hts0 : ts 0 = t := rfl
          simp [hts0]
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc]
          have hint_all := integrableOn_discounted_cost (x := x) («λ» := «λ») ht.1 ht.2
            hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα_star
          have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (st k).2.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right (st k).2.2))
          have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (hst_spec k).1).mpr
            (hint_all.mono_set (Icc_subset_Icc (st k).2.1 (st (k + 1)).2.2))
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have hstep_int :
              (∫ r in (ts k)..(ts (k + 1)), Real.exp (-«λ» * (r - t)) *
                ℓ (trajectory f T x t α_star r) (α_star r) r) =
              Real.exp (-«λ» * (ts k - t)) *
                ∫ r in (ts k)..(ts (k + 1)), Real.exp (-«λ» * (r - ts k)) *
                  ℓ (trajectory f T (st k).1.1 (ts k) (αs (k + 1)) r) (αs (k + 1) r) r := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ r : ℝ, r ≠ ts (k + 1) by simp [ae_iff, measure_singleton]] with
              r hne hr
            rw [uIoc_of_le (hst_spec k).1] at hr
            have hrlt : r < ts (k + 1) := hr.2.lt_of_ne hne
            rw [(hy_step k).2 r ⟨hr.1.le, hrlt.le⟩]
            dsimp only [α_star]
            rw [seqConcatControl_of_mem_Ico hts_mono (fun j ↦ αs (j + 1)) a₀ (k := k)
                ⟨hr.1.le, hrlt⟩, ← mul_assoc, ← Real.exp_add]
            congr 2; ring
          have hexp_fac :
              Real.exp (-«λ» * (ts (k + 1) - t)) *
                V (trajectory f T x t α_star (ts (k + 1))) (ts (k + 1)) =
              Real.exp (-«λ» * (ts k - t)) *
                (Real.exp (-«λ» * (ts (k + 1) - ts k)) * V (st (k + 1)).1.1 (ts (k + 1))) := by
            rw [(hy_step (k + 1)).1, ← mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hstep_int, hexp_fac, (hy_step k).1] at *
          have hmul_step := mul_le_mul_of_nonneg_left (hst_spec k).2.2.2.1
            (Real.exp_nonneg (-«λ» * (ts k - t)))
          have hexp_le1 : Real.exp (-«λ» * (ts k - t)) * (ε * (1 / 2 : ℝ) ^ (k + 1)) ≤
              ε * (1 / 2 : ℝ) ^ (k + 1) :=
            (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by
              rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam (sub_nonneg.mpr (st k).2.1)))
              (by positivity)).trans_eq (one_mul _)
          linarith only [ih, hmul_step, hexp_le1]
      let s_inf := ⨆ k, ts k
      have hs_inf_mem : s_inf ∈ Set.Icc t T :=
        ⟨le_ciSup_of_le ⟨T, fun _ ⟨k, hk⟩ ↦ hk ▸ (st k).2.2⟩ 0 le_rfl,
          ciSup_le fun k ↦ (st k).2.2⟩
      have hts_tend : Tendsto ts atTop (𝓝 s_inf) :=
        tendsto_atTop_ciSup hts_mono ⟨T, fun _ ⟨k, hk⟩ ↦ hk ▸ (st k).2.2⟩
      have hy_cont := continuousOn_trajectory (x := x) hf_cont hf_bdd hf_lip ht.1 ht.2 hα_star
      have hy_tend : Tendsto (fun k ↦ trajectory f T x t α_star (ts k)) atTop
          (𝓝 (trajectory f T x t α_star s_inf)) :=
        (hy_cont s_inf hs_inf_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts_tend
            (.of_forall fun k ↦ (st k).2))
      have hV_s_inf_eq :
          V (trajectory f T x t α_star s_inf) s_inf =
            ψ (trajectory f T x t α_star s_inf) s_inf := by
        refine le_antisymm (hV_le_obs _ s_inf ⟨ht.1.trans hs_inf_mem.1, hs_inf_mem.2⟩) ?_
        by_contra hlt_inf; push Not at hlt_inf
        have hs_inf_lt_T : s_inf < T := lt_of_le_of_ne hs_inf_mem.2 fun heq ↦ by
          rw [heq, hVT] at hlt_inf; exact lt_irrefl _ hlt_inf
        let η₀ := (ψ (trajectory f T x t α_star s_inf) s_inf -
          V (trajectory f T x t α_star s_inf) s_inf) / 2
        let τ₀ := (T - s_inf) / 2
        obtain ⟨c, hc_pos, hbell_c⟩ := hbell_unif η₀ τ₀
          (half_pos (sub_pos.mpr hlt_inf)) (half_pos (sub_pos.mpr hs_inf_lt_T))
        have hgap_tend : Tendsto (fun k ↦ ψ (st k).1.1 (ts k) - V (st k).1.1 (ts k)) atTop
            (𝓝 (ψ (trajectory f T x t α_star s_inf) s_inf -
              V (trajectory f T x t α_star s_inf) s_inf)) := by
          have h1 : Tendsto (fun k ↦ ψ (trajectory f T x t α_star (ts k)) (ts k)) atTop
              (𝓝 (ψ (trajectory f T x t α_star s_inf) s_inf)) :=
            (hψ_cont (trajectory f T x t α_star s_inf, s_inf)
              ⟨trivial, ht.1.trans hs_inf_mem.1, hs_inf_mem.2⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hy_tend.prodMk_nhds hts_tend)
                (.of_forall fun k ↦ ⟨trivial, ht.1.trans (st k).2.1, (st k).2.2⟩))
          have h2 : Tendsto (fun k ↦ V (trajectory f T x t α_star (ts k)) (ts k)) atTop
              (𝓝 (V (trajectory f T x t α_star s_inf) s_inf)) :=
            (hV_cont (trajectory f T x t α_star s_inf, s_inf)
              ⟨trivial, ht.1.trans hs_inf_mem.1, hs_inf_mem.2⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hy_tend.prodMk_nhds hts_tend)
                (.of_forall fun k ↦ ⟨trivial, ht.1.trans (st k).2.1, (st k).2.2⟩))
          refine (h1.sub h2).congr fun k ↦ ?_
          rw [(hy_step k).1]
        have hev_η : ∀ᶠ k in atTop, η₀ ≤ ψ (st k).1.1 (ts k) - V (st k).1.1 (ts k) :=
          (hgap_tend.eventually (Ioi_mem_nhds (half_lt_self (sub_pos.mpr hlt_inf)))).mono
            fun _ h ↦ h.le
        have hdiff_tend : Tendsto (fun k ↦ ts (k + 1) - ts k) atTop (𝓝 (s_inf - s_inf)) :=
          (hts_tend.comp (tendsto_add_atTop_nat 1)).sub hts_tend
        rw [sub_self] at hdiff_tend
        have hev_small := hdiff_tend.eventually (Iio_mem_nhds (half_pos hc_pos))
        obtain ⟨k, hηk, hsmall⟩ := (hev_η.and hev_small).exists
        have hτk : τ₀ ≤ T - ts k := by
          have hk_le : ts k ≤ s_inf := le_ciSup ⟨T, fun _ ⟨j, hj⟩ ↦ hj ▸ (st j).2.2⟩ k
          dsimp [τ₀]; linarith only [hk_le, hs_inf_lt_T]
        have hc_le := (hst_spec k).2.2.2.2 η₀ τ₀ c (half_pos (sub_pos.mpr hlt_inf))
          (half_pos (sub_pos.mpr hs_inf_lt_T)) hc_pos hbell_c hτk hηk
        linarith only [hc_le, hsmall]
      -- Pass to the limit k → ∞ in the telescoped bound
      have hlim_lhs : Tendsto (fun k ↦
          (∫ r in t..(ts k), Real.exp (-«λ» * (r - t)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r) +
            Real.exp (-«λ» * (ts k - t)) * V (trajectory f T x t α_star (ts k)) (ts k)) atTop
          (𝓝 ((∫ r in t..s_inf, Real.exp (-«λ» * (r - t)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r) +
            Real.exp (-«λ» * (s_inf - t)) * V (trajectory f T x t α_star s_inf) s_inf)) := by
        have hint_all := integrableOn_discounted_cost (x := x) («λ» := «λ») ht.1 ht.2
          hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα_star
        have hint_uIcc : IntegrableOn
            (fun s ↦ Real.exp (-«λ» * (s - t)) * ℓ (trajectory f T x t α_star s) (α_star s) s)
            (Set.uIcc t T) := by
          rwa [uIcc_of_le ht.2]
        have hcont_int : ContinuousOn (fun s ↦ ∫ r in t..s,
            Real.exp (-«λ» * (r - t)) * ℓ (trajectory f T x t α_star r) (α_star r) r)
            (Set.Icc t T) := by
          have h0 := intervalIntegral.continuousOn_primitive_interval hint_uIcc
          rwa [uIcc_of_le ht.2] at h0
        have h1 := (hcont_int s_inf hs_inf_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts_tend
            (.of_forall fun k ↦ (st k).2))
        have h2 : Tendsto (fun k ↦ Real.exp (-«λ» * (ts k - t))) atTop
            (𝓝 (Real.exp (-«λ» * (s_inf - t)))) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.sub continuous_const))).tendsto s_inf |>.comp hts_tend
        have h3 : Tendsto (fun k ↦ V (trajectory f T x t α_star (ts k)) (ts k)) atTop
            (𝓝 (V (trajectory f T x t α_star s_inf) s_inf)) :=
          (hV_cont (trajectory f T x t α_star s_inf, s_inf)
            ⟨trivial, ht.1.trans hs_inf_mem.1, hs_inf_mem.2⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hy_tend.prodMk_nhds hts_tend)
              (.of_forall fun k ↦ ⟨trivial, ht.1.trans (st k).2.1, (st k).2.2⟩))
        exact h1.add (h2.mul h3)
      have hbound_sinf :
          (∫ r in t..s_inf, Real.exp (-«λ» * (r - t)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r) +
            Real.exp (-«λ» * (s_inf - t)) * V (trajectory f T x t α_star s_inf) s_inf ≤
            V x t + ε :=
        le_of_tendsto hlim_lhs (.of_forall fun k ↦ (htele k).trans (by
          have hsum := inv_two_pow_sum_lt k
          nlinarith [hε]))
      clear_value s_inf
      -- Compare stopping at τ* = optimalStoppingTime f ψ V T x t α_star vs stopping at s_inf
      let τ_star := optimalStoppingTime f ψ V T x t α_star
      have hτ_star_def : τ_star = optimalStoppingTime f ψ V T x t α_star := rfl
      have hτ_star_mem : τ_star ∈ Set.Icc t T :=
        optimalStoppingTime_mem_Icc (x := x) ht.1 ht.2 hf_cont hf_bdd hf_lip
          hV_cont hψ_cont hVT hα_star
      have hτ_star_le : τ_star ≤ s_inf := by
        dsimp [τ_star]; rw [optimalStoppingTime_def]
        exact csInf_le ⟨t, fun _ h ↦ h.1.1⟩ ⟨hs_inf_mem, hV_s_inf_eq⟩
      have hV_at_τ_star :
          V (trajectory f T x t α_star τ_star) τ_star =
            ψ (trajectory f T x t α_star τ_star) τ_star :=
        eq_obstacle_at_optimalStoppingTime (x := x) ht.1 ht.2 hf_cont hf_bdd hf_lip
          hV_cont hψ_cont hVT hα_star
      clear_value τ_star
      have hJ_τ :
          stoppingCost f ℓ ψ T «λ» x t α_star τ_star =
            (∫ s in t..τ_star, Real.exp (-«λ» * (s - t)) *
              ℓ (trajectory f T x t α_star s) (α_star s) s) +
              Real.exp (-«λ» * (τ_star - t)) * V (trajectory f T x t α_star τ_star) τ_star := by
        rw [stoppingCost_def, hV_at_τ_star]
      have hdpp_tail := hV_dpp_tail (trajectory f T x t α_star τ_star) τ_star
        ⟨ht.1.trans hτ_star_mem.1, hτ_star_mem.2⟩ s_inf ⟨hτ_star_le, hs_inf_mem.2⟩
        α_star hα_star
      have hflow_s :
          trajectory f T (trajectory f T x t α_star τ_star) τ_star α_star s_inf =
            trajectory f T x t α_star s_inf :=
        trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht.1 hτ_star_mem.1 hτ_star_mem.2
          hα_star ⟨hτ_star_le, hs_inf_mem.2⟩
      have hflow_int :
          (∫ r in τ_star..s_inf, Real.exp (-«λ» * (r - τ_star)) *
            ℓ (trajectory f T (trajectory f T x t α_star τ_star) τ_star α_star r) (α_star r) r) =
          ∫ r in τ_star..s_inf, Real.exp (-«λ» * (r - τ_star)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hτ_star_le] at hr
        rw [trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht.1 hτ_star_mem.1 hτ_star_mem.2
          hα_star ⟨hr.1, hr.2.trans hs_inf_mem.2⟩]
      rw [hflow_s, hflow_int] at hdpp_tail
      have hmul_tail := mul_le_mul_of_nonneg_left hdpp_tail
        (Real.exp_nonneg (-«λ» * (τ_star - t)))
      have hint_all := integrableOn_discounted_cost (x := x) («λ» := «λ») ht.1 ht.2
        hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hα_star
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ_star_mem.1).mpr
        (hint_all.mono_set (Icc_subset_Icc_right hτ_star_mem.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ_star_le).mpr
        (hint_all.mono_set (Icc_subset_Icc hτ_star_mem.1 hs_inf_mem.2))
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsub_int :
          Real.exp (-«λ» * (τ_star - t)) *
            (∫ r in τ_star..s_inf, Real.exp (-«λ» * (r - τ_star)) *
              ℓ (trajectory f T x t α_star r) (α_star r) r) =
          ∫ r in τ_star..s_inf, Real.exp (-«λ» * (r - t)) *
            ℓ (trajectory f T x t α_star r) (α_star r) r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexp_s :
          Real.exp (-«λ» * (τ_star - t)) *
            (Real.exp (-«λ» * (s_inf - τ_star)) * V (trajectory f T x t α_star s_inf) s_inf) =
          Real.exp (-«λ» * (s_inf - t)) * V (trajectory f T x t α_star s_inf) s_inf := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hJ_le : stoppingCost f ℓ ψ T «λ» x t α_star τ_star ≤ V x t + ε := by
        linarith only [hJ_τ, hmul_tail, hadj, hsub_int, hexp_s, hbound_sinf]
      exact (csInf_le hS_bdd ⟨α_star, hα_star, congrArg _ hτ_star_def⟩).trans hJ_le

/-- **Theorem 2.3 (`\label{unicmodo1}`, Full Statement)**: Any bounded uniformly continuous
viscosity solution `u` of `\eqref{VIOT}` satisfies
$$u(x, t) = \inf_{\alpha \in \mathcal{A}} J(x, t, \alpha, \tau^*_{(x, t)}(\alpha)) = V(x, t)$$
for every `(x, t) \in \mathbb{R}^d \times [0, T]`, where
`\tau^*_{(x, t)}(\alpha) = optimalStoppingTime f ψ u T x t α` (`\eqref{star}`). -/
theorem isStoppingHJViscositySolution_eq_sInf_optimalStoppingTime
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
    (hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t)
    {u : Euc d → ℝ → ℝ}
    (hu_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hu_sol : IsStoppingHJViscositySolution A f ℓ ψ T «λ» u)
    (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u x t =
      sInf {v : ℝ | ∃ α ∈ admissibleControls A,
        v = stoppingCost f ℓ ψ T «λ» x t α (optimalStoppingTime f ψ u T x t α)} ∧
      u x t = stoppingValue A f ℓ ψ T «λ» x t := by
  have hu_eq : ∀ z, ∀ s ∈ Set.Icc 0 T, u z s = stoppingValue A f ℓ ψ T «λ» z s :=
    eq_stoppingValue_of_isStoppingHJViscositySolution hT hlam hA_comp hA_ne
      hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg hu_buc hu_sol
  have hτ_congr : ∀ α, optimalStoppingTime f ψ u T x t α =
      optimalStoppingTime f ψ (stoppingValue A f ℓ ψ T «λ») T x t α := by
    intro α
    simp only [optimalStoppingTime_def]
    congr 1; ext τ; constructor
    · rintro ⟨hτ, heq⟩; exact ⟨hτ, by rw [← hu_eq _ τ ⟨ht.1.trans hτ.1, hτ.2⟩]; exact heq⟩
    · rintro ⟨hτ, heq⟩; exact ⟨hτ, by rw [hu_eq _ τ ⟨ht.1.trans hτ.1, hτ.2⟩]; exact heq⟩
  refine ⟨?_, hu_eq x t ht⟩
  rw [hu_eq x t ht, stoppingValue_eq_sInf_optimalStoppingTime hT hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hψ_buc hψ_nonneg x ht]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, hτ_congr]

end OptimalStoppingUniqueness

/-! ### Intended-Domain 1D Benchmarks -/

section Benchmarks

open scoped Gradient

private lemma stoppingHamiltonian_closedBall_one (x : Euc 1) (t : ℝ) (ξ : Euc 1) :
    stoppingHamiltonian (Metric.closedBall (0 : Euc 1) 1)
      (fun _ a ↦ a) (fun _ _ _ ↦ 0) x t ξ = ‖ξ‖ := by
  rw [stoppingHamiltonian_def]
  have hne : ((fun a : Euc 1 ↦ -inner ℝ a ξ - 0) '' Metric.closedBall 0 1).Nonempty :=
    ⟨-inner ℝ 0 ξ - 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hbound : ∀ y ∈ (fun a : Euc 1 ↦ -inner ℝ a ξ - 0) '' Metric.closedBall 0 1, y ≤ ‖ξ‖ := by
    rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [Metric.mem_closedBall, dist_zero_right] at ha
    rw [sub_zero, ← inner_neg_left]
    exact (real_inner_le_norm _ _).trans
      (by simpa [norm_neg] using mul_le_mul_of_nonneg_right ha (norm_nonneg ξ))
  refine le_antisymm (csSup_le hne hbound) ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp only [norm_zero]
    exact le_csSup ⟨‖(0 : Euc 1)‖, hbound⟩ ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let a : Euc 1 := (-‖ξ‖⁻¹) • ξ
    have ha : a ∈ Metric.closedBall (0 : Euc 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    calc ‖ξ‖ = -inner ℝ a ξ - 0 := by
          dsimp [a]; rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sub_zero]
          field_simp [hξ_pos.ne']
      _ ≤ sSup ((fun b : Euc 1 ↦ -inner ℝ b ξ - 0) '' Metric.closedBall 0 1) :=
          le_csSup ⟨‖ξ‖, hbound⟩ ⟨a, ha, rfl⟩

private lemma grad_eq_zero_of_isLocalMax_space {φ : Euc 1 → ℝ → ℝ} {x₀ : Euc 1} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ico (0 : ℝ) 1)
    (hmax : IsLocalMaxOn (fun q : Euc 1 × ℝ ↦ (0 : ℝ) - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ico 0 1) (x₀, t₀)) :
    gradient (fun x ↦ φ x t₀) x₀ = 0 := by
  have hloc_x : IsLocalMax (fun x ↦ -φ x t₀) x₀ := by
    have hmap : Tendsto (fun x : Euc 1 ↦ (x, t₀)) (𝓝 x₀)
        (𝓝[Set.univ ×ˢ Set.Ico 0 1] (x₀, t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.prodMk_nhds tendsto_const_nhds) (.of_forall fun _ ↦ ⟨trivial, ht₀⟩)
    filter_upwards [hmap.eventually hmax] with x hx; change 0 - φ x t₀ ≤ 0 - φ x₀ t₀ at hx; linarith
  have hneg := hloc_x.fderiv_eq_zero
  rw [fderiv_fun_neg] at hneg
  rw [gradient, neg_eq_zero.mp hneg, map_zero]

private lemma deriv_nonneg_of_isLocalMax_time {φ : Euc 1 → ℝ → ℝ} {x₀ : Euc 1} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ico (0 : ℝ) 1) (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀))
    (hmax : IsLocalMaxOn (fun q : Euc 1 × ℝ ↦ (0 : ℝ) - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ico 0 1) (x₀, t₀)) :
    0 ≤ deriv (fun t ↦ φ x₀ t) t₀ := by
  have ht_diff : DifferentiableAt ℝ (fun t ↦ φ x₀ t) t₀ :=
    (hφ.differentiableAt (by simp)).comp t₀ ((differentiableAt_const x₀).prodMk differentiableAt_id)
  have hmap : Tendsto (fun t : ℝ ↦ (x₀, t)) (𝓝[Set.Ico 0 1] t₀)
      (𝓝[Set.univ ×ˢ Set.Ico 0 1] (x₀, t₀)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      fun _ ht ↦ ⟨trivial, ht⟩
  have hev_ge : ∀ᶠ t in 𝓝[Set.Ici t₀] t₀, φ x₀ t₀ ≤ φ x₀ t := by
    have hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici t₀] t₀ :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, ht₀.2, fun t ⟨ht1, ht2⟩ ↦ ⟨ht₀.1.trans ht2, ht1⟩⟩
    filter_upwards [nhdsWithin_le_of_mem hnhds (hmap.eventually hmax)] with t ht
    change 0 - φ x₀ t ≤ 0 - φ x₀ t₀ at ht; linarith
  let sSeq (n : ℕ) : ℝ := t₀ + (1 - t₀) / ((n : ℝ) + 2)
  have hs_gt (n : ℕ) : t₀ < sSeq n := by
    have : 0 < (1 - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀.2) (by positivity)
    linarith
  have hs_tend : Tendsto sSeq atTop (𝓝 t₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ t₀ + (1 - t₀) / ((n : ℝ) + 2)) atTop (𝓝 (t₀ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [sSeq] using h1
  have hs_Ici : Tendsto sSeq atTop (𝓝[Set.Ici t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
      (.of_forall fun n ↦ (hs_gt n).le)
  have hslope := (ht_diff.hasDerivAt.tendsto_slope).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
      (.of_forall fun n ↦ (hs_gt n).ne'))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hslope ?_
  filter_upwards [hs_Ici.eventually hev_ge] with n hn
  dsimp only [Function.comp_apply]; rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr hn) (sub_pos.mpr (hs_gt n)).le

/-- **Positive intended-domain benchmark**: On `ℝ^1 × [0, 1]` with `A = [-1, 1]`, `f(x, a) = a`,
`ℓ = 0`, `λ = 1`, and `ψ(x, t) = 1 - t`, the zero function `u ≡ 0` is a viscosity solution of
the optimal-stopping Hamilton–Jacobi variational inequality. -/
theorem isStoppingHJViscositySolution_zero_linearObstacle :
    IsStoppingHJViscositySolution (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun _ a ↦ a) (fun _ _ _ ↦ 0) (fun _ t ↦ 1 - t) 1 1 (fun _ _ ↦ 0) := by
  have hcont : ContinuousOn (Function.uncurry fun (_ : Euc 1) (_ : ℝ) ↦ (0 : ℝ))
      (Set.univ ×ˢ Set.Icc 0 1) := continuous_const.continuousOn
  refine ⟨hcont, ⟨hcont.mono (Set.prod_mono Subset.rfl Set.Ico_subset_Icc_self), ?_⟩,
    ⟨hcont.mono (Set.prod_mono Subset.rfl Set.Ico_subset_Icc_self), ?_⟩, fun _ ↦ by norm_num⟩
  · intro x₀ _ t₀ ht₀ φ hφ hmax
    rw [grad_eq_zero_of_isLocalMax_space ht₀ hmax, stoppingHamiltonian_closedBall_one, norm_zero]
    exact max_le (by linarith [ht₀.2]) (by linarith [deriv_nonneg_of_isLocalMax_time ht₀ hφ hmax])
  · intro x₀ _ t₀ ht₀ φ hφ hmin
    let ψ_neg : Euc 1 → ℝ → ℝ := fun x t ↦ -φ x t
    have hψ_neg : ContDiffAt ℝ 1 (Function.uncurry ψ_neg) (x₀, t₀) := hφ.neg
    have hmax_neg : IsLocalMaxOn (fun q : Euc 1 × ℝ ↦ (0 : ℝ) - ψ_neg q.1 q.2)
        (Set.univ ×ˢ Set.Ico 0 1) (x₀, t₀) := by
      filter_upwards [hmin] with q hq; dsimp [ψ_neg] at hq ⊢; linarith
    have hgrad0 : gradient (fun x ↦ φ x t₀) x₀ = 0 := by
      have h0 := grad_eq_zero_of_isLocalMax_space ht₀ hmax_neg
      dsimp [ψ_neg] at h0; rw [gradient, fderiv_fun_neg, map_neg, neg_eq_zero] at h0
      exact h0
    have hderiv_np : deriv (fun t ↦ φ x₀ t) t₀ ≤ 0 := by
      have h0 := deriv_nonneg_of_isLocalMax_time ht₀ hψ_neg hmax_neg
      have heq : (fun t ↦ ψ_neg x₀ t) = fun t ↦ -φ x₀ t := rfl
      rw [heq, deriv.fun_neg] at h0; linarith
    rw [hgrad0, stoppingHamiltonian_closedBall_one, norm_zero]
    exact le_max_of_le_right (by linarith)

/-- **Negative intended-domain benchmark**: On `ℝ^1 × [0, 1)` with `A = [-1, 1]`, `f(x, a) = a`,
`ℓ = 0`, `λ = 1`, and `ψ(x, t) = 1 - t`, the obstacle `u(x, t) = 1 - t` itself is not a
viscosity subsolution of the optimal-stopping variational inequality. -/
theorem not_isStoppingHJSubsolutionOn_linearObstacle :
    ¬ IsStoppingHJSubsolutionOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun _ a ↦ a) (fun _ _ _ ↦ 0) (fun _ t ↦ 1 - t) 1 Set.univ (Set.Ico 0 1)
      (fun _ t ↦ 1 - t) := by
  intro hsub
  let φ : Euc 1 → ℝ → ℝ := fun _ t ↦ 1 - t
  have hφ : ContDiffAt ℝ 1 (Function.uncurry φ) ((0 : Euc 1), (0 : ℝ)) :=
    (contDiff_const.sub contDiff_snd).contDiffAt
  have hmax : IsLocalMaxOn (fun q : Euc 1 × ℝ ↦ (1 - q.2) - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ico 0 1) (0, 0) :=
    Eventually.of_forall fun q ↦ by simp [φ]
  have hineq := (max_le_iff.mp (hsub.2 0 trivial 0 ⟨le_rfl, zero_lt_one⟩ φ hφ hmax)).2
  have hderiv : deriv (fun t : ℝ ↦ 1 - t) 0 = -1 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0).deriv
  have hgrad : gradient (fun _ : Euc 1 ↦ (1 : ℝ) - 0) 0 = 0 := by simp [gradient]
  dsimp [φ] at hineq
  rw [hderiv, hgrad, stoppingHamiltonian_closedBall_one, norm_zero] at hineq
  norm_num at hineq

end Benchmarks

end Papers.arxiv_2012_07705
