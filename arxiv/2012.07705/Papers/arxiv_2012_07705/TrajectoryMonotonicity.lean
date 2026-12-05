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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Domain Exit-Time Trajectory Monotonicity and Viscosity Equivalence (Lemma 2.2)

Formalization of Lemma 2.2 (`\label{proput}`, lines 913–931) of Bagagiolo, Festa, and Marzufero
(`arXiv:2012.07705`) for controlled Carathéodory trajectories on an open spatial domain
`\Omega \subseteq \mathbb{R}^d`:
1. **Domain exit time (`exitTime`)**:
   `\tau_{(x, t)}(\alpha) = \min\{\inf\{\tau \ge t : y_{(x, t)}(\tau; \alpha) \notin \Omega\}, T\}`
   with `\inf \emptyset = +\infty`, together with ordering and open-domain positivity bounds.
2. **Dynamic programming monotonicity (`SatisfiesDriftDPPOn`)**:
   along every admissible trajectory prior to `\tau_{(x, t)}(\alpha)`,
   $$e^{-\lambda(s-t)} u(y_{(x, t)}(s; \alpha), s)
     - e^{-\lambda(\tau-t)} u(y_{(x, t)}(\tau; \alpha), \tau)
     \le \int_s^{\tau} e^{-\lambda(\zeta-t)}
       \ell(y_{(x, t)}(\zeta; \alpha), \alpha(\zeta), \zeta)\,d\zeta.$$
3. **Necessity directions `(i) → (ii)` and `(i) → (iii)`
   (`isDriftHJSubsolutionOn_of_satisfiesDriftDPPOn` and
   `isDriftHJSupersolutionOn_of_satisfiesDriftDPPOn`)**:
   deduction of the drift Hamilton–Jacobi viscosity subsolution inequality on `\Omega \times [0, T)`
   and supersolution inequality on `\Omega \times (0, T)` from `SatisfiesDriftDPPOn` (converse
   directions and full equivalences live in `TrajectoryViscosityEquivalence`).

## Main declarations

* `exitTime`, `exitTime_def`, `exitTime_le`, `le_exitTime`, `trajectory_mem_of_lt_exitTime`,
  `lt_exitTime_of_mem`
* `SatisfiesDriftDPPOn`, `satisfiesDriftDPPOn_def`, `satisfiesDriftDPPOn_iff`
* `isDriftHJSubsolutionOn_of_satisfiesDriftDPPOn`
* `isDriftHJSupersolutionOn_of_satisfiesDriftDPPOn`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2.3):
* Domain exit time `\tau_{(x, t)}(\alpha)` (`\label{proput}`, line 917): `exitTime`.
* Trajectory monotonicity necessity (Lemma 2.2, lines 913–931):
  `SatisfiesDriftDPPOn`, `isDriftHJSubsolutionOn_of_satisfiesDriftDPPOn`,
  `isDriftHJSupersolutionOn_of_satisfiesDriftDPPOn`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Domain Exit Time -/

section ExitTime

variable {d m : ℕ}

/-- Domain exit time
`\tau_{(x, t)}(\alpha) = \min\{\inf\{\tau \ge t : y_{(x, t)}(\tau; \alpha) \notin \Omega\}, T\}`,
taking the value `T` when the trajectory never leaves `\Omega` for `\tau \ge t`. -/
noncomputable def exitTime
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical
  exact if ∃ τ, t ≤ τ ∧ trajectory f T x t α τ ∉ Ω then
    min (sInf {τ : ℝ | t ≤ τ ∧ trajectory f T x t α τ ∉ Ω}) T
  else T

/-- Definitional unfolding of `exitTime`. -/
theorem exitTime_def (f : Euc d → Euc m → Euc d) (T : ℝ) (Ω : Set (Euc d)) (x : Euc d) (t : ℝ)
    (α : ℝ → Euc m) :
    exitTime f T Ω x t α = by
      classical
      exact if ∃ τ, t ≤ τ ∧ trajectory f T x t α τ ∉ Ω then
        min (sInf {τ : ℝ | t ≤ τ ∧ trajectory f T x t α τ ∉ Ω}) T
      else T := by
  rw [exitTime]

/-- The exit time is always bounded above by the finite horizon `T`. -/
theorem exitTime_le (f : Euc d → Euc m → Euc d) (T : ℝ) (Ω : Set (Euc d)) (x : Euc d) (t : ℝ)
    (α : ℝ → Euc m) : exitTime f T Ω x t α ≤ T := by
  classical
  rw [exitTime_def]; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- For `t ≤ T`, the exit time satisfies `t ≤ exitTime f T Ω x t α`. -/
theorem le_exitTime {f : Euc d → Euc m → Euc d} {T : ℝ} {Ω : Set (Euc d)} {x : Euc d} {t : ℝ}
    (htT : t ≤ T) (α : ℝ → Euc m) : t ≤ exitTime f T Ω x t α := by
  classical
  rw [exitTime_def]; split_ifs with h
  · exact le_min (le_csInf h fun _ hτ ↦ hτ.1) htT
  · exact htT

/-- Any time `s ∈ [t, exitTime f T Ω x t α)` lies inside the spatial domain `Ω` along the
controlled trajectory. -/
theorem trajectory_mem_of_lt_exitTime {f : Euc d → Euc m → Euc d} {T : ℝ} {Ω : Set (Euc d)}
    {x : Euc d} {t s : ℝ} {α : ℝ → Euc m} (hs : s ∈ Set.Ico t (exitTime f T Ω x t α)) :
    trajectory f T x t α s ∈ Ω := by
  classical
  by_contra hnot
  have hex : ∃ τ, t ≤ τ ∧ trajectory f T x t α τ ∉ Ω := ⟨s, hs.1, hnot⟩
  have hle : exitTime f T Ω x t α ≤ s := by
    rw [exitTime_def, ite_eq_left hex]
    exact (min_le_left _ _).trans (csInf_le ⟨t, fun _ hτ ↦ hτ.1⟩ ⟨hs.1, hnot⟩)
  linarith [hs.2]

/-- If `Ω` is open, `x ∈ Ω`, and `0 ≤ t < T`, then the trajectory remains inside `Ω` on a
nondegenerate right neighborhood of `t`, so `t < exitTime f T Ω x t α`. -/
theorem lt_exitTime_of_mem {A : Set (Euc m)} {f : Euc d → Euc m → Euc d} {T t : ℝ}
    {Ω : Set (Euc d)} {x : Euc d} {α : ℝ → Euc m}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (ht0 : 0 ≤ t) (htT : t < T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hα : α ∈ admissibleControls A) :
    t < exitTime f T Ω x t α := by
  classical
  let y := trajectory f T x t α
  have hy_cont : ContinuousWithinAt y (Set.Ici t) t :=
    ((continuousOn_trajectory hf_cont hf_bdd hf_lip ht0 htT.le hα) t
      (left_mem_Icc.mpr htT.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htT)
  have hnhds : {s ∈ Set.Ici t | y s ∈ Ω} ∈ 𝓝[Set.Ici t] t := by
    refine inter_mem self_mem_nhdsWithin (hy_cont ?_)
    simpa [y, trajectory_initial] using hΩ.mem_nhds hx
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let δ' := min (δ / 2) ((T - t) / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htT))
  have hy_in : ∀ τ ∈ Set.Icc t (t + δ'), y τ ∈ Ω := fun τ hτ ↦ by
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      have : δ' ≤ δ / 2 := min_le_left _ _
      linarith [hτ.2]
    exact (hδ_mem ⟨hdist, hτ.1⟩).2
  rw [exitTime_def]; split_ifs with hex
  · refine lt_min ?_ htT
    refine lt_of_lt_of_le (by linarith : t < t + δ') (le_csInf hex fun τ hτ ↦ ?_)
    by_contra hlt
    exact hτ.2 (hy_in τ ⟨hτ.1, le_of_not_ge hlt⟩)
  · exact htT

end ExitTime

/-! ### Section 2: Dynamic Programming Monotonicity and Necessary Viscosity Conditions -/

section DPPMotivation

variable {d m : ℕ}

/-- Dynamic programming monotonicity condition `(i)` of Lemma 2.2 along
controlled trajectories prior to domain exit. -/
def SatisfiesDriftDPPOn (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (T «λ» : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ α ∈ admissibleControls A, ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    ∀ s ∈ Set.Icc t (exitTime f T Ω x t α), ∀ τ ∈ Set.Ico s (exitTime f T Ω x t α),
      Real.exp (-«λ» * (s - t)) * u (trajectory f T x t α s) s -
        Real.exp (-«λ» * (τ - t)) * u (trajectory f T x t α τ) τ ≤
        ∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) * ℓ (trajectory f T x t α ζ) (α ζ) ζ

/-- Definitional unfolding of `SatisfiesDriftDPPOn`. -/
theorem satisfiesDriftDPPOn_def (A : Set (Euc m)) (f : Euc d → Euc m → Euc d)
    (ℓ : Euc d → Euc m → ℝ → ℝ) (T «λ» : ℝ) (Ω : Set (Euc d)) (u : Euc d → ℝ → ℝ) :
    SatisfiesDriftDPPOn A f ℓ T «λ» Ω u =
      (∀ α ∈ admissibleControls A, ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        ∀ s ∈ Set.Icc t (exitTime f T Ω x t α), ∀ τ ∈ Set.Ico s (exitTime f T Ω x t α),
          Real.exp (-«λ» * (s - t)) * u (trajectory f T x t α s) s -
            Real.exp (-«λ» * (τ - t)) * u (trajectory f T x t α τ) τ ≤
            ∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) * ℓ (trajectory f T x t α ζ) (α ζ) ζ) := by
  rw [SatisfiesDriftDPPOn]

@[simp, grind =]
theorem satisfiesDriftDPPOn_iff {A : Set (Euc m)} {f : Euc d → Euc m → Euc d}
    {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ} {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ} :
    SatisfiesDriftDPPOn A f ℓ T «λ» Ω u ↔
      ∀ α ∈ admissibleControls A, ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        ∀ s ∈ Set.Icc t (exitTime f T Ω x t α), ∀ τ ∈ Set.Ico s (exitTime f T Ω x t α),
          Real.exp (-«λ» * (s - t)) * u (trajectory f T x t α s) s -
            Real.exp (-«λ» * (τ - t)) * u (trajectory f T x t α τ) τ ≤
            ∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) * ℓ (trajectory f T x t α ζ) (α ζ) ζ := by
  rw [satisfiesDriftDPPOn_def]

private lemma fderiv_uncurry_pair_apply {φ : Euc d → ℝ → ℝ} {x₀ : Euc d} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀)) (v : Euc d) (c : ℝ) :
    fderiv ℝ (Function.uncurry φ) (x₀, t₀) (v, c) =
      inner ℝ (gradient (fun x ↦ φ x t₀) x₀) v + c * deriv (fun t ↦ φ x₀ t) t₀ := by
  have hd : DifferentiableAt ℝ (Function.uncurry φ) (x₀, t₀) := hφ.differentiableAt one_ne_zero
  have hsplit : (v, c) = (v, (0 : ℝ)) + ((0 : Euc d), c) := by simp
  rw [hsplit, map_add]
  have hprod : HasFDerivAt (fun x : Euc d ↦ (x, t₀))
      ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t₀ x₀)
  have hx_fderiv : HasFDerivAt (fun x : Euc d ↦ φ x t₀)
      ((fderiv ℝ (Function.uncurry φ) (x₀, t₀)).comp
        ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) x₀ := by
    simpa [Function.comp_def] using hd.hasFDerivAt.comp x₀ hprod
  have ht_pair : HasDerivAt (fun t : ℝ ↦ (x₀, t)) ((0 : Euc d), (1 : ℝ)) t₀ :=
    (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
  have ht_deriv : HasDerivAt (fun t : ℝ ↦ φ x₀ t)
      (fderiv ℝ (Function.uncurry φ) (x₀, t₀) ((0 : Euc d), (1 : ℝ))) t₀ :=
    hd.hasFDerivAt.comp_hasDerivAt t₀ ht_pair
  have hgrad : inner ℝ (gradient (fun x ↦ φ x t₀) x₀) v =
      fderiv ℝ (Function.uncurry φ) (x₀, t₀) (v, 0) := by
    rw [gradient, toDual_symm_apply, hx_fderiv.fderiv]
    simp
  have hdt : deriv (fun t ↦ φ x₀ t) t₀ = fderiv ℝ (Function.uncurry φ) (x₀, t₀) (0, 1) :=
    ht_deriv.deriv
  have hsmul : fderiv ℝ (Function.uncurry φ) (x₀, t₀) ((0 : Euc d), c) =
      c * fderiv ℝ (Function.uncurry φ) (x₀, t₀) ((0 : Euc d), (1 : ℝ)) := by
    rw [show ((0 : Euc d), c) = c • ((0 : Euc d), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
  rw [hgrad, hsmul, hdt]

private lemma hasDerivWithinAt_comp_pair {φ : Euc d → ℝ → ℝ} {x₀ : Euc d} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, t₀)) {y : ℝ → Euc d} {v : Euc d}
    {s : Set ℝ} (hy0 : y t₀ = x₀) (hy : HasDerivWithinAt y v s t₀) :
    HasDerivWithinAt (fun r ↦ φ (y r) r)
      (inner ℝ (gradient (fun x ↦ φ x t₀) x₀) v + deriv (fun t ↦ φ x₀ t) t₀) s t₀ := by
  let g : ℝ → Euc d × ℝ := fun r ↦ (y r, r)
  have hφ_fderiv : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (x₀, t₀)) (g t₀) := by
    have hg0 : g t₀ = (x₀, t₀) := by simp [g, hy0]
    rw [hg0]; exact (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hpair : HasDerivWithinAt g (v, (1 : ℝ)) s t₀ :=
    hy.prodMk (hasDerivAt_id t₀).hasDerivWithinAt
  have hd_raw : HasDerivWithinAt (fun r ↦ φ (y r) r)
      (fderiv ℝ (Function.uncurry φ) (x₀, t₀) (v, (1 : ℝ))) s t₀ :=
    hφ_fderiv.comp_hasDerivWithinAt t₀ hpair
  have hev : fderiv ℝ (Function.uncurry φ) (x₀, t₀) (v, (1 : ℝ)) =
      inner ℝ (gradient (fun x ↦ φ x t₀) x₀) v + deriv (fun t ↦ φ x₀ t) t₀ := by
    simpa using fderiv_uncurry_pair_apply hφ v 1
  simpa [hev] using hd_raw

private lemma tendsto_add_right_Ioi (t₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] 0) (𝓝[>] t₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 (t₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact lt_add_of_pos_right t₀ hh

private lemma tendsto_right_diff_quot {g : ℝ → ℝ} {t₀ g' : ℝ}
    (hd : HasDerivWithinAt g g' (Set.Ici t₀) t₀) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t₀ + h) - g t₀)) (𝓝[>] 0) (𝓝 g') := by
  have hd_ioi := hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono Set.Ioi_subset_Ici_self)
  rw [Set.sdiff_singleton_eq_self (lt_irrefl t₀)] at hd_ioi
  refine (hd_ioi.comp (tendsto_add_right_Ioi t₀)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp [slope_def_field, add_sub_cancel_left, div_eq_inv_mul]

private lemma tendsto_one_sub_exp_div (c : ℝ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (1 - Real.exp (-c * h))) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun h : ℝ ↦ -Real.exp (-c * h)) c 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ -c * h) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    have h2 : HasDerivAt (fun h : ℝ ↦ -Real.exp (-c * h)) (-(Real.exp (-c * 0) * (-c))) 0 :=
      (Real.hasDerivAt_exp (-c * 0)).comp 0 h1 |>.neg
    convert h2 using 1
    simp
  refine (tendsto_right_diff_quot hd.hasDerivWithinAt).congr fun h ↦ ?_
  simp only [zero_add, mul_zero, Real.exp_zero]
  ring

private lemma tendsto_right_integral_avg {g : ℝ → ℝ} {t₀ T : ℝ} (htT : t₀ < T)
    (hg : ContinuousOn g (Set.Icc t₀ T)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ ζ in t₀..(t₀ + h), g ζ) (𝓝[>] 0) (𝓝 (g t₀)) := by
  let gMap : C(Set.Icc t₀ T, ℝ) :=
    ⟨Set.domRestrict (Set.Icc t₀ T) g, continuousOn_iff_continuous_domRestrict.mp hg⟩
  let gExt : ℝ → ℝ := IccExtend htT.le gMap
  have hgExt_cont : Continuous gExt := gMap.continuous.Icc_extend'
  have hd : HasDerivWithinAt (fun r ↦ ∫ ζ in t₀..r, gExt ζ) (gExt t₀) (Set.Ici t₀) t₀ :=
    (hgExt_cont.integral_hasStrictDerivAt t₀ t₀).hasDerivAt.hasDerivWithinAt
  have hg0 : gExt t₀ = g t₀ := IccExtend_of_mem htT.le gMap (left_mem_Icc.mpr htT.le)
  rw [hg0] at hd
  refine (tendsto_right_diff_quot hd).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htT)] with h hh
  simp only [intervalIntegral.integral_same, sub_zero]
  congr 1
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le (by linarith [hh.1])] at hζ
  exact IccExtend_of_mem htT.le gMap ⟨hζ.1, by linarith [hζ.2, hh.2]⟩

/-- Necessity `(i) → (ii)` of Lemma 2.2 on `\Omega \times [0, T)`: if
`u \in \mathrm{BUC}(\Omega \times [0, T])` satisfies `SatisfiesDriftDPPOn`, then `u` is a viscosity
subsolution of `-\partial_t u + \lambda u + H(x, t, \nabla_x u) \le 0` on `\Omega \times [0, T)`. -/
theorem isDriftHJSubsolutionOn_of_satisfiesDriftDPPOn {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hdpp : SatisfiesDriftDPPOn A f ℓ T «λ» Ω u) :
    IsDriftHJSubsolutionOn A f ℓ «λ» Ω (Set.Ico 0 T) u := by
  refine ⟨hu_buc.continuousOn.mono (Set.prod_mono Subset.rfl Set.Ico_subset_Icc_self), ?_⟩
  intro x₀ hx₀ t₀ ht₀ φ hφ hmax
  have hfc : ContinuousOn (fun a ↦ f x₀ a) A :=
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha ↦ ⟨trivial, ha⟩
  have hℓc : ContinuousOn (fun a ↦ ℓ x₀ a t₀) A :=
    hℓ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun _ ha ↦ ⟨trivial, ha, Set.Ico_subset_Icc_self ht₀⟩
  suffices hact : ∀ a ∈ A,
      -inner ℝ (f x₀ a) (gradient (fun x ↦ φ x t₀) x₀) - ℓ x₀ a t₀ ≤
        deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ by
    have hH := (stoppingHamiltonian_le_iff hA_comp hA_ne hfc hℓc).mpr hact
    linarith
  intro a ha
  let α := constControl a
  have hα : α ∈ admissibleControls A := constControl_mem_admissibleControls ha
  let y := trajectory f T x₀ t₀ α
  have hy_exit : t₀ < exitTime f T Ω x₀ t₀ α :=
    lt_exitTime_of_mem hΩ hx₀ ht₀.1 ht₀.2 hf_cont hf_bdd hf_lip hα
  have hy_cont : ContinuousOn y (Set.Icc t₀ T) :=
    continuousOn_trajectory hf_cont hf_bdd hf_lip ht₀.1 ht₀.2.le hα
  have hpath_nhds : Tendsto (fun h : ℝ ↦ (y (t₀ + h), t₀ + h)) (𝓝[>] 0)
      (𝓝[Ω ×ˢ Set.Ico 0 T] (x₀, t₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hy0 : ContinuousWithinAt y (Set.Ici t₀) t₀ :=
        (hy_cont t₀ (left_mem_Icc.mpr ht₀.2.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht₀.2)
      have hy_lim : Tendsto (fun h : ℝ ↦ y (t₀ + h)) (𝓝[>] 0) (𝓝 x₀) := by
        have hcomp : Tendsto (fun h : ℝ ↦ y (t₀ + h)) (𝓝[>] 0) (𝓝 (y t₀)) :=
          hy0.tendsto.comp
            ((tendsto_add_right_Ioi t₀).mono_right (nhdsWithin_mono t₀ Set.Ioi_subset_Ici_self))
        rwa [show y t₀ = x₀ from trajectory_initial f T x₀ t₀ α] at hcomp
      have ht_lim : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] 0) (𝓝 t₀) :=
        (tendsto_add_right_Ioi t₀).mono_right nhdsWithin_le_nhds
      exact hy_lim.prodMk_nhds ht_lim
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min T (exitTime f T Ω x₀ t₀ α) - t₀ by
        linarith [lt_min ht₀.2 hy_exit])] with h hh
      have ht_lt_ex : t₀ + h < exitTime f T Ω x₀ t₀ α := by
        linarith [hh.2, min_le_right T (exitTime f T Ω x₀ t₀ α)]
      have ht_lt_T : t₀ + h < T := by
        linarith [hh.2, min_le_left T (exitTime f T Ω x₀ t₀ α)]
      exact ⟨trajectory_mem_of_lt_exitTime ⟨by linarith [hh.1], ht_lt_ex⟩,
        by linarith [ht₀.1, hh.1], ht_lt_T⟩
  have hev_max : ∀ᶠ h : ℝ in 𝓝[>] 0,
      u (y (t₀ + h)) (t₀ + h) - φ (y (t₀ + h)) (t₀ + h) ≤ u x₀ t₀ - φ x₀ t₀ :=
    hpath_nhds.eventually hmax
  have hev_dpp : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Real.exp (-«λ» * h) * (φ x₀ t₀ - φ (y (t₀ + h)) (t₀ + h)) +
        (1 - Real.exp (-«λ» * h)) * u x₀ t₀ ≤
        ∫ ζ in t₀..(t₀ + h), Real.exp (-«λ» * (ζ - t₀)) * ℓ (y ζ) a ζ := by
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (show (0 : ℝ) < exitTime f T Ω x₀ t₀ α - t₀ by linarith), hev_max] with
      h (hh : 0 < h) hh_ex hm
    have hdpp_h := hdpp α hα x₀ hx₀ t₀ (Set.Ico_subset_Icc_self ht₀) t₀
      (left_mem_Icc.mpr hy_exit.le) (t₀ + h) ⟨by linarith, by linarith [hh_ex.2]⟩
    rw [show trajectory f T x₀ t₀ α = y from rfl] at hdpp_h
    have hy0 : y t₀ = x₀ := trajectory_initial f T x₀ t₀ α
    have hα_app : ∀ ζ, α ζ = a := fun _ ↦ rfl
    have hdpp_h' : u x₀ t₀ - Real.exp (-«λ» * (t₀ + h - t₀)) * u (y (t₀ + h)) (t₀ + h) ≤
        ∫ ζ in t₀..(t₀ + h), Real.exp (-«λ» * (ζ - t₀)) * ℓ (y ζ) a ζ := by
      simpa only [hy0, hα_app, sub_self, mul_zero, Real.exp_zero, one_mul] using hdpp_h
    rw [add_sub_cancel_left] at hdpp_h'
    have hexp_pos : 0 < Real.exp (-«λ» * h) := Real.exp_pos _
    have hdiff : φ x₀ t₀ - φ (y (t₀ + h)) (t₀ + h) ≤ u x₀ t₀ - u (y (t₀ + h)) (t₀ + h) := by
      linarith
    have hmul : Real.exp (-«λ» * h) * (φ x₀ t₀ - φ (y (t₀ + h)) (t₀ + h)) ≤
        Real.exp (-«λ» * h) * (u x₀ t₀ - u (y (t₀ + h)) (t₀ + h)) :=
      mul_le_mul_of_nonneg_left hdiff hexp_pos.le
    linarith
  have hd_comp : HasDerivWithinAt (fun r ↦ φ (y r) r)
      (inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (f x₀ a) + deriv (fun t ↦ φ x₀ t) t₀)
      (Set.Ici t₀) t₀ :=
    hasDerivWithinAt_comp_pair hφ (trajectory_initial f T x₀ t₀ α)
      (hasDerivWithinAt_trajectory_constControl_Ici hf_cont hf_bdd hf_lip ht₀.1 ht₀.2 ha)
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ *
      (Real.exp (-«λ» * h) * (φ x₀ t₀ - φ (y (t₀ + h)) (t₀ + h)) +
        (1 - Real.exp (-«λ» * h)) * u x₀ t₀)) (𝓝[>] 0)
      (𝓝 (1 * (-(inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (f x₀ a) +
        deriv (fun t ↦ φ x₀ t) t₀)) + («λ» * u x₀ t₀))) := by
    have h1 : Tendsto (fun h : ℝ ↦ Real.exp (-«λ» * h)) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun h : ℝ ↦ Real.exp (-«λ» * h)) (𝓝 0) (𝓝 (Real.exp (-«λ» * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ x₀ t₀ - φ (y (t₀ + h)) (t₀ + h))) (𝓝[>] 0)
        (𝓝 (-(inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (f x₀ a) + deriv (fun t ↦ φ x₀ t) t₀))) := by
      have hq := (tendsto_right_diff_quot hd_comp).neg
      refine hq.congr fun h ↦ ?_
      simp only [y, trajectory_initial]
      ring
    have h3 : Tendsto (fun h : ℝ ↦ h⁻¹ * (1 - Real.exp (-«λ» * h)) * u x₀ t₀) (𝓝[>] 0)
        (𝓝 («λ» * u x₀ t₀)) :=
      (tendsto_one_sub_exp_div «λ»).mul_const (u x₀ t₀)
    refine (h1.mul h2 |>.add h3).congr fun h ↦ ?_
    ring
  have hℓ_int_cont : ContinuousOn (fun ζ : ℝ ↦ Real.exp (-«λ» * (ζ - t₀)) * ℓ (y ζ) a ζ)
      (Set.Icc t₀ T) := by
    have hexp_c : ContinuousOn (fun ζ : ℝ ↦ Real.exp (-«λ» * (ζ - t₀))) (Set.Icc t₀ T) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hℓ_y : ContinuousOn (fun ζ : ℝ ↦ ℓ (y ζ) a ζ) (Set.Icc t₀ T) :=
      hℓ_cont.comp (hy_cont.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun ζ hζ ↦ ⟨trivial, ha, ht₀.1.trans hζ.1, hζ.2⟩
    exact hexp_c.mul hℓ_y
  have hlim_rhs : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ ζ in t₀..(t₀ + h),
      Real.exp (-«λ» * (ζ - t₀)) * ℓ (y ζ) a ζ) (𝓝[>] 0) (𝓝 (ℓ x₀ a t₀)) := by
    simpa [y, trajectory_initial] using tendsto_right_integral_avg ht₀.2 hℓ_int_cont
  have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
    filter_upwards [self_mem_nhdsWithin, hev_dpp] with h (hh : 0 < h) hineq
    exact mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hh.le))
  rw [real_inner_comm] at hlim_ineq
  linarith

private lemma backward_trajectory_constControl_eq {f : Euc d → Euc m → Euc d}
    {A : Set (Euc m)} {T t₀ h : ℝ} {x₀ : Euc d} {a : Euc m}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖f x b - f y b‖ ≤ L * ‖x - y‖)
    (ha : a ∈ A) (hh0 : 0 ≤ h) (hht₀ : h ≤ t₀) (ht₀T : t₀ ≤ T) :
    let negf : Euc d → Euc m → Euc d := fun x b ↦ -f x b
    let z := trajectory negf T x₀ 0 (constControl a)
    ∀ s ∈ Set.Icc (t₀ - h) t₀,
      trajectory f T (z h) (t₀ - h) (constControl a) s = z (t₀ - s) := by
  intro negf z s hs
  have hneg_cont : ContinuousOn (Function.uncurry negf) (Set.univ ×ˢ A) := hf_cont.neg
  have hneg_bdd : Bornology.IsBounded (Function.uncurry negf '' (Set.univ ×ˢ A)) := by
    obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
    refine ⟨R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hm := hR (Set.mem_image_of_mem _ hp)
    simpa [negf, Metric.mem_closedBall, dist_zero_right, Function.uncurry] using hm
  have hneg_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖negf x b - negf y b‖ ≤ L * ‖x - y‖ := by
    obtain ⟨L, hL, hlip⟩ := hf_lip
    refine ⟨L, hL, fun x y b hb ↦ ?_⟩
    dsimp [negf]; rw [neg_sub_neg, norm_sub_rev]; exact hlip x y b hb
  have hα : constControl a ∈ admissibleControls A := constControl_mem_admissibleControls ha
  have hhT : h ≤ T := (hht₀.trans ht₀T)
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    continuousOn_trajectory hneg_cont hneg_bdd hneg_lip le_rfl (hh0.trans hhT) hα
  have hz_int : ∀ r ∈ Set.Icc 0 T, z r = x₀ + ∫ u in 0..r, -f (z u) a := fun r hr ↦ by
    simpa [z, negf, constControl_apply] using
      trajectory_eq_add_intervalIntegral (x := x₀) hneg_cont hneg_bdd hneg_lip le_rfl
        (hh0.trans hhT) hα r hr
  have hint_0h : IntervalIntegrable (fun u ↦ -f (z u) a) volume 0 h := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hh0).mpr ?_
    have hc : ContinuousOn (fun u ↦ -f (z u) a) (Set.Icc 0 h) :=
      (hf_cont.comp ((hz_cont.mono (Set.Icc_subset_Icc_right hhT)).prodMk continuousOn_const)
        fun _ _ ↦ ⟨trivial, ha⟩).neg
    exact hc.integrableOn_Icc
  have hw_cont : ContinuousOn (fun r ↦ z (t₀ - r)) (Set.Icc (t₀ - h) t₀) :=
    hz_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1, hhT]⟩
  have hw_sol : ∀ r ∈ Set.Icc (t₀ - h) t₀,
      z (t₀ - r) = z h + ∫ u in (t₀ - h)..r, f (z (t₀ - u)) (constControl a u) := by
    intro r hr
    have hr0 : 0 ≤ t₀ - r := by linarith [hr.2]
    have hrh : t₀ - r ≤ h := by linarith [hr.1]
    have hzh := hz_int h ⟨hh0, hhT⟩
    have hzr := hz_int (t₀ - r) ⟨hr0, hrh.trans hhT⟩
    have hi1 : IntervalIntegrable (fun u ↦ -f (z u) a) volume 0 (t₀ - r) :=
      hint_0h.mono_set (by rw [uIcc_of_le hr0, uIcc_of_le hh0]; exact Set.Icc_subset_Icc_right hrh)
    have hi2 : IntervalIntegrable (fun u ↦ -f (z u) a) volume (t₀ - r) h :=
      hint_0h.mono_set (by rw [uIcc_of_le hrh, uIcc_of_le hh0]; exact Set.Icc_subset_Icc_left hr0)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsub : ∫ u in (t₀ - r)..h, f (z u) a = ∫ u in (t₀ - h)..r, f (z (t₀ - u)) a := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ f (z u) a) t₀
        (a := t₀ - h) (b := r)
      simpa [sub_sub_cancel] using hcomp.symm
    have hneg_int : ∫ u in (t₀ - r)..h, -f (z u) a = -(∫ u in (t₀ - r)..h, f (z u) a) :=
      intervalIntegral.integral_neg
    simp only [constControl_apply]
    calc z (t₀ - r) = x₀ + ∫ u in 0..(t₀ - r), -f (z u) a := hzr
      _ = x₀ + (∫ u in 0..h, -f (z u) a) - ∫ u in (t₀ - r)..h, -f (z u) a := by
          rw [← hsplit]; abel
      _ = z h + ∫ u in (t₀ - r)..h, f (z u) a := by rw [← hzh, hneg_int, sub_neg_eq_add]
      _ = z h + ∫ u in (t₀ - h)..r, f (z (t₀ - u)) a := by rw [hsub]
  have heq_t₀ := eqOn_trajectory_of_eq_add_intervalIntegral (x := z h) hf_cont hf_bdd hf_lip
    (by linarith) (by linarith) hα hw_cont hw_sol hs
  rw [← trajectory_horizon_congr (x := z h) hf_cont hf_bdd hf_lip (by linarith) (by linarith) ht₀T
    hα hs]
  exact heq_t₀.symm

/-- Necessity `(i) → (iii)` of Lemma 2.2 on `\Omega \times (0, T)`: if
`u \in \mathrm{BUC}(\Omega \times [0, T])` satisfies `SatisfiesDriftDPPOn`, then `u` is a
viscosity supersolution of `\partial_t u - \lambda u - H(x, t, \nabla_x u) \ge 0` on
`\Omega \times (0, T)`. -/
theorem isDriftHJSupersolutionOn_of_satisfiesDriftDPPOn {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hdpp : SatisfiesDriftDPPOn A f ℓ T «λ» Ω u) :
    IsDriftHJSupersolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u := by
  refine ⟨hu_buc.continuousOn.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self), ?_⟩
  intro x₀ hx₀ t₀ ht₀ φ hφ hmin
  have hfc : ContinuousOn (fun a ↦ f x₀ a) A :=
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha ↦ ⟨trivial, ha⟩
  have hℓc : ContinuousOn (fun a ↦ ℓ x₀ a t₀) A :=
    hℓ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun _ ha ↦ ⟨trivial, ha, Set.Ioo_subset_Icc_self ht₀⟩
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_eq_stoppingHamiltonian hA_comp hA_ne hfc hℓc
  rw [← ha_eq]
  suffices hact :
      -inner ℝ (f x₀ a) (gradient (fun x ↦ φ x t₀) x₀) - ℓ x₀ a t₀ ≤
        deriv (fun t ↦ φ x₀ t) t₀ - «λ» * u x₀ t₀ by linarith
  let negf : Euc d → Euc m → Euc d := fun x b ↦ -f x b
  have hneg_cont : ContinuousOn (Function.uncurry negf) (Set.univ ×ˢ A) := hf_cont.neg
  have hneg_bdd : Bornology.IsBounded (Function.uncurry negf '' (Set.univ ×ˢ A)) := by
    obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
    refine ⟨R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simpa [negf, Metric.mem_closedBall, dist_zero_right, Function.uncurry] using
      hR (Set.mem_image_of_mem _ hp)
  have hneg_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖negf x b - negf y b‖ ≤ L * ‖x - y‖ := by
    obtain ⟨L, hL, hlip⟩ := hf_lip
    refine ⟨L, hL, fun x y b hb ↦ ?_⟩
    dsimp [negf]; rw [neg_sub_neg, norm_sub_rev]; exact hlip x y b hb
  let α := constControl a
  have hα : α ∈ admissibleControls A := constControl_mem_admissibleControls ha
  let z := trajectory negf T x₀ 0 α
  have hz0 : z 0 = x₀ := trajectory_initial negf T x₀ 0 α
  have hT_pos : 0 < T := ht₀.1.trans ht₀.2
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    continuousOn_trajectory hneg_cont hneg_bdd hneg_lip le_rfl hT_pos.le hα
  have hz_nhds : Tendsto (fun h : ℝ ↦ (z h, t₀ - h)) (𝓝[>] 0)
      (𝓝[Ω ×ˢ Set.Ioo 0 T] (x₀, t₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hz_at0 : ContinuousWithinAt z (Set.Ici 0) 0 :=
        (hz_cont 0 (left_mem_Icc.mpr hT_pos.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT_pos)
      have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 x₀) := by
        simpa [hz0] using hz_at0.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have ht_lim : Tendsto (fun h : ℝ ↦ t₀ - h) (𝓝[>] 0) (𝓝 t₀) := by
        have h0 : Tendsto (fun h : ℝ ↦ t₀ - h) (𝓝 0) (𝓝 (t₀ - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact hz_lim.prodMk_nhds ht_lim
    · obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
      let M := driftBound A negf
      let δ := min (min t₀ (T - t₀)) (R / (M + 1))
      have hδ_pos : 0 < δ := lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
        (div_pos hR_pos (by linarith [driftBound_nonneg A negf]))
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
      have hh_t₀ : h < t₀ := lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hh_T : h < T - t₀ := lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hh_R : h < R / (M + 1) := lt_of_lt_of_le hh.2 (min_le_right _ _)
      have hz_ball : z h ∈ Metric.ball x₀ R := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hle := norm_trajectory_sub_le (x := x₀) hneg_cont hneg_bdd hneg_lip le_rfl
          hT_pos.le hα ⟨hh.1.le, by linarith⟩
        rw [sub_zero] at hle
        have hM_nn : 0 ≤ M := driftBound_nonneg A negf
        have hMh : M * h ≤ (M + 1) * h := by nlinarith [hh.1]
        have hlt : (M + 1) * h < R := (lt_div_iff₀' (by linarith)).mp hh_R
        linarith
      exact ⟨hR_sub hz_ball, by linarith [hh.1, hh_T], by linarith [hh.1]⟩
  have hev_min : ∀ᶠ h : ℝ in 𝓝[>] 0,
      u x₀ t₀ - φ x₀ t₀ ≤ u (z h) (t₀ - h) - φ (z h) (t₀ - h) :=
    hz_nhds.eventually hmin
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let M := driftBound A negf
  let δ₀ := min (min t₀ (T - t₀)) (R / (M + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    (div_pos hR_pos (by linarith [driftBound_nonneg A negf]))
  have hev_dpp : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (φ (z h) (t₀ - h) - φ x₀ t₀) + (1 - Real.exp (-«λ» * h)) * u x₀ t₀ ≤
        ∫ ζ in (t₀ - h)..t₀, Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos, hev_min] with h hh hmin_h
    have hh_t₀ : h < t₀ := lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hh_T : h < T - t₀ := lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hh_R : h < R / (M + 1) := lt_of_lt_of_le hh.2 (min_le_right _ _)
    let y_h := trajectory f T (z h) (t₀ - h) α
    have hy_eq : ∀ s ∈ Set.Icc (t₀ - h) t₀, y_h s = z (t₀ - s) :=
      backward_trajectory_constControl_eq hf_cont hf_bdd hf_lip ha hh.1.le hh_t₀.le ht₀.2.le
    have hy_in : ∀ s ∈ Set.Icc (t₀ - h) t₀, y_h s ∈ Ω := fun s hs ↦ by
      rw [hy_eq s hs]
      apply hR_sub
      rw [Metric.mem_ball, dist_eq_norm]
      have hle := norm_trajectory_sub_le (x := x₀) (s := t₀ - s) hneg_cont hneg_bdd hneg_lip le_rfl
        hT_pos.le hα ⟨by linarith [hs.2], by linarith [hs.1, hh_T, hh_t₀]⟩
      rw [sub_zero] at hle
      have hM_nn : 0 ≤ M := driftBound_nonneg A negf
      have hMh : M * (t₀ - s) ≤ (M + 1) * h := by nlinarith [hs.1, hs.2, hh.1]
      have hlt : (M + 1) * h < R := (lt_div_iff₀' (by linarith)).mp hh_R
      linarith
    have hy_start : y_h (t₀ - h) = z h := trajectory_initial f T (z h) (t₀ - h) α
    have hy_end : y_h t₀ = x₀ := by
      rw [hy_eq t₀ (right_mem_Icc.mpr (sub_le_self t₀ hh.1.le)), sub_self]; exact hz0
    have ht₀_lt_ex : t₀ < exitTime f T Ω (z h) (t₀ - h) α := by
      have hex_x₀ : t₀ < exitTime f T Ω x₀ t₀ α :=
        lt_exitTime_of_mem hΩ hx₀ ht₀.1.le ht₀.2 hf_cont hf_bdd hf_lip hα
      classical
      rw [exitTime_def]; split_ifs with hex
      · refine lt_min (hex_x₀.trans_le (le_csInf hex fun τ hτ ↦ ?_)) ht₀.2
        have ht₀_lt_τ : t₀ < τ := lt_of_not_ge fun hτ_le ↦ hτ.2 (hy_in τ ⟨hτ.1, hτ_le⟩)
        by_cases hτT : τ ≤ T
        · have hflow : trajectory f T (z h) (t₀ - h) α τ = trajectory f T x₀ t₀ α τ := by
            have hfl := trajectory_flow (x := z h) hf_cont hf_bdd hf_lip (t := t₀ - h) (t₁ := t₀)
              (sub_nonneg.mpr hh_t₀.le) (sub_le_self t₀ hh.1.le) ht₀.2.le hα ⟨ht₀_lt_τ.le, hτT⟩
            dsimp only [y_h] at hy_end
            rw [hy_end] at hfl
            exact hfl.symm
          rw [exitTime_def, ite_eq_left ⟨τ, ht₀_lt_τ.le, hflow ▸ hτ.2⟩]
          exact (min_le_left _ _).trans (csInf_le ⟨t₀, fun _ hr ↦ hr.1⟩
            ⟨ht₀_lt_τ.le, hflow ▸ hτ.2⟩)
        · exact (exitTime_le f T Ω x₀ t₀ α).trans (le_of_not_ge hτT)
      · exact ht₀.2
    have hzh_in : z h ∈ Ω := hy_start ▸ hy_in (t₀ - h) (left_mem_Icc.mpr (by linarith [hh.1]))
    have hdpp_h := hdpp α hα (z h) hzh_in
      (t₀ - h) ⟨by linarith [hh_t₀], (by linarith [hh.1] : t₀ - h ≤ t₀).trans ht₀.2.le⟩ (t₀ - h)
      (left_mem_Icc.mpr (le_exitTime ((by linarith [hh.1] : t₀ - h ≤ t₀).trans ht₀.2.le) α))
      t₀ ⟨by linarith [hh.1], ht₀_lt_ex⟩
    have hα_app : ∀ ζ, α ζ = a := fun _ ↦ rfl
    have hdpp_h' : u (z h) (t₀ - h) - Real.exp (-«λ» * h) * u x₀ t₀ ≤
        ∫ ζ in (t₀ - h)..t₀, Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ := by
      have h1 : Real.exp (-«λ» * (t₀ - h - (t₀ - h))) * u (y_h (t₀ - h)) (t₀ - h) -
          Real.exp (-«λ» * (t₀ - (t₀ - h))) * u (y_h t₀) t₀ ≤
          ∫ ζ in (t₀ - h)..t₀, Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (y_h ζ) (α ζ) ζ := hdpp_h
      rw [hy_start, hy_end, sub_self, mul_zero, Real.exp_zero, one_mul,
        show t₀ - (t₀ - h) = h by ring] at h1
      refine h1.trans_eq (intervalIntegral.integral_congr fun ζ hζ ↦ ?_)
      rw [uIcc_of_le (by linarith [hh.1])] at hζ
      rw [hy_eq ζ hζ, hα_app]
    linarith
  have hd_comp : HasDerivWithinAt (fun r ↦ φ (z r) (t₀ - r))
      (inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (-f x₀ a) - deriv (fun t ↦ φ x₀ t) t₀)
      (Set.Ici 0) 0 := by
    let ψ : Euc d → ℝ → ℝ := fun x r ↦ φ x (t₀ - r)
    have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (x₀, 0) := by
      have hmap : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ (q.1, t₀ - q.2)) :=
        contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
      have hmap0 : ContDiffAt ℝ 1 (fun q : Euc d × ℝ ↦ (q.1, t₀ - q.2)) (x₀, (0 : ℝ)) :=
        hmap.contDiffAt
      have hφ0 : ContDiffAt ℝ 1 (Function.uncurry φ)
          ((fun q : Euc d × ℝ ↦ (q.1, t₀ - q.2)) (x₀, (0 : ℝ))) := by
        simpa [sub_zero] using hφ
      exact hφ0.comp (x₀, (0 : ℝ)) hmap0
    have hd_z : HasDerivWithinAt z (-f x₀ a) (Set.Ici 0) 0 := by
      simpa [negf] using
        hasDerivWithinAt_trajectory_constControl_Ici hneg_cont hneg_bdd hneg_lip le_rfl hT_pos ha
    have hc := hasDerivWithinAt_comp_pair hψ_cd hz0 hd_z
    have hgrad_eq : gradient (fun x ↦ ψ x 0) x₀ = gradient (fun x ↦ φ x t₀) x₀ := by
      simp [ψ, sub_zero]
    have hderiv_eq : deriv (fun r ↦ ψ x₀ r) 0 = -deriv (fun t ↦ φ x₀ t) t₀ := by
      have hd_sub : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub t₀
      have hd_φt : HasDerivAt (fun t : ℝ ↦ φ x₀ t) (deriv (fun t ↦ φ x₀ t) t₀) t₀ := by
        have hp : HasDerivAt (fun t : ℝ ↦ (x₀, t)) ((0 : Euc d), (1 : ℝ)) t₀ :=
          (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
        have hcomp := (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀ hp
        exact hcomp.deriv ▸ hcomp
      have hd_φt0 : HasDerivAt (fun t : ℝ ↦ φ x₀ t) (deriv (fun t ↦ φ x₀ t) t₀) (t₀ - 0) := by
        simpa [sub_zero] using hd_φt
      have hcomp_t : HasDerivAt (fun r : ℝ ↦ φ x₀ (t₀ - r))
          (deriv (fun t ↦ φ x₀ t) t₀ * (-1)) 0 := hd_φt0.comp (0 : ℝ) hd_sub
      simpa [ψ] using hcomp_t.deriv
    rw [hgrad_eq, hderiv_eq] at hc
    simpa [ψ, sub_eq_add_neg] using hc
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ *
      ((φ (z h) (t₀ - h) - φ x₀ t₀) + (1 - Real.exp (-«λ» * h)) * u x₀ t₀)) (𝓝[>] 0)
      (𝓝 ((inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (-f x₀ a) - deriv (fun t ↦ φ x₀ t) t₀) +
        «λ» * u x₀ t₀)) := by
    have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (z h) (t₀ - h) - φ x₀ t₀)) (𝓝[>] 0)
        (𝓝 (inner ℝ (gradient (fun x ↦ φ x t₀) x₀) (-f x₀ a) - deriv (fun t ↦ φ x₀ t) t₀)) := by
      simpa [hz0, sub_zero] using tendsto_right_diff_quot hd_comp
    have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ * (1 - Real.exp (-«λ» * h)) * u x₀ t₀) (𝓝[>] 0)
        (𝓝 («λ» * u x₀ t₀)) :=
      (tendsto_one_sub_exp_div «λ»).mul_const (u x₀ t₀)
    refine (h1.add h2).congr fun h ↦ ?_
    ring
  have hlim_rhs : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ ζ in (t₀ - h)..t₀,
      Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ) (𝓝[>] 0) (𝓝 (ℓ x₀ a t₀)) := by
    let g₁ : ℝ → ℝ := fun u ↦ ℓ (z u) a (t₀ - u)
    have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 (min t₀ (T - t₀))) := by
      have hmin_le_T : min t₀ (T - t₀) ≤ T := (min_le_left _ _).trans ht₀.2.le
      refine (hℓ_cont.comp ((hz_cont.mono (Set.Icc_subset_Icc_right hmin_le_T)).prodMk
        (continuousOn_const.prodMk (continuous_const.sub continuous_id).continuousOn)) ?_)
      intro u hu
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_Icc, Pi.sub_apply, id_eq, true_and]
      exact ⟨ha, by linarith [hu.2, min_le_left t₀ (T - t₀)], by linarith [hu.1, ht₀.2]⟩
    have hmin_pos : 0 < min t₀ (T - t₀) := lt_min ht₀.1 (sub_pos.mpr ht₀.2)
    have hg₁_at0 : ContinuousWithinAt g₁ (Set.Ici 0) 0 :=
      (hg₁_cont 0 (left_mem_Icc.mpr hmin_pos.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hmin_pos)
    have hg₁0 : g₁ 0 = ℓ x₀ a t₀ := by simp [g₁, hz0]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
      (hg₁_at0 (Metric.ball_mem_nhds _ (half_pos hε)))
    let Mℓ := |ℓ x₀ a t₀| + ε / 2
    let Cexp := 2 * (|«λ»| + 1) * (Mℓ + 1)
    let δ := min (min (min t₀ (T - t₀)) δ₁) (min (1 / (|«λ»| + 1)) ((ε / 2) / Cexp))
    have hδ_pos : 0 < δ := lt_min (lt_min hmin_pos hδ₁_pos)
      (lt_min (div_pos one_pos (by positivity)) (div_pos (half_pos hε) (by positivity)))
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ_pos] with h (hh0 : 0 < h) hh
    have hh_min : h < min t₀ (T - t₀) :=
      lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hh_δ₁ : h < δ₁ :=
      lt_of_lt_of_le hh.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hh_one : h < 1 / (|«λ»| + 1) :=
      lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hh_C : h < (ε / 2) / Cexp :=
      lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hint_diff :
        h⁻¹ * (∫ ζ in (t₀ - h)..t₀, Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ) -
          ℓ x₀ a t₀ =
        h⁻¹ * ∫ ζ in (t₀ - h)..t₀,
          (Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ - ℓ x₀ a t₀) := by
      rw [intervalIntegral.integral_sub]
      · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_sub]
        field_simp [hh0.ne']; ring
      · refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr ?_
        have hc : ContinuousOn
            (fun ζ ↦ Real.exp (-«λ» * (ζ - (t₀ - h))) * g₁ (t₀ - ζ)) (Set.Icc (t₀ - h) t₀) :=
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
            (hg₁_cont.comp (continuous_const.sub continuous_id).continuousOn
              fun ζ hζ ↦ ⟨by linarith [hζ.2], by linarith [hζ.1, hh_min]⟩)
        have hfun : (fun ζ ↦ Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ) =
            (fun ζ ↦ Real.exp (-«λ» * (ζ - (t₀ - h))) * g₁ (t₀ - ζ)) := by
          ext ζ; simp [g₁, sub_sub_cancel]
        rw [hfun]
        exact hc.integrableOn_Icc
      · exact intervalIntegrable_const
    rw [Real.dist_eq, hint_diff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh0.le)]
    have hbd : ‖∫ ζ in (t₀ - h)..t₀,
        (Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ - ℓ x₀ a t₀)‖ ≤
        (ε / 2 + Cexp * h) * |t₀ - (t₀ - h)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ζ hζ ↦ ?_
      rw [uIoc_of_le (by linarith)] at hζ
      have hu_nn : 0 ≤ t₀ - ζ := by linarith [hζ.2]
      have hu_lt : t₀ - ζ < δ₁ := by linarith [hζ.1, hh_δ₁]
      have hu_dist : dist (t₀ - ζ) 0 < δ₁ := by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
      have hg₁_close : |g₁ (t₀ - ζ) - ℓ x₀ a t₀| < ε / 2 := by
        have hm := hδ₁ ⟨hu_dist, hu_nn⟩
        rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hg₁0] at hm
      have hg₁_abs : |g₁ (t₀ - ζ)| ≤ Mℓ := by
        dsimp [Mℓ]; linarith [abs_sub_abs_le_abs_sub (g₁ (t₀ - ζ)) (ℓ x₀ a t₀)]
      have harg_le : |-«λ» * (ζ - (t₀ - h))| ≤ (|«λ»| + 1) * h := by
        rw [abs_mul, abs_neg «λ», abs_of_nonneg (show 0 ≤ ζ - (t₀ - h) by linarith [hζ.1])]
        have h1 : |«λ»| * (ζ - (t₀ - h)) ≤ |«λ»| * h :=
          mul_le_mul_of_nonneg_left (by linarith [hζ.2]) (abs_nonneg «λ»)
        linarith
      have harg_one : |-«λ» * (ζ - (t₀ - h))| ≤ 1 := by
        have hlt1 : (|«λ»| + 1) * h < 1 := (lt_div_iff₀' (by positivity)).mp hh_one
        linarith
      have hexp_sub : |Real.exp (-«λ» * (ζ - (t₀ - h))) - 1| ≤ 2 * (|«λ»| + 1) * h := by
        have h1 := Real.abs_exp_sub_one_le harg_one
        linarith [show 2 * ((|«λ»| + 1) * h) = 2 * (|«λ»| + 1) * h by ring]
      have hdecomp : Real.exp (-«λ» * (ζ - (t₀ - h))) * g₁ (t₀ - ζ) - ℓ x₀ a t₀ =
          (Real.exp (-«λ» * (ζ - (t₀ - h))) - 1) * g₁ (t₀ - ζ) + (g₁ (t₀ - ζ) - ℓ x₀ a t₀) := by
        ring
      rw [Real.norm_eq_abs, show ℓ (z (t₀ - ζ)) a ζ = g₁ (t₀ - ζ) by simp [g₁, sub_sub_cancel],
        hdecomp]
      have hprod_le : |(Real.exp (-«λ» * (ζ - (t₀ - h))) - 1) * g₁ (t₀ - ζ)| ≤ Cexp * h := by
        rw [abs_mul]
        have h1 := mul_le_mul hexp_sub hg₁_abs (abs_nonneg _) (by positivity)
        have h2 : 2 * (|«λ»| + 1) * h * Mℓ ≤ Cexp * h := by
          dsimp [Cexp]; nlinarith [hh0, abs_nonneg «λ»]
        linarith
      linarith [abs_add_le ((Real.exp (-«λ» * (ζ - (t₀ - h))) - 1) * g₁ (t₀ - ζ))
        (g₁ (t₀ - ζ) - ℓ x₀ a t₀)]
    rw [Real.norm_eq_abs, show t₀ - (t₀ - h) = h by ring, abs_of_pos hh0] at hbd
    have hmul_bd : h⁻¹ * |∫ ζ in (t₀ - h)..t₀,
        (Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ - ℓ x₀ a t₀)| ≤
        ε / 2 + Cexp * h := by
      calc h⁻¹ * |∫ ζ in (t₀ - h)..t₀,
            (Real.exp (-«λ» * (ζ - (t₀ - h))) * ℓ (z (t₀ - ζ)) a ζ - ℓ x₀ a t₀)|
          ≤ h⁻¹ * ((ε / 2 + Cexp * h) * h) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
        _ = ε / 2 + Cexp * h := by field_simp [hh0.ne']
    have hCh_lt : Cexp * h < ε / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < Cexp)).mp hh_C
      linarith
    linarith
  have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
    filter_upwards [self_mem_nhdsWithin, hev_dpp] with h (hh : 0 < h) hineq
    exact mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hh.le))
  rw [real_inner_comm, inner_neg_left] at hlim_ineq
  linarith

end DPPMotivation

end Papers.arxiv_2012_07705
