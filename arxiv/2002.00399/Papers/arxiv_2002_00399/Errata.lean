/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.Defs

import Papers.arxiv_2002_00399.PeakonODE
import Papers.arxiv_2002_00399.QHWZSystem

/-!
# Peakon ODE Converse Counterexamples and Proposition 2.2 Refutation

This module formalizes compiling Lean 4 counterexamples and sharp characterizations for the
Section 2 auxiliary statements in *Non-uniqueness for the ab-family of equations* by John Holmes
and Rajan Puri (`arXiv:2002.00399v1`), verifying on genuine intended-domain objects why each guard
in `PeakonODE.lean` and `QHWZSystem.lean` is necessary. Full discussion is given in `README.md`.

## Main declarations

- `Papers.arxiv_2002_00399.exists_coincident_peaks_weakSolution_not_ode`: counterexample to the
  unrestricted forward (`⇒`) implication of Lemma 2.1 with smooth trajectories, `a = 1 ≠ 0`,
  `b = 2`, and strictly nonzero momenta `p₁ = 2`, `p₂ = 1` at coincident peaks `q₁ = q₂ = 0`.
- `Papers.arxiv_2002_00399.exists_vanishing_momentum_weakSolution_not_ode`: counterexample to the
  unrestricted forward (`⇒`) implication of Lemma 2.1 with smooth trajectories, `a = 1 ≠ 0`,
  `b = 2`, distinct peak positions `q₁(t) = t ≠ -1 = q₂(t)` on `I = (0, 1)`, and `p₂ = 1 ≠ 0` when
  `p₁ = 0`.
- `Papers.arxiv_2002_00399.exists_discontinuous_peaks_weakSolution_not_ode`: counterexample to the
  forward (`⇒`) implication of Lemma 2.1 when continuity of `(q₁, q₂, p₁, p₂)` is omitted while
  `q₁(t) ≠ q₂(t)`, `p₁(t) ≠ 0`, `p₂(t) ≠ 0` hold everywhere on an open interval `I`.
- `Papers.arxiv_2002_00399.exists_pos_abKernelFactor_eq_zero`: for every `a < 0` or `a > 1`, the
  kernel factor `abKernelFactor a` vanishes at `μ = (1 / 2) log ((3a - 1) / (a - 1)) > 0`.
- `Papers.arxiv_2002_00399.forall_nonneg_abKernelFactor_ne_zero_iff`: sharp parameter
  characterization `(∀ μ ≥ 0, abKernelFactor a μ ≠ 0) ↔ a ∈ Set.Ioc 0 1`.
- `Papers.arxiv_2002_00399.exists_isQHWZSol_finite_time_blowup`: finite-time blowup
  (`|z(t)| → +∞` as `t → T_max⁻` with `0 < T_max ≤ 5 / 4`) for Eq. (12) at `a = 2`, `b = -8`,
  `μ = (1 / 2) log (5 / 4) ∈ (0, 1)`, and genuine two-peakon initial data
  `(h₀, w₀, z₀) = (3, 1, -2)` while `0 < μ ≤ q(t) < (1 / 2) log 5` holds on `[0, T_max)`.
- `Papers.arxiv_2002_00399.not_bounded_isQHWZSol_of_nonneg_twoPeakon`: disproof of uniform
  `(h, w, z)` boundedness on `0 ≤ q` for `IsQHWZSol` at genuine two-peakon initial data
  `(3, 1, -2)`.
- `Papers.arxiv_2002_00399.exists_twoPeakon_not_bounded_of_nonneg`: disproof of global
  `0 ≤ q₂ - q₁` boundedness directly on genuine `4 × 4` two-peakon ODE trajectories
  (`IsTwoPeakonODESol`) with `a ≠ 0`, `μ ∈ (0, 1)`, `abKernelFactor a μ ∈ (a, 2a)`, and nonzero
  initial momenta `p₁₀, p₂₀ ≠ 0`.

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2, Lemma 2.1, Eqs. (7)–(8) (lines 195–208):
    `Papers.arxiv_2002_00399.exists_coincident_peaks_weakSolution_not_ode`,
    `Papers.arxiv_2002_00399.exists_vanishing_momentum_weakSolution_not_ode`,
    `Papers.arxiv_2002_00399.exists_discontinuous_peaks_weakSolution_not_ode` (paired with the
    sharp equivalence `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_iff_ode` in
    `PeakonODE.lean`).
  - Section 2, `L_a(μ)` non-vanishing remark on `μ ≥ 0` (line 267):
    `Papers.arxiv_2002_00399.exists_pos_abKernelFactor_eq_zero`,
    `Papers.arxiv_2002_00399.forall_nonneg_abKernelFactor_ne_zero_iff`.
  - Section 2, Proposition 2.2 and Eq. (12) uniform boundedness claim (lines 272–276):
    `Papers.arxiv_2002_00399.exists_isQHWZSol_finite_time_blowup`,
    `Papers.arxiv_2002_00399.not_bounded_isQHWZSol_of_nonneg_twoPeakon`,
    `Papers.arxiv_2002_00399.exists_twoPeakon_not_bounded_of_nonneg` (paired with the boundedness
    results `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_abKernelFactor_ne_zero` and
    `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_nonneg_of_mem_Ioo` in `QHWZSystem.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open Filter Set TopologicalSpace
open scoped ContDiff Topology

/-! ## 1. Peakon ODE Converse Counterexamples: Coincident Peaks, Vanishing Momentum, Discontinuity
-/

/-- Counterexample to the unrestricted PDE-to-ODE implication at coincident peak positions: with
`a = 1 ≠ 0`, `b = 2`, smooth constant trajectories `q₁ = 0`, `q₂ = 0`, and strictly nonzero momenta
`p₁ = 2`, `p₂ = 1`, `twoPeakonProfile q₁ q₂ p₁ p₂` equals the stationary single peakon
`(x, t) ↦ peakonProfile 3 0 x` and hence solves `IsABWeakSolution 1 2 Set.univ`, yet
`(q₁, q₂, p₁, p₂)` violates `IsTwoPeakonODESol 1 2 Set.univ` because `q₁'(0) = 0 ≠ 2`. -/
theorem exists_coincident_peaks_weakSolution_not_ode :
    ∃ (a b : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      a ≠ 0 ∧ ContDiff ℝ ∞ q₁ ∧ ContDiff ℝ ∞ q₂ ∧ ContDiff ℝ ∞ p₁ ∧ ContDiff ℝ ∞ p₂ ∧
      (∀ t, p₁ t ≠ 0) ∧ (∀ t, p₂ t ≠ 0) ∧
      IsABWeakSolution a b Set.univ (twoPeakonProfile q₁ q₂ p₁ p₂) ∧
      ¬ IsTwoPeakonODESol a b Set.univ q₁ q₂ p₁ p₂ := by
  refine ⟨1, 2, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 1,
    one_ne_zero, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ two_ne_zero, fun _ ↦ one_ne_zero, ?_, ?_⟩
  · have hprof : twoPeakonProfile (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) =
        fun x t ↦ peakonProfile 3 (0 + (1 - 1) * 3 ^ 2 * t) x := by
      ext x t
      have h0 : (0 : ℝ) + (1 - 1) * 3 ^ 2 * t = 0 := by ring
      rw [twoPeakonProfile_def, peakonProfile_def, peakonProfile_def, h0, peakonProfile_def]
      ring
    rw [hprof]
    exact singlePeakon_isABWeakSolution 1 2 3 0
  · intro hode
    have hq₁ := (isTwoPeakonODESol_iff.mp hode 0 (mem_univ 0)).1
    have heq : twoPeakonQ1RHS 1 0 0 2 1 = 0 := hq₁.unique (hasDerivAt_const 0 (0 : ℝ))
    rw [twoPeakonQ1RHS_def] at heq
    simp only [sub_self, abs_zero, neg_zero, mul_zero, Real.exp_zero] at heq
    norm_num at heq

/-- Counterexample to the unrestricted PDE-to-ODE implication when one momentum vanishes while peak
positions remain distinct: with `a = 1 ≠ 0`, `b = 2`, `I = (0, 1)`, `q₁(t) = t`, `q₂(t) = -1` (so
`q₁(t) ≠ q₂(t)` on `I`), `p₁(t) = 0`, and `p₂(t) = 1 ≠ 0`, `twoPeakonProfile q₁ q₂ p₁ p₂` reduces to
`(x, t) ↦ peakonProfile 1 (-1) x` and solves `IsABWeakSolution 1 2 (Set.Ioo 0 1)`, yet violates
`IsTwoPeakonODESol 1 2 (Set.Ioo 0 1)` at `t = 1 / 2` because `q₁'(1 / 2) = 1 > 0` whereas
`twoPeakonQ1RHS 1 (1 / 2) (-1) 0 1 < 0`. -/
theorem exists_vanishing_momentum_weakSolution_not_ode :
    ∃ (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      a ≠ 0 ∧ IsOpen I ∧ I.Nonempty ∧
      ContDiffOn ℝ ∞ q₁ I ∧ ContDiffOn ℝ ∞ q₂ I ∧
      ContDiffOn ℝ ∞ p₁ I ∧ ContDiffOn ℝ ∞ p₂ I ∧
      (∀ t ∈ I, q₁ t ≠ q₂ t) ∧ (∀ t ∈ I, p₂ t ≠ 0) ∧
      IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂) ∧
      ¬ IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ := by
  refine ⟨1, 2, Ioo 0 1, fun t ↦ t, fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1,
    one_ne_zero, isOpen_Ioo, ⟨1 / 2, by norm_num⟩,
    contDiffOn_id, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun t ht ↦ by linarith [ht.1], fun _ _ ↦ one_ne_zero, ?_, ?_⟩
  · have hprof : twoPeakonProfile (fun t ↦ t) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 1) =
        fun x t ↦ peakonProfile 1 (-1 + (1 - 1) * 1 ^ 2 * t) x := by
      ext x t
      have h0 : (-1 : ℝ) + (1 - 1) * 1 ^ 2 * t = -1 := by ring
      rw [twoPeakonProfile_def, peakonProfile_zero_left, zero_add, h0]
    rw [hprof]
    exact (singlePeakon_isABWeakSolution 1 2 1 (-1)).mono (subset_univ _)
  · intro hode
    have ht₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hq₁ := (isTwoPeakonODESol_iff.mp hode (1 / 2) ht₀).1
    have heq : twoPeakonQ1RHS 1 (1 / 2) (-1) 0 1 = 1 := hq₁.unique (hasDerivAt_id (1 / 2))
    have hexp : 0 < Real.exp (-2 * |(1 / 2 : ℝ) - -1|) := Real.exp_pos _
    rw [twoPeakonQ1RHS_def] at heq
    linarith

/-- Counterexample to the PDE-to-ODE implication when continuity of `(q₁, q₂, p₁, p₂)` is omitted
while all non-degeneracy conditions (`q₁(t) ≠ q₂(t)`, `p₁(t) ≠ 0`, `p₂(t) ≠ 0`) remain satisfied
everywhere on an open interval `I`: swapping `(q₁(0), p₁(0)) ↔ (q₂(0), p₂(0))` at the single
instant `t = 0` along a local smooth ordered two-peakon ODE trajectory leaves `twoPeakonProfile`
identically unchanged (hence still a weak solution) while destroying continuity and
differentiability of `q₁` at `t = 0`. -/
theorem exists_discontinuous_peaks_weakSolution_not_ode :
    ∃ (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ),
      a ≠ 0 ∧ IsOpen I ∧ I.Nonempty ∧
      (∀ t ∈ I, q₁ t ≠ q₂ t) ∧ (∀ t ∈ I, p₁ t ≠ 0) ∧ (∀ t ∈ I, p₂ t ≠ 0) ∧
      IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂) ∧
      ¬ IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ := by
  have hloc : ∃ r > 0, ∃ q₁ q₂ p₁ p₂ : ℝ → ℝ,
      q₁ 0 = 0 ∧ q₂ 0 = 1 ∧ p₁ 0 = 1 ∧ p₂ 0 = 2 ∧
      IsOrderedTwoPeakonSol 1 2 (Ioo (-r) r) q₁ q₂ p₁ p₂ := by
    rcases exists_maximal_orderedTwoPeakonSol 1 2 0 1 1 2 with
      ⟨δ, hδ, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, _, _, _, _, hord⟩ |
      ⟨δ, hδ, T_max, hT, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, _, _, _, _, hord, _⟩
    · exact ⟨δ, hδ, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, hord.mono fun _ ht ↦ ht.1⟩
    · refine ⟨min δ T_max, lt_min hδ hT, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0,
        hord.mono fun t ht ↦ ⟨by linarith [min_le_left δ T_max, ht.1],
          ht.2.trans_le (min_le_right δ T_max)⟩⟩
  obtain ⟨r, hr, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, hord⟩ := hloc
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := isOrderedTwoPeakonSol_iff.mp hord 0 h0_mem
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r) r ∧ q₁ t < q₂ t ∧ 0 < p₁ t ∧ 0 < p₂ t := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem,
      (hdq₂.sub hdq₁).continuousAt.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < q₂ 0 - q₁ 0)),
      hdp₁.continuousAt.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < p₁ 0)),
      hdp₂.continuousAt.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < p₂ 0))]
      with t ht hq hp₁ hp₂
    exact ⟨ht, sub_pos.mp hq, hp₁, hp₂⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let I : Set ℝ := Metric.ball 0 ε
  have hode_I : IsTwoPeakonODESol 1 2 I q₁ q₂ p₁ p₂ :=
    isTwoPeakonODESol_of_isOrderedTwoPeakonSol
      (hord.mono fun t ht ↦ (hball t ht).1) (fun t ht ↦ (hball t ht).2.1)
  have hweak_I : IsABWeakSolution 1 2 I (twoPeakonProfile q₁ q₂ p₁ p₂) :=
    twoPeakon_isABWeakSolution_of_ode Metric.isOpen_ball hode_I
  let r₁ : ℝ → ℝ := fun t ↦ if t = 0 then q₂ 0 else q₁ t
  let r₂ : ℝ → ℝ := fun t ↦ if t = 0 then q₁ 0 else q₂ t
  let s₁ : ℝ → ℝ := fun t ↦ if t = 0 then p₂ 0 else p₁ t
  let s₂ : ℝ → ℝ := fun t ↦ if t = 0 then p₁ 0 else p₂ t
  refine ⟨1, 2, I, r₁, r₂, s₁, s₂, one_ne_zero, Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self hε⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · simp [r₁, r₂, ht0, hq₁0, hq₂0]
    · simp [r₁, r₂, ht0, (hball t ht).2.1.ne]
  · intro t ht
    by_cases ht0 : t = 0
    · simp [s₁, ht0, hp₂0]
    · simp [s₁, ht0, (hball t ht).2.2.1.ne']
  · intro t ht
    by_cases ht0 : t = 0
    · simp [s₂, ht0, hp₁0]
    · simp [s₂, ht0, (hball t ht).2.2.2.ne']
  · have hprof : twoPeakonProfile r₁ r₂ s₁ s₂ = twoPeakonProfile q₁ q₂ p₁ p₂ := by
      ext x t
      by_cases ht0 : t = 0 <;> simp [twoPeakonProfile_def, r₁, r₂, s₁, s₂, ht0, add_comm]
    rwa [hprof]
  · intro hode_tilde
    have hr₁_cont : ContinuousAt r₁ 0 :=
      (isTwoPeakonODESol_iff.mp hode_tilde 0 (Metric.mem_ball_self hε)).1.continuousAt
    have ht1 : Tendsto r₁ (𝓝[≠] 0) (𝓝 (r₁ 0)) := hr₁_cont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto r₁ (𝓝[≠] 0) (𝓝 (q₁ 0)) :=
      (hdq₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_iff.mpr (.of_forall fun t (ht : t ≠ 0) ↦ by simp [r₁, ht]))
    have heq0 : r₁ 0 = q₁ 0 := tendsto_nhds_unique ht1 ht2
    simp [r₁, hq₁0, hq₂0] at heq0

/-! ## 2. Zero-Crossing Counterexample and Sharp Non-Vanishing Characterization for `L_a(μ)` -/

/-- For every `a < 0` or `a > 1`, `abKernelFactor a μ = 0` at the strictly positive point
`μ = (1 / 2) log ((3a - 1) / (a - 1)) > 0`, refuting non-vanishing of `L_a(μ)` on `μ ≥ 0` across all
`a ≠ 0`. -/
theorem exists_pos_abKernelFactor_eq_zero {a : ℝ} (ha : a < 0 ∨ 1 < a) :
    ∃ μ > 0, abKernelFactor a μ = 0 := by
  have ha1 : a - 1 ≠ 0 := by rcases ha with h | h <;> linarith
  have ha3 : 3 * a - 1 ≠ 0 := by rcases ha with h | h <;> linarith
  have hquot_gt_one : 1 < (3 * a - 1) / (a - 1) := by
    have hdiff : (3 * a - 1) / (a - 1) - 1 = 2 * a / (a - 1) := by field_simp [ha1]; ring
    have hpos : 0 < 2 * a / (a - 1) := by
      rcases ha with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    linarith
  let μ : ℝ := (1 / 2 : ℝ) * Real.log ((3 * a - 1) / (a - 1))
  refine ⟨μ, mul_pos (by norm_num) (Real.log_pos hquot_gt_one), ?_⟩
  have h2μ : -2 * μ = -Real.log ((3 * a - 1) / (a - 1)) := by dsimp [μ]; ring
  rw [abKernelFactor_def, h2μ, Real.exp_neg, Real.exp_log (zero_lt_one.trans hquot_gt_one),
    inv_div, ← mul_div_assoc, sub_eq_zero]
  exact (eq_div_iff ha3).mpr (by ring)

/-- Sharp parameter characterization for non-vanishing of `abKernelFactor a` on `[0, ∞)`:
`abKernelFactor a μ ≠ 0` for all `μ ≥ 0` if and only if `a ∈ (0, 1]`. -/
theorem forall_nonneg_abKernelFactor_ne_zero_iff {a : ℝ} :
    (∀ μ ≥ 0, abKernelFactor a μ ≠ 0) ↔ a ∈ Set.Ioc 0 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases lt_trichotomy a 0 with hlt | rfl | hgt
      · obtain ⟨μ, hμ, h0⟩ := exists_pos_abKernelFactor_eq_zero (Or.inl hlt)
        exact absurd h0 (h μ hμ.le)
      · exact absurd (by simp : abKernelFactor 0 0 = 0) (h 0 le_rfl)
      · exact hgt
    · by_contra hgt
      obtain ⟨μ, hμ, h0⟩ := exists_pos_abKernelFactor_eq_zero (Or.inr (not_le.mp hgt))
      exact h μ hμ.le h0
  · rintro ⟨ha0, ha1⟩ μ hμ
    have hθ_pos : 0 < Real.exp (-2 * μ) := Real.exp_pos _
    have hθ_le : Real.exp (-2 * μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hconv : abKernelFactor a μ =
        (1 - Real.exp (-2 * μ)) * (1 - a) + Real.exp (-2 * μ) * (2 * a) := by
      rw [abKernelFactor_def]; ring
    have hpos : 0 < abKernelFactor a μ := by
      rw [hconv]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hθ_le) (sub_nonneg.mpr ha1))
        (mul_pos hθ_pos (by linarith))
    exact hpos.ne'

/-! ## 3. Finite-Time Blowup Counterexamples on Genuine Two-Peakon Data -/

private lemma apply_zero_le_of_hasDerivWithinAt_nonneg' {T τ : ℝ} {f f' : ℝ → ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ < T)
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (hnn : ∀ t ∈ Ioo 0 τ, 0 ≤ f' t) : f 0 ≤ f τ := by
  have hcont : ContinuousOn f (Icc 0 τ) :=
    ContinuousOn.mono (fun u hu ↦ (hf u hu).continuousWithinAt)
      fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hτT⟩
  have hmono : MonotoneOn f (Icc 0 τ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hcont
      (fun u hu ↦ by
        rw [interior_Icc] at hu ⊢
        exact (hf u ⟨hu.1.le, hu.2.trans hτT⟩).mono fun _ hs ↦ ⟨hs.1.le, hs.2.trans hτT⟩)
      (fun u hu ↦ by rw [interior_Icc] at hu; exact hnn u hu)
  exact hmono ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0

private lemma hasDerivAt_abKernelFactor_two (s : ℝ) :
    HasDerivAt (abKernelFactor 2) (-10 * Real.exp (-2 * s)) s := by
  have heq : abKernelFactor 2 = fun u : ℝ ↦ 1 - 2 - (1 - 3 * 2) * Real.exp (-2 * u) :=
    funext (abKernelFactor_def 2)
  rw [heq]
  exact ((((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.const_mul
    (1 - 3 * (2 : ℝ))).const_sub (1 - (2 : ℝ))).congr_deriv (by ring)

private lemma continuous_abKernelFactor_two : Continuous (abKernelFactor 2) := by
  have heq : abKernelFactor 2 = fun u : ℝ ↦ 1 - 2 - (1 - 3 * 2) * Real.exp (-2 * u) :=
    funext (abKernelFactor_def 2)
  rw [heq]
  fun_prop

private lemma twoPeakon_mu_properties :
    let μ : ℝ := (1 / 2 : ℝ) * Real.log (5 / 4)
    μ ∈ Ioo (0 : ℝ) 1 ∧ Real.exp (-2 * μ) = 4 / 5 ∧ abKernelFactor 2 μ = 3 := by
  intro μ
  have hμ_pos : 0 < μ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hlog_lt : Real.log (5 / 4) < 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
  have hμ_lt : μ < 1 := by dsimp [μ]; linarith
  have hexp_μ : Real.exp (-2 * μ) = 4 / 5 := by
    have h2μ : -2 * μ = -Real.log (5 / 4) := by dsimp [μ]; ring
    rw [h2μ, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hLμ : abKernelFactor 2 μ = 3 := by
    rw [abKernelFactor_def, hexp_μ]
    norm_num
  exact ⟨⟨hμ_pos, hμ_lt⟩, hexp_μ, hLμ⟩

private lemma qhwz_twoPeakon_cone {T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol 2 (-8) ((1 / 2 : ℝ) * Real.log (5 / 4)) 3 1 (-2) T q h w z) :
    ∀ t ∈ Ico 0 T,
      z t * abKernelFactor 2 (q t) = -6 ∧
      z t < 0 ∧
      (1 / 5 : ℝ) < Real.exp (-2 * q t) ∧
      (1 / 2 : ℝ) * Real.log (5 / 4) ≤ q t ∧
      q t < (1 / 2 : ℝ) * Real.log 5 ∧
      3 ≤ h t ∧
      1 ≤ w t := by
  let μ : ℝ := (1 / 2 : ℝ) * Real.log (5 / 4)
  obtain ⟨⟨hμ_pos_raw, _⟩, _, hLμ⟩ := twoPeakon_mu_properties
  have hμ_pos : 0 < μ := hμ_pos_raw
  obtain ⟨hT, hq0, hh0, hw0, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  have hprod_deriv : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ z u * abKernelFactor 2 (q u)) 0 (Ico 0 T) τ := fun τ hτ ↦ by
    obtain ⟨hdq, _, _, hdz⟩ := hd τ hτ
    have hdL := (hasDerivAt_abKernelFactor_two (q τ)).comp_hasDerivWithinAt τ hdq
    exact (hdz.mul hdL).congr_deriv (by dsimp only [Function.comp_def]; ring)
  have hprod : ∀ τ ∈ Ico 0 T, z τ * abKernelFactor 2 (q τ) = -6 := fun τ hτ ↦ by
    have hle := (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hprod_deriv (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ hτ
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hq0, hz0, hLμ] at hle
    linarith
  have hL_pos : ∀ τ ∈ Ico 0 T, 0 < abKernelFactor 2 (q τ) := fun τ hτ ↦ by
    have hq_cont : ContinuousOn q (Ico 0 T) := fun u hu ↦ (hd u hu).1.continuousWithinAt
    have hL_cont : ContinuousOn (fun u ↦ abKernelFactor 2 (q u)) (Ico 0 T) :=
      continuous_abKernelFactor_two.comp_continuousOn hq_cont
    have hL_ne : ∀ u ∈ Ico 0 T, abKernelFactor 2 (q u) ≠ 0 := fun u hu h0 ↦ by
      have hp := hprod u hu; rw [h0, mul_zero] at hp; norm_num at hp
    by_contra hle
    have hlt : abKernelFactor 2 (q τ) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hL_ne τ hτ)
    have hmem : (0 : ℝ) ∈ Icc (abKernelFactor 2 (q τ)) (abKernelFactor 2 (q 0)) := by
      rw [hq0, hLμ]; exact ⟨hlt.le, by norm_num⟩
    obtain ⟨u, hu, hu0⟩ := isPreconnected_Ico.intermediate_value hτ ⟨le_rfl, hT⟩ hL_cont hmem
    exact hL_ne u hu hu0
  have hz_neg : ∀ τ ∈ Ico 0 T, z τ < 0 := fun τ hτ ↦ by nlinarith [hprod τ hτ, hL_pos τ hτ]
  have hexp_gt : ∀ τ ∈ Ico 0 T, (1 / 5 : ℝ) < Real.exp (-2 * q τ) := fun τ hτ ↦ by
    have hl := hL_pos τ hτ; rw [abKernelFactor_def] at hl; linarith
  have hq_upper : ∀ τ ∈ Ico 0 T, q τ < (1 / 2 : ℝ) * Real.log 5 := fun τ hτ ↦ by
    have hlog := Real.log_lt_log (by norm_num) (hexp_gt τ hτ)
    rw [Real.log_exp, show (1 / 5 : ℝ) = 5⁻¹ by norm_num, Real.log_inv] at hlog
    linarith
  have hcone_step : ∀ τ ∈ Ico 0 T,
      (∀ u ∈ Ioo 0 τ, 0 ≤ q u ∧ 0 ≤ h u ∧ 0 ≤ w u) → μ ≤ q τ ∧ 3 ≤ h τ ∧ 1 ≤ w τ := by
    intro τ hτ hall
    have hq_ge : μ ≤ q τ := by
      have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' hτ.1 hτ.2 (fun u hu ↦ (hd u hu).1)
        fun u hu ↦ mul_nonneg (mul_nonneg (hall u hu).2.1 (hall u hu).2.2)
          (hL_pos u ⟨hu.1.le, hu.2.trans hτ.2⟩).le
      rwa [hq0] at h0
    have hh_ge : 3 ≤ h τ := by
      have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' hτ.1 hτ.2 (fun u hu ↦ (hd u hu).2.1)
        fun u hu ↦ by
          obtain ⟨_, _, hw_u⟩ := hall u hu
          have hzu : 0 ≤ -(2 - (-8 : ℝ)) * z u := by nlinarith [hz_neg u ⟨hu.1.le, hu.2.trans hτ.2⟩]
          have hrew : -(2 - (-8 : ℝ)) * w u * z u * (1 + Real.exp (-q u)) * Real.exp (-q u) =
              (-(2 - (-8 : ℝ)) * z u) * w u * (1 + Real.exp (-q u)) * Real.exp (-q u) := by ring
          rw [hrew]; positivity
      rwa [hh0] at h0
    have hw_ge : 1 ≤ w τ := by
      have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' hτ.1 hτ.2 (fun u hu ↦ (hd u hu).2.2.1)
        fun u hu ↦ by
          obtain ⟨hq_u, hh_u, _⟩ := hall u hu
          have hzu : 0 ≤ -(2 - (-8 : ℝ)) * z u := by nlinarith [hz_neg u ⟨hu.1.le, hu.2.trans hτ.2⟩]
          have h1e : 0 ≤ 1 - Real.exp (-q u) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          have hrew : -(2 - (-8 : ℝ)) * h u * z u * (1 - Real.exp (-q u)) * Real.exp (-q u) =
              (-(2 - (-8 : ℝ)) * z u) * h u * (1 - Real.exp (-q u)) * Real.exp (-q u) := by ring
          rw [hrew]; positivity
      rwa [hw0] at h0
    exact ⟨hq_ge, hh_ge, hw_ge⟩
  intro t ht
  let B : Set ℝ := Icc 0 t ∩ (q ⁻¹' Iic 0 ∪ h ⁻¹' Iic 0 ∪ w ⁻¹' Iic 0)
  have hB_empty : ¬ B.Nonempty := fun hB ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hq_c : ContinuousOn q (Icc 0 t) :=
      ContinuousOn.mono (fun u hu ↦ (hd u hu).1.continuousWithinAt) hsub
    have hh_c : ContinuousOn h (Icc 0 t) :=
      ContinuousOn.mono (fun u hu ↦ (hd u hu).2.1.continuousWithinAt) hsub
    have hw_c : ContinuousOn w (Icc 0 t) :=
      ContinuousOn.mono (fun u hu ↦ (hd u hu).2.2.1.continuousWithinAt) hsub
    have hB_cl : IsClosed B := by
      have h1 := hq_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      have h2 := hh_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      have h3 := hw_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      have heqB : B = (Icc 0 t ∩ q ⁻¹' Iic 0) ∪ (Icc 0 t ∩ h ⁻¹' Iic 0) ∪
          (Icc 0 t ∩ w ⁻¹' Iic 0) := by ext u; simp only [B, mem_inter_iff, mem_union]; tauto
      rw [heqB]; exact (h1.union h2).union h3
    have hB_bdd : BddBelow B := ⟨0, fun _ hu ↦ hu.1.1⟩
    let t₁ := sInf B
    have ht₁B : t₁ ∈ B := hB_cl.csInf_mem hB hB_bdd
    have hall : ∀ u ∈ Ioo 0 t₁, 0 ≤ q u ∧ 0 ≤ h u ∧ 0 ≤ w u := fun u hu ↦ by
      by_contra hbad
      have hu_mem : q u ∈ Iic 0 ∨ h u ∈ Iic 0 ∨ w u ∈ Iic 0 := by
        simp only [mem_Iic]; by_contra hpos; push Not at hpos
        exact hbad ⟨hpos.1.le, hpos.2.1.le, hpos.2.2.le⟩
      have huB : u ∈ B := ⟨⟨hu.1.le, hu.2.le.trans ht₁B.1.2⟩, by
        rcases hu_mem with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3⟩
      linarith [csInf_le hB_bdd huB, hu.2]
    obtain ⟨hq1, hh1, hw1⟩ := hcone_step t₁ ⟨ht₁B.1.1, ht₁B.1.2.trans_lt ht.2⟩ hall
    rcases ht₁B.2 with (hq_le | hh_le) | hw_le
    · change q t₁ ≤ 0 at hq_le; linarith
    · change h t₁ ≤ 0 at hh_le; linarith
    · change w t₁ ≤ 0 at hw_le; linarith
  have hall_t : ∀ u ∈ Ioo 0 t, 0 ≤ q u ∧ 0 ≤ h u ∧ 0 ≤ w u := fun u hu ↦ by
    by_contra hbad
    have hu_mem : q u ∈ Iic 0 ∨ h u ∈ Iic 0 ∨ w u ∈ Iic 0 := by
      simp only [mem_Iic]; by_contra hpos; push Not at hpos
      exact hbad ⟨hpos.1.le, hpos.2.1.le, hpos.2.2.le⟩
    exact hB_empty ⟨u, ⟨hu.1.le, hu.2.le⟩, by
      rcases hu_mem with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3⟩
  obtain ⟨hq_ge, hh_ge, hw_ge⟩ := hcone_step t ht hall_t
  exact ⟨hprod t ht, hz_neg t ht, hexp_gt t ht, hq_ge, hq_upper t ht, hh_ge, hw_ge⟩

private lemma qhwz_twoPeakon_quad_bounds {T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol 2 (-8) ((1 / 2 : ℝ) * Real.log (5 / 4)) 3 1 (-2) T q h w z) :
    ∀ t ∈ Ico 0 T,
      (1 / 5 : ℝ) * (-z t) ≤ h t ^ 2 ∧
      (1 / 5 : ℝ) * (-z t) ≤ w t ^ 2 ∧
      h t ^ 2 ≤ 20 * (-z t) ∧
      w t ^ 2 ≤ 10 * (-z t) := by
  let μ : ℝ := (1 / 2 : ℝ) * Real.log (5 / 4)
  obtain ⟨_, hexp_μ, _⟩ := twoPeakon_mu_properties
  have hcone := qhwz_twoPeakon_cone hsol
  obtain ⟨_, _, hh0, hw0, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  have hexp_μ_le : Real.exp (-μ) ≤ 9 / 10 := by
    have hsq : Real.exp (-μ) ^ 2 = 4 / 5 := by
      rw [sq, ← Real.exp_add, show -μ + -μ = -2 * μ by ring, hexp_μ]
    nlinarith [(Real.exp_pos (-μ)).le]
  intro t ht
  have hh_sq_lb : (1 / 5 : ℝ) * (-z t) ≤ h t ^ 2 := by
    have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' ht.1 ht.2
      (f := fun u ↦ h u ^ 2 + 2 * z u)
      (f' := fun u ↦ (20 * h u * w u * (-z u)) *
        ((1 + Real.exp (-q u)) * Real.exp (-q u) - Real.exp (-2 * q u)))
      (fun u hu ↦ (((hd u hu).2.1.pow 2).add ((hd u hu).2.2.2.const_mul 2)).congr_deriv
        (by push_cast; ring))
      (fun u hu ↦ by
        obtain ⟨_, hz_u, _, _, _, hh_u, hw_u⟩ := hcone u ⟨hu.1.le, hu.2.trans ht.2⟩
        have he1 : 0 ≤ Real.exp (-q u) := (Real.exp_pos _).le
        have he_sq : Real.exp (-2 * q u) = Real.exp (-q u) * Real.exp (-q u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdiff : 0 ≤ (1 + Real.exp (-q u)) * Real.exp (-q u) - Real.exp (-2 * q u) := by
          rw [he_sq]; nlinarith
        have hzu : 0 ≤ -z u := by linarith
        exact mul_nonneg (by positivity) hdiff)
    rw [hh0, hz0] at h0; nlinarith [(hcone t ht).2.1]
  have hw_sq_lb : (1 / 5 : ℝ) * (-z t) ≤ w t ^ 2 := by
    have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' ht.1 ht.2
      (f := fun u ↦ w u ^ 2 + (1 / 5 : ℝ) * z u)
      (f' := fun u ↦ (20 * h u * w u * (-z u)) *
        ((1 - Real.exp (-q u)) * Real.exp (-q u) - (1 / 10 : ℝ) * Real.exp (-2 * q u)))
      (fun u hu ↦ (((hd u hu).2.2.1.pow 2).add ((hd u hu).2.2.2.const_mul (1 / 5))).congr_deriv
        (by push_cast; ring))
      (fun u hu ↦ by
        obtain ⟨_, hz_u, _, hq_u, _, hh_u, hw_u⟩ := hcone u ⟨hu.1.le, hu.2.trans ht.2⟩
        have he_pos : 0 ≤ Real.exp (-q u) := (Real.exp_pos _).le
        have he_le : Real.exp (-q u) ≤ 9 / 10 :=
          (Real.exp_le_exp.mpr (neg_le_neg hq_u)).trans hexp_μ_le
        have he_sq : Real.exp (-2 * q u) = Real.exp (-q u) * Real.exp (-q u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdiff :
            0 ≤ (1 - Real.exp (-q u)) * Real.exp (-q u) - (1 / 10 : ℝ) * Real.exp (-2 * q u) := by
          rw [he_sq]; nlinarith
        have hzu : 0 ≤ -z u := by linarith
        exact mul_nonneg (by positivity) hdiff)
    rw [hw0, hz0] at h0; linarith
  have hh_sq_ub : h t ^ 2 ≤ 20 * (-z t) := by
    have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' ht.1 ht.2
      (f := fun u ↦ -h u ^ 2 - 20 * z u)
      (f' := fun u ↦ (20 * h u * w u * (-z u)) *
        (10 * Real.exp (-2 * q u) - (1 + Real.exp (-q u)) * Real.exp (-q u)))
      (fun u hu ↦ (((hd u hu).2.1.pow 2).neg.sub ((hd u hu).2.2.2.const_mul 20)).congr_deriv
        (by push_cast; ring))
      (fun u hu ↦ by
        obtain ⟨_, hz_u, he2_gt, hq_u, _, hh_u, hw_u⟩ := hcone u ⟨hu.1.le, hu.2.trans ht.2⟩
        have he_pos : 0 ≤ Real.exp (-q u) := (Real.exp_pos _).le
        have he_le : Real.exp (-q u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(twoPeakon_mu_properties).1.1])
        have hzu : 0 ≤ -z u := by linarith
        exact mul_nonneg (by positivity) (by nlinarith))
    rw [hh0, hz0] at h0; linarith
  have hw_sq_ub : w t ^ 2 ≤ 10 * (-z t) := by
    have h0 := apply_zero_le_of_hasDerivWithinAt_nonneg' ht.1 ht.2
      (f := fun u ↦ -w u ^ 2 - 10 * z u)
      (f' := fun u ↦ (20 * h u * w u * (-z u)) *
        (5 * Real.exp (-2 * q u) - (1 - Real.exp (-q u)) * Real.exp (-q u)))
      (fun u hu ↦ (((hd u hu).2.2.1.pow 2).neg.sub ((hd u hu).2.2.2.const_mul 10)).congr_deriv
        (by push_cast; ring))
      (fun u hu ↦ by
        obtain ⟨_, hz_u, he2_gt, hq_u, _, hh_u, hw_u⟩ := hcone u ⟨hu.1.le, hu.2.trans ht.2⟩
        have he_pos : 0 ≤ Real.exp (-q u) := (Real.exp_pos _).le
        have he_le : Real.exp (-q u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(twoPeakon_mu_properties).1.1])
        have hzu : 0 ≤ -z u := by linarith
        exact mul_nonneg (by positivity) (by nlinarith))
    rw [hw0, hz0] at h0; linarith
  exact ⟨hh_sq_lb, hw_sq_lb, hh_sq_ub, hw_sq_ub⟩

private lemma qhwz_twoPeakon_invariants {T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol 2 (-8) ((1 / 2 : ℝ) * Real.log (5 / 4)) 3 1 (-2) T q h w z) :
    T ≤ 5 / 4 ∧
      ∀ t ∈ Ico 0 T,
        z t * abKernelFactor 2 (q t) = -6 ∧
        z t < 0 ∧
        (1 / 5 : ℝ) < Real.exp (-2 * q t) ∧
        (1 / 2 : ℝ) * Real.log (5 / 4) ≤ q t ∧
        q t < (1 / 2 : ℝ) * Real.log 5 ∧
        3 ≤ h t ∧
        1 ≤ w t ∧
        h t ^ 2 ≤ 20 * (-z t) ∧
        w t ^ 2 ≤ 10 * (-z t) := by
  have hcone := qhwz_twoPeakon_cone hsol
  have hquad := qhwz_twoPeakon_quad_bounds hsol
  obtain ⟨_, _, _, _, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  have hT_le : T ≤ 5 / 4 := by
    by_contra hT_gt
    have ht_mem : (5 / 4 : ℝ) ∈ Ico 0 T := ⟨by norm_num, not_le.mp hT_gt⟩
    have hinv_ge := apply_zero_le_of_hasDerivWithinAt_nonneg' (by norm_num : (0 : ℝ) ≤ 5 / 4)
      ht_mem.2 (f := fun u ↦ (z u)⁻¹ - (2 / 5 : ℝ) * u)
      (f' := fun u ↦ -((2 - (-8 : ℝ)) * h u * w u * z u * Real.exp (-2 * q u)) / z u ^ 2 -
        (2 / 5 : ℝ) * 1)
      (fun u hu ↦ ((hd u hu).2.2.2.inv (hcone u hu).2.1.ne).sub
        (((hasDerivAt_id' u).const_mul (2 / 5 : ℝ)).hasDerivWithinAt))
      (fun u hu ↦ by
        have hu_ico : u ∈ Ico 0 T := ⟨hu.1.le, hu.2.trans ht_mem.2⟩
        obtain ⟨_, hz_u, he2, _, _, hh_u, hw_u⟩ := hcone u hu_ico
        obtain ⟨hh_lb, hw_lb, _, _⟩ := hquad u hu_ico
        have hhw_sq : ((1 / 5 : ℝ) * (-z u)) ^ 2 ≤ (h u * w u) ^ 2 := by
          rw [sq ((1 / 5 : ℝ) * (-z u)), mul_pow (h u) (w u) 2]
          exact mul_le_mul hh_lb hw_lb (by linarith) (sq_nonneg _)
        have hhw : (1 / 5 : ℝ) * (-z u) ≤ h u * w u := by
          have hpos_lhs : 0 ≤ (1 / 5 : ℝ) * (-z u) := by linarith
          have hpos_rhs : 0 ≤ h u * w u := by positivity
          nlinarith
        have hnum : (2 / 5 : ℝ) * z u ^ 2 ≤
            -((2 - (-8 : ℝ)) * h u * w u * z u * Real.exp (-2 * q u)) := by
          have h1 : (1 / 25 : ℝ) * (-z u) ≤ h u * w u * Real.exp (-2 * q u) :=
            calc (1 / 25 : ℝ) * (-z u)
                = ((1 / 5 : ℝ) * (-z u)) * (1 / 5 : ℝ) := by ring
              _ ≤ (h u * w u) * Real.exp (-2 * q u) :=
                mul_le_mul hhw he2.le (by norm_num) (by positivity)
          nlinarith
        have hdiv : (2 / 5 : ℝ) ≤
            -((2 - (-8 : ℝ)) * h u * w u * z u * Real.exp (-2 * q u)) / z u ^ 2 :=
          (le_div_iff₀ (sq_pos_of_ne_zero hz_u.ne)).mpr hnum
        linarith)
    rw [hz0] at hinv_ge
    linarith [inv_lt_zero.mpr (hcone (5 / 4) ht_mem).2.1]
  exact ⟨hT_le, fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcone t ht
    obtain ⟨_, _, h8, h9⟩ := hquad t ht
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Finite-time blow-up counterexample for `IsQHWZSol` on `0 ≤ q` with genuine two-peakon initial
data (`q₁(0) = 0`, `q₂(0) = μ = (1 / 2) log (5 / 4) ∈ (0, 1)`, `p₁(0) = -1`, `p₂(0) = 2`, so
`(h₀, w₀, z₀) = (3, 1, -2)` and `abKernelFactor 2 μ = 3 ∈ (2, 4)`): at `a = 2`, `b = -8`, the
unique maximal `C^∞` solution blows up at a finite time `T_max ∈ (0, 5 / 4]` with
`|z(t)| → +∞` as `t → T_max⁻`, even though `0 < μ ≤ q(t) < (1 / 2) log 5` holds throughout
`[0, T_max)`. -/
theorem exists_isQHWZSol_finite_time_blowup :
    ∃ T_max ∈ Set.Ioc (0 : ℝ) (5 / 4), ∃ q h w z : ℝ → ℝ,
      ContDiffOn ℝ ∞ q (Set.Ico 0 T_max) ∧ ContDiffOn ℝ ∞ h (Set.Ico 0 T_max) ∧
      ContDiffOn ℝ ∞ w (Set.Ico 0 T_max) ∧ ContDiffOn ℝ ∞ z (Set.Ico 0 T_max) ∧
      IsQHWZSol 2 (-8) ((1 / 2 : ℝ) * Real.log (5 / 4)) 3 1 (-2) T_max q h w z ∧
      (∀ t ∈ Set.Ico 0 T_max,
        (1 / 2 : ℝ) * Real.log (5 / 4) ≤ q t ∧ q t < (1 / 2 : ℝ) * Real.log 5) ∧
      Tendsto (fun t ↦ |z t|) (𝓝[<] T_max) atTop := by
  let μ : ℝ := (1 / 2 : ℝ) * Real.log (5 / 4)
  obtain ⟨⟨hμ_pos, _⟩, _, _⟩ := twoPeakon_mu_properties
  rcases exists_global_or_maximal_isQHWZSol 2 (-8) μ 3 1 (-2) with
    ⟨q, h, w, z, _, _, _, _, hsol⟩ | ⟨T_max, hT_max, q, h, w, z, hq, hh, hw, hz, hsol, hblow⟩
  · have hle := (qhwz_twoPeakon_invariants (hsol 2 two_pos)).1
    norm_num at hle
  · obtain ⟨hT_le, hinv⟩ := qhwz_twoPeakon_invariants hsol
    refine ⟨T_max, ⟨hT_max, hT_le⟩, q, h, w, z, hq, hh, hw, hz, hsol,
      fun t ht ↦ ⟨(hinv t ht).2.2.2.1, (hinv t ht).2.2.2.2.1⟩, ?_⟩
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [Filter.tendsto_atTop.mp hblow (31 * B + ((1 / 2 : ℝ) * Real.log 5 + 2)),
      Ioo_mem_nhdsLT hT_max] with t hsum ht
    have ht_ico : t ∈ Ico 0 T_max := ⟨ht.1.le, ht.2⟩
    obtain ⟨_, hz_t, _, hq_ge, hq_lt, hh_ge, hw_ge, hh_ub, hw_ub⟩ := hinv t ht_ico
    have hz_abs : |z t| = -z t := abs_of_neg hz_t
    have hq_abs : |q t| ≤ (1 / 2 : ℝ) * Real.log 5 := by
      rw [abs_of_nonneg (hμ_pos.le.trans hq_ge)]
      exact hq_lt.le
    have hh_abs : |h t| ≤ 20 * |z t| + 1 := by
      rw [abs_of_nonneg (by linarith), hz_abs]
      nlinarith
    have hw_abs : |w t| ≤ 10 * |z t| + 1 := by
      rw [abs_of_nonneg (by linarith), hz_abs]
      nlinarith
    linarith

/-- Disproof of uniform `(h, w, z)` boundedness along `0 ≤ q` for `IsQHWZSol` at `a = 2 ≠ 0`,
`b = -8`, `μ = (1 / 2) log (5 / 4) ∈ (0, 1)`, and genuine two-peakon initial momenta
`(h₀, w₀, z₀) = (3, 1, -2)`. -/
theorem not_bounded_isQHWZSol_of_nonneg_twoPeakon :
    ¬ ∃ M ≥ 0, ∀ {T : ℝ} {q h w z : ℝ → ℝ},
      IsQHWZSol 2 (-8) ((1 / 2 : ℝ) * Real.log (5 / 4)) 3 1 (-2) T q h w z →
      (∀ t ∈ Set.Ico 0 T, 0 ≤ q t) →
      ∀ t ∈ Set.Ico 0 T, |h t| ≤ M ∧ |w t| ≤ M ∧ |z t| ≤ M := by
  rintro ⟨M, _, hbound⟩
  obtain ⟨⟨hμ_pos, _⟩, _, _⟩ := twoPeakon_mu_properties
  obtain ⟨T_max, ⟨hT_max, _⟩, q, h, w, z, _, _, _, _, hsol, hq_int, hblow⟩ :=
    exists_isQHWZSol_finite_time_blowup
  have hq_nn : ∀ t ∈ Ico 0 T_max, 0 ≤ q t := fun t ht ↦ hμ_pos.le.trans (hq_int t ht).1
  obtain ⟨t, ht_gt, ht_mem⟩ :=
    ((Filter.tendsto_atTop.mp hblow (M + 1)).and (Ioo_mem_nhdsLT hT_max)).exists
  have hz_le := (hbound hsol hq_nn t ⟨ht_mem.1.le, ht_mem.2⟩).2.2
  linarith

/-- Counterexample to unguarded `0 ≤ q₂ - q₁` boundedness on genuine `4 × 4` two-peakon ODE
trajectories: there exist parameters `a = 2 ≠ 0`, `b = -8`, initial separation
`μ = (1 / 2) log (5 / 4) ∈ (0, 1)` with `abKernelFactor a μ = 3 ∈ (a, 2a)`, and nonzero initial
momenta `p₁₀ = -1`, `p₂₀ = 2` for which no uniform bound `M` can control `|p₂ - p₁|`, `|p₁ + p₂|`,
and `|p₁ p₂|` across forward solutions of `IsTwoPeakonODESol a b [0, T)` maintaining
`0 ≤ q₂(t) - q₁(t)`. -/
theorem exists_twoPeakon_not_bounded_of_nonneg :
    ∃ (a b μ p₁₀ p₂₀ : ℝ),
      a ≠ 0 ∧ μ ∈ Set.Ioo 0 1 ∧ abKernelFactor a μ ∈ Set.Ioo a (2 * a) ∧
      p₁₀ ≠ 0 ∧ p₂₀ ≠ 0 ∧
      ¬ ∃ M ≥ 0, ∀ {T : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ},
        0 < T →
        q₁ 0 = 0 → q₂ 0 = μ → p₁ 0 = p₁₀ → p₂ 0 = p₂₀ →
        IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂ →
        (∀ t ∈ Set.Ico 0 T, 0 ≤ q₂ t - q₁ t) →
        ∀ t ∈ Set.Ico 0 T,
          |p₂ t - p₁ t| ≤ M ∧ |p₁ t + p₂ t| ≤ M ∧ |p₁ t * p₂ t| ≤ M := by
  let μ : ℝ := (1 / 2 : ℝ) * Real.log (5 / 4)
  obtain ⟨hμ_Ioo, _, hLμ⟩ := twoPeakon_mu_properties
  refine ⟨2, -8, μ, -1, 2, two_ne_zero, hμ_Ioo,
    by rw [hLμ]; constructor <;> norm_num,
    by norm_num, two_ne_zero, ?_⟩
  rintro ⟨M, hM0, hbound⟩
  rcases exists_maximal_orderedTwoPeakonSol 2 (-8) 0 μ (-1) 2 with
    ⟨δ, hδ, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, _, _, _, _, hord⟩ |
    ⟨δ, hδ, T_max, hT_max, q₁, q₂, p₁, p₂, hq₁0, hq₂0, hp₁0, hp₂0, _, _, _, _, hord, hblow⟩
  · have hord2 : IsOrderedTwoPeakonSol 2 (-8) (Ico 0 2) q₁ q₂ p₁ p₂ :=
      hord.mono fun t ht ↦ by change -δ < t; linarith [ht.1]
    have hqhwz := isQHWZSol_of_isOrderedTwoPeakonSol two_pos hord2
    rw [hq₁0, hq₂0, hp₁0, hp₂0, sub_zero, show (2 : ℝ) - -1 = 3 by norm_num,
      show (-1 : ℝ) + 2 = 1 by norm_num, show (-1 : ℝ) * 2 = -2 by norm_num] at hqhwz
    have hle := (qhwz_twoPeakon_invariants hqhwz).1
    norm_num at hle
  · have hordT : IsOrderedTwoPeakonSol 2 (-8) (Ico 0 T_max) q₁ q₂ p₁ p₂ :=
      hord.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hqhwz := isQHWZSol_of_isOrderedTwoPeakonSol hT_max hordT
    rw [hq₁0, hq₂0, hp₁0, hp₂0, sub_zero, show (2 : ℝ) - -1 = 3 by norm_num,
      show (-1 : ℝ) + 2 = 1 by norm_num, show (-1 : ℝ) * 2 = -2 by norm_num] at hqhwz
    obtain ⟨_, hinv⟩ := qhwz_twoPeakon_invariants hqhwz
    have hlt : ∀ t ∈ Ico 0 T_max, q₁ t < q₂ t := fun t ht ↦ by
      have hge := (hinv t ht).2.2.2.1
      linarith [hμ_Ioo.1]
    have hode : IsTwoPeakonODESol 2 (-8) (Ico 0 T_max) q₁ q₂ p₁ p₂ :=
      isTwoPeakonODESol_of_isOrderedTwoPeakonSol hordT hlt
    have hq_nn : ∀ t ∈ Ico 0 T_max, 0 ≤ q₂ t - q₁ t := fun t ht ↦ (sub_pos.mpr (hlt t ht)).le
    have hbd := hbound hT_max hq₁0 hq₂0 hp₁0 hp₂0 hode hq_nn
    have hp_le : ∀ t ∈ Ico 0 T_max, |p₁ t| ≤ M ∧ |p₂ t| ≤ M := by
      intro t ht
      obtain ⟨hh_le, hw_le, _⟩ := hbd t ht
      rw [abs_le] at hh_le hw_le
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hq₁_deriv_bdd : ∀ t ∈ Ico 0 T_max,
        ‖orderedTwoPeakonQ1RHS 2 (q₁ t) (q₂ t) (p₁ t) (p₂ t)‖ ≤ 8 * M ^ 2 := by
      intro t ht
      obtain ⟨hp1_t, hp2_t⟩ := hp_le t ht
      have hq_nn_t := hq_nn t ht
      have he1_pos : 0 ≤ Real.exp (-(q₂ t - q₁ t)) := (Real.exp_pos _).le
      have he1_le : Real.exp (-(q₂ t - q₁ t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he2_pos : 0 ≤ Real.exp (-2 * (q₂ t - q₁ t)) := (Real.exp_pos _).le
      have he2_le : Real.exp (-2 * (q₂ t - q₁ t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hp12 : |p₁ t * p₂ t| ≤ M ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul hp1_t hp2_t (abs_nonneg _) hM0
      have hmid : |2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t))| ≤ 2 * M ^ 2 := by
        rw [show 2 * p₁ t * p₂ t * Real.exp (-(q₂ t - q₁ t)) =
            2 * (p₁ t * p₂ t) * Real.exp (-(q₂ t - q₁ t)) by ring,
          abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg he1_pos]
        nlinarith
      rw [abs_le] at hp1_t hp2_t hmid
      have hp1_sq : p₁ t ^ 2 ≤ M ^ 2 := by nlinarith
      have hp2_sq : p₂ t ^ 2 ≤ M ^ 2 := by nlinarith
      have htail : 0 ≤ 5 * p₂ t ^ 2 * Real.exp (-2 * (q₂ t - q₁ t)) ∧
          5 * p₂ t ^ 2 * Real.exp (-2 * (q₂ t - q₁ t)) ≤ 5 * M ^ 2 :=
        ⟨by positivity, by nlinarith⟩
      rw [Real.norm_eq_abs, orderedTwoPeakonQ1RHS_def, abs_le]
      constructor <;> nlinarith [sq_nonneg (p₁ t), sq_nonneg M]
    have hq₁_le : ∀ t ∈ Ico 0 T_max, |q₁ t| ≤ 8 * M ^ 2 * T_max := by
      intro t ht
      have hmvt := (convex_Ico 0 T_max).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (isOrderedTwoPeakonSol_iff.mp hordT u hu).1.hasDerivWithinAt)
        hq₁_deriv_bdd ⟨le_rfl, hT_max⟩ ht
      rw [hq₁0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg ht.1] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
    obtain ⟨t, ht_gt, ht_mem⟩ :=
      ((Filter.tendsto_atTop.mp hblow
        (16 * M ^ 2 * T_max + (1 / 2 : ℝ) * Real.log 5 + 2 * M + 1)).and
        (Ioo_mem_nhdsLT hT_max)).exists
    have ht_ico : t ∈ Ico 0 T_max := ⟨ht_mem.1.le, ht_mem.2⟩
    have hq₁_t := hq₁_le t ht_ico
    obtain ⟨hp1_t, hp2_t⟩ := hp_le t ht_ico
    have hq_lt := (hinv t ht_ico).2.2.2.2.1
    have hq_nn_t := hq_nn t ht_ico
    have hq₂_t : |q₂ t| ≤ 8 * M ^ 2 * T_max + (1 / 2 : ℝ) * Real.log 5 := by
      calc |q₂ t| = |q₁ t + (q₂ t - q₁ t)| := by ring_nf
        _ ≤ |q₁ t| + |q₂ t - q₁ t| := abs_add_le _ _
        _ = |q₁ t| + (q₂ t - q₁ t) := by rw [abs_of_nonneg hq_nn_t]
        _ ≤ 8 * M ^ 2 * T_max + (1 / 2 : ℝ) * Real.log 5 := add_le_add hq₁_t hq_lt.le
    linarith

end Papers.arxiv_2002_00399
