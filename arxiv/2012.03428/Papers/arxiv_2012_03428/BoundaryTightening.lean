module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2012_03428.NMPCProblem
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary Tightening, Pontryagin Differences, and Robust Control Invariant Terminal Sets

This module formalizes Euclidean boundary-tightened sets, the Pontryagin-difference ball
equivalence, discrete-time and continuous-time robust control invariant (RCI) sets, and
maximal RCI unions from Section 4.1 of Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu,
*"Data-driven approximation for feasible regions in nonlinear model predictive control"*,
`arXiv:2012.03428`.

## Main declarations

* `Papers.arxiv_2012_03428.boundaryTightened`,
  `Papers.arxiv_2012_03428.frontier_nonempty_of_nonempty_isBounded`,
  `Papers.arxiv_2012_03428.mem_boundaryTightened_iff_closedBall_subset`,
  `Papers.arxiv_2012_03428.add_mem_of_mem_boundaryTightened`,
  `Papers.arxiv_2012_03428.nonempty_diff_boundaryTightened`: Euclidean boundary tightening and
  Pontryagin-difference equivalence.
* `Papers.arxiv_2012_03428.IsRobustControlInvariant`,
  `Papers.arxiv_2012_03428.isRobustControlInvariant_iff_ancillary`,
  `Papers.arxiv_2012_03428.maximalRCIUnion`,
  `Papers.arxiv_2012_03428.isRobustControlInvariantSet_boundaryTightened`,
  `Papers.arxiv_2012_03428.not_forall_boundaryTightened_isRobustControlInvariant`,
  `Papers.arxiv_2012_03428.not_boundaryTightened_subset_maximalRCIUnion`,
  `Papers.arxiv_2012_03428.not_lemma1_and_theorem2_rci_under_all_standing_hypotheses`,
  `Papers.arxiv_2012_03428.isRobustControlInvariant_sublevel_of_strict_decay`,
  `Papers.arxiv_2012_03428.isRobustControlInvariant_sublevel_of_nominal_decay`: continuous and
  one-step RCI sets, counterexamples under all standing assumptions, and Lyapunov sublevel RCI
  theorems.

## Source correspondence

* Section 4.1 Eqs. (27)–(29), Definition 6,
  Lemma 1 (`\label{Lem:Omega}`, lines 537–544, 561–583), and Section 4.2 Theorem 2
  (`\label{theprem:main:two}`, line 608): `IsRobustControlInvariant`, `maximalRCIUnion`,
  `boundaryTightened`, `mem_boundaryTightened_iff_closedBall_subset`,
  `add_mem_of_mem_boundaryTightened`, `nonempty_diff_boundaryTightened`,
  `isRobustControlInvariantSet_boundaryTightened`,
  `not_lemma1_and_theorem2_rci_under_all_standing_hypotheses`,
  `isRobustControlInvariant_sublevel_of_strict_decay`.

## Formalization notes

* Section 4.1, Lemma 1 (`root.tex`, lines 576–581) and Section 4.2, Theorem 2
  (line 608): the printed notation $\mathbb{R}^n(\bar{w})$ refers to the closed disturbance ball
  $\mathbb{B}^n(\bar{w})$, and the static Pontryagin condition $x + w \in \Omega$ does not imply
  continuous-time RCI of $\Omega_0$ or $\Omega_0 \subseteq \bar{\Omega}$ even under all standing
  assumptions (`not_forall_boundaryTightened_isRobustControlInvariant`,
  `not_boundaryTightened_subset_maximalRCIUnion`,
  `not_lemma1_and_theorem2_rci_under_all_standing_hypotheses`); positive RCI results are proved for
  one-step contracted tightening and continuous Lyapunov collars.
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open Dynamics Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Topology


section BoundaryTighteningAndRCI
variable {n m : ℕ}

private lemma norm_single_euclid {k : ℕ} (i : Fin k) (r : ℝ) :
    ‖EuclideanSpace.single i r‖ = |r| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (β := fun _ : Fin k ↦ ℝ) i r

/-- Boundary-tightened set `Ω₀ = {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)}`. -/
def boundaryTightened (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : Set
    (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)}

/-- Definitional equality for `boundaryTightened`. -/
theorem boundaryTightened_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    boundaryTightened Ω r = {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)} := rfl

@[simp, grind =] theorem mem_boundaryTightened_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundaryTightened Ω r ↔ x ∈ Ω ∧ r ≤ Metric.infDist x (frontier Ω) := Iff.rfl

/-- `boundaryTightened Ω r` is contained in `Ω`. -/
theorem boundaryTightened_subset (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    boundaryTightened Ω r ⊆ Ω := fun _ hx ↦ hx.1

/-- Larger tightening radii yield smaller `boundaryTightened` subsets. -/
theorem boundaryTightened_anti_radius (Ω : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    boundaryTightened Ω r₂ ⊆ boundaryTightened Ω r₁ := fun _ hx ↦ ⟨hx.1, hr.trans hx.2⟩

/-- Closedness of `Ω` implies closedness of `boundaryTightened Ω r`. -/
theorem isClosed_boundaryTightened {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω) (r : ℝ) :
    IsClosed (boundaryTightened Ω r) :=
  hΩ.inter (isClosed_Ici.preimage (Metric.continuous_infDist_pt (frontier Ω)))

/-- In dimension `1 ≤ n`, every nonempty bounded set `Ω` has nonempty `frontier Ω`. -/
theorem frontier_nonempty_of_nonempty_isBounded (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨hΩ_ne, fun h_univ ↦ ?_⟩
  rw [h_univ] at hΩ_bdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΩ_bdd
  have hv := hR (mem_univ (EuclideanSpace.single ⟨0, hn⟩ (max R 0 + 1)))
  rw [mem_closedBall_zero_iff, norm_single_euclid, abs_of_nonneg (by positivity)] at hv
  linarith [le_max_left R 0]

/-- **Pontryagin-difference characterization of boundary tightening**: for closed `Ω` with
`(frontier Ω).Nonempty` and `0 < r`, `x ∈ boundaryTightened Ω r ↔ Metric.closedBall x r ⊆ Ω`. -/
theorem mem_boundaryTightened_iff_closedBall_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_closed : IsClosed Ω)
    (hfr_ne : (frontier Ω).Nonempty) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundaryTightened Ω r ↔ Metric.closedBall x r ⊆ Ω := by
  constructor
  · rintro ⟨hxΩ, hr_dist⟩
    have hball_sub : Metric.ball x r ⊆ Ω := by
      intro y hy; by_contra hy_not
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ (1 - θ) • x + θ • y
      have hγ_cont : Continuous γ := by fun_prop
      have hmeet : ∃ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ frontier Ω := by
        by_contra hno; push Not at hno
        let U₁ : Set ℝ := γ ⁻¹' interior Ω
        let U₂ : Set ℝ := γ ⁻¹' (closure Ω)ᶜ
        have hU₁ : IsOpen U₁ := isOpen_interior.preimage hγ_cont
        have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl.preimage hγ_cont
        have hcov : Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun θ hθ ↦ by
          by_cases hcl : γ θ ∈ closure Ω
          · exact Or.inl (by_contra fun hni ↦ hno θ hθ ⟨hcl, hni⟩)
          · exact Or.inr hcl
        have hdisj : Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
          ext θ; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨_, h1, h2⟩; exact h2 (subset_closure (interior_subset h1))
        rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc U₁ U₂ hU₁ hU₂ hcov
            hdisj with hsub1 | hsub2
        · have h1 : γ 1 ∈ interior Ω := hsub1 ⟨zero_le_one, le_rfl⟩
          have hγ1 : γ 1 = y := by simp [γ]
          exact hy_not (interior_subset (hγ1 ▸ h1))
        · have h0 : γ 0 ∈ (closure Ω)ᶜ := hsub2 ⟨le_rfl, zero_le_one⟩
          have hγ0 : γ 0 = x := by simp [γ]
          exact h0 (subset_closure (hγ0 ▸ hxΩ))
      obtain ⟨θ, hθ, hγ_fr⟩ := hmeet
      have hdist_le : dist x (γ θ) < r := by
        have hdiff : γ θ - x = θ • (y - x) := by simp [γ]; module
        rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ.1]
        have hxy : ‖y - x‖ < r := by simpa [dist_eq_norm, dist_comm] using mem_ball.mp hy
        nlinarith [hθ.2, norm_nonneg (y - x)]
      linarith [Metric.infDist_le_dist_of_mem (x := x) hγ_fr]
    rw [← closure_ball x hr.ne', ← hΩ_closed.closure_eq]; exact closure_mono hball_sub
  · intro hsub
    refine ⟨hsub (mem_closedBall_self hr.le), (Metric.le_infDist hfr_ne).mpr fun z hz ↦ ?_⟩
    have hball_int : Metric.ball x r ⊆ interior Ω :=
      interior_maximal (ball_subset_closedBall.trans hsub) isOpen_ball
    by_contra hlt
    exact hz.2 (hball_int (mem_ball'.mpr (by simpa [dist_comm] using not_le.mp hlt)))

/-- Open-ball containment inside `interior Ω` for points of `boundaryTightened Ω r` (`0 < r`). -/
theorem ball_subset_interior_of_mem_boundaryTightened {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_closed : IsClosed Ω)
    (hfr_ne : (frontier Ω).Nonempty) {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boundaryTightened Ω r) : Metric.ball x r ⊆ interior Ω :=
  interior_maximal (ball_subset_closedBall.trans
    ((mem_boundaryTightened_iff_closedBall_subset hΩ_closed hfr_ne hr).mp hx)) isOpen_ball

/-- **Static Pontryagin-step lemma**: for closed `Ω` with `(frontier Ω).Nonempty`, `0 ≤ w_bar`,
`x ∈ boundaryTightened Ω w_bar`, and `‖w‖ ≤ w_bar`, we have `x + w ∈ Ω`. -/
theorem add_mem_of_mem_boundaryTightened {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_closed : IsClosed Ω)
    (hfr_ne : (frontier Ω).Nonempty) {w_bar : ℝ} (hw_bar : 0 ≤ w_bar)
        {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boundaryTightened Ω w_bar) (hw : ‖w‖ ≤ w_bar) : x + w ∈ Ω := by
  rcases hw_bar.eq_or_lt with rfl | hw_pos
  · simpa [norm_le_zero_iff.mp hw] using hx.1
  · refine (mem_boundaryTightened_iff_closedBall_subset hΩ_closed hfr_ne hw_pos).mp hx ?_
    simpa [mem_closedBall, dist_eq_norm] using hw

/-- For `1 ≤ n`, `0 < w_bar`, and nonempty bounded closed `Ω`, `Ω \ boundaryTightened Ω w_bar` is
nonempty. -/
theorem nonempty_diff_boundaryTightened (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_closed : IsClosed Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) {w_bar : ℝ} (hw_bar : 0 < w_bar) :
    (Ω \ boundaryTightened Ω w_bar).Nonempty := by
  obtain ⟨z, hz⟩ := frontier_nonempty_of_nonempty_isBounded hn hΩ_ne hΩ_bdd
  refine ⟨z, hΩ_closed.closure_eq ▸ hz.1, fun hz_bt ↦ ?_⟩
  linarith [Metric.infDist_zero_of_mem hz, hz_bt.2]

/-- Continuous-time robust control invariant (RCI) set for `ẋ = F(x, u, w)` inside `X` under
`(U, W)`, witnessed by a continuous feedback law `κ` admitting perturbed trajectories for every
constant disturbance `w₀ ∈ W`. -/
def IsRobustControlInvariant
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) (Ω_bar : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Ω_bar ⊆ X ∧
    ∃ κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Continuous κ ∧
      (∀ x ∈ Ω_bar, κ x ∈ U) ∧
      (∀ x₀ ∈ Ω_bar, ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀)) ∧
      ∀ x₀ ∈ Ω_bar, ∀ (T : ℝ) (x w : ℝ → EuclideanSpace ℝ (Fin n)),
        (∀ t ∈ Icc 0 T, w t ∈ W) →
        IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) w →
        ∀ t ∈ Icc 0 T, x t ∈ Ω_bar

/-- Definitional equality for `IsRobustControlInvariant`. -/
theorem isRobustControlInvariant_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) (Ω_bar : Set (EuclideanSpace ℝ (Fin n))) :
    IsRobustControlInvariant F X U W Ω_bar =
      (Ω_bar ⊆ X ∧
        ∃ κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          Continuous κ ∧
          (∀ x ∈ Ω_bar, κ x ∈ U) ∧
          (∀ x₀ ∈ Ω_bar, ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
              IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀)) ∧
          ∀ x₀ ∈ Ω_bar, ∀ (T : ℝ) (x w : ℝ → EuclideanSpace ℝ (Fin n)),
            (∀ t ∈ Icc 0 T, w t ∈ W) →
            IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) w →
            ∀ t ∈ Icc 0 T, x t ∈ Ω_bar) := rfl

@[grind =] theorem isRobustControlInvariant_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {W : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_bar : Set (EuclideanSpace ℝ (Fin n))} :
    IsRobustControlInvariant F X U W Ω_bar ↔
      Ω_bar ⊆ X ∧
        ∃ κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          Continuous κ ∧
          (∀ x ∈ Ω_bar, κ x ∈ U) ∧
          (∀ x₀ ∈ Ω_bar, ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
              IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀)) ∧
          ∀ x₀ ∈ Ω_bar, ∀ (T : ℝ) (x w : ℝ → EuclideanSpace ℝ (Fin n)),
            (∀ t ∈ Icc 0 T, w t ∈ W) →
            IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) w →
            ∀ t ∈ Icc 0 T, x t ∈ Ω_bar := Iff.rfl

/-- Equivalence between `IsRobustControlInvariant` and the ancillary-offset formulation
`ū(x) = u₀ + κ(x) ∈ U`. -/
theorem isRobustControlInvariant_iff_ancillary
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {W : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_bar : Set (EuclideanSpace ℝ (Fin n))} :
    IsRobustControlInvariant F X U W Ω_bar ↔
      Ω_bar ⊆ X ∧
        ∃ (u₀ : EuclideanSpace ℝ (Fin m))
          (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
          Continuous κ ∧
          (∀ x ∈ Ω_bar, u₀ + κ x ∈ U) ∧
          (∀ x₀ ∈ Ω_bar, ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
              IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ u₀ + κ (x t)) (fun _ ↦ w₀)) ∧
          ∀ x₀ ∈ Ω_bar, ∀ (T : ℝ) (x w : ℝ → EuclideanSpace ℝ (Fin n)),
            (∀ t ∈ Icc 0 T, w t ∈ W) →
            IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ u₀ + κ (x t)) w →
            ∀ t ∈ Icc 0 T, x t ∈ Ω_bar :=
  ⟨fun ⟨hsub, κ, hκ_cont, hκU, hexists, hinv⟩ ↦
    ⟨hsub, 0, κ, hκ_cont, by simpa using hκU, by simpa using hexists, by simpa using hinv⟩,
   fun ⟨hsub, u₀, κ, hκ_cont, hκU, hexists, hinv⟩ ↦
    ⟨hsub, fun x ↦ u₀ + κ x, continuous_const.add hκ_cont, hκU, hexists, hinv⟩⟩

/-- Set-theoretic union of all continuous-time RCI subsets of `X`. -/
def maximalRCIUnion
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) := ⋃₀
        {S | IsRobustControlInvariant F X U W S}

/-- Definitional equality for `maximalRCIUnion`. -/
theorem maximalRCIUnion_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) :
    maximalRCIUnion F X U W = ⋃₀ {S | IsRobustControlInvariant F X U W S} := rfl

/-- `maximalRCIUnion F X U W` is contained in `X`. -/
theorem maximalRCIUnion_subset
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) : maximalRCIUnion F X U W ⊆ X := sUnion_subset fun _ hS
        ↦ hS.1

/-- Every continuous-time RCI set `S` is contained in `maximalRCIUnion F X U W`. -/
theorem subset_maximalRCIUnion
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
        (hS : IsRobustControlInvariant F X U W S) :
    S ⊆ maximalRCIUnion F X U W := subset_sUnion_of_mem hS

/-- **One-step discrete contracted boundary-tightening RCI theorem**: if
`Ω₀ = boundaryTightened Ω w_bar` has nonempty frontier and `κ` steers `Ω₀` nominally into
`boundaryTightened Ω₀ w_bar`, then `Ω₀` is one-step RCI (`Dynamics.IsRobustControlInvariantSet`)
for `(x, u, w) ↦ f x u + w`. -/
theorem isRobustControlInvariantSet_boundaryTightened
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {w_bar : ℝ}
        {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΩ : IsClosed Ω)
    (hw_bar : 0 ≤ w_bar) (hfr : (frontier (boundaryTightened Ω w_bar)).Nonempty)
    (hsub : boundaryTightened Ω w_bar ⊆ X)
    (hκ : ∀ x ∈ boundaryTightened Ω w_bar,
      κ x ∈ U ∧ f x (κ x) ∈ boundaryTightened (boundaryTightened Ω w_bar) w_bar) :
    IsRobustControlInvariantSet (fun x u w ↦ f x u + w) X U
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) w_bar) (boundaryTightened Ω w_bar) :=
  ⟨hsub, fun x hx ↦ ⟨κ x, (hκ x hx).1, fun _ hw ↦ add_mem_of_mem_boundaryTightened
    (isClosed_boundaryTightened hΩ w_bar) hfr hw_bar (hκ x hx).2 (mem_closedBall_zero_iff.mp hw)⟩⟩

private lemma isPerturbedLipschitzOn_finOne_shift
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1)) (X U W : Set (EuclideanSpace ℝ (Fin 1)))
    (hdiff : ∀ x₁ x₂ u w, F x₁ u w - F x₂ u 0 = w) : IsPerturbedLipschitzOn F X U W 0 id := by
  refine isPerturbedLipschitzOn_iff.mpr ⟨le_rfl, ODE.isClassK_id, fun x₁ _ x₂ _ u _ w _ ↦ ?_⟩
  rw [hdiff, zero_mul, zero_add, id_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0

private lemma single_mem_boundaryTightened_closedBall {R r c : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hc : |c| + r ≤ R) :
    EuclideanSpace.single 0 c ∈ boundaryTightened
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) r := by
  have hfr_ne : (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)).Nonempty :=
    frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self hR.le⟩
      isBounded_closedBall
  rw [mem_boundaryTightened_iff_closedBall_subset isClosed_closedBall hfr_ne hr]
  intro y hy; rw [mem_closedBall_zero_iff]
  have hyx : ‖y - EuclideanSpace.single 0 c‖ ≤ r := by
    simpa [dist_eq_norm] using mem_closedBall.mp hy
  have hcn : ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖ = |c|
      := norm_single_euclid 0 c
  calc ‖y‖ = ‖(y - EuclideanSpace.single 0 c) + EuclideanSpace.single 0 c‖ := by abel_nf
    _ ≤ ‖y - EuclideanSpace.single 0 c‖ + ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖
        := norm_add_le _ _
    _ ≤ R := by linarith

/-- **Counterexample to uncontracted continuous-time boundary-tightening RCI**: on
`EuclideanSpace ℝ (Fin 1)` with `F x u w = w`, `X = [-2, 2]`, `U = [-3, 3]`,
`W = closedBall 0 (1/2)`, and `Ω = closedBall 0 1`, all of Assumption 1 holds,
`closedBall 0 (1/2) ⊂ Ω`, and `Ω` is nominally control invariant, yet `boundaryTightened Ω (1/2)`
is not `IsRobustControlInvariant`. -/
theorem not_forall_boundaryTightened_isRobustControlInvariant :
    let aX : Fin 1 → ℝ := fun _ ↦ -2
    let bX : Fin 1 → ℝ := fun _ ↦ 2
    let aU : Fin 1 → ℝ := fun _ ↦ -3
    let bU : Fin 1 → ℝ := fun _ ↦ 3
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
    let w_bar : ℝ := 1 / 2
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1) := fun _ _ w ↦ w
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    IsHypercubeStateSet aX bX X ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W 0 id ∧ Metric.closedBall 0 w_bar ⊂ Ω ∧
      IsRobustControlInvariant F X U {0} Ω ∧
      ¬ IsRobustControlInvariant F X U W (boundaryTightened Ω w_bar) := by
  dsimp only
  have hX : IsHypercubeStateSet (fun _ : Fin 1 ↦ -2) (fun _ ↦ 2)
      (stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)) :=
    isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hU : IsInputConstraintSet (stateHypercube (fun _ : Fin 1 ↦ -3) (fun _ ↦ 3)) :=
    isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hW : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) = disturbanceBox (1 / 2) :=
    closedBall_zero_eq_disturbanceBox_fin_one (1 / 2)
  have hLip := isPerturbedLipschitzOn_finOne_shift (fun (_ _ w : EuclideanSpace ℝ (Fin 1)) ↦ w)
    (stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)) (stateHypercube (fun _ ↦ -3) (fun _ ↦ 3))
    (Metric.closedBall 0 (1 / 2)) fun _ _ _ w ↦ sub_zero w
  have hssub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊂ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    refine ⟨closedBall_subset_closedBall (by norm_num), fun hsub ↦ ?_⟩
    have hp2 := hsub
        (show EuclideanSpace.single 0 1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 by
      rw [mem_closedBall_zero_iff, norm_single_euclid]; norm_num)
    rw [mem_closedBall_zero_iff, norm_single_euclid] at hp2; norm_num at hp2
  have hΩ_sub_X : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ stateHypercube (fun _ ↦ -2)
      (fun _ ↦ 2) := by
    intro x hx i; rcases abs_le.mp (closedBall_zero_subset_disturbanceBox 1 hx i) with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  have hΩ_nom : IsRobustControlInvariant (fun (_ _ w : EuclideanSpace ℝ (Fin 1)) ↦ w)
      (stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)) (stateHypercube (fun _ ↦ -3) (fun _ ↦ 3))
      {0} (Metric.closedBall 0 1) := by
    refine ⟨hΩ_sub_X, fun _ ↦ 0, continuous_const, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
      fun x₀ _ T hT w₀ hw₀ ↦ ⟨fun _ ↦ x₀, ?_⟩, fun x₀ hx₀ T x w hw hx t ht ↦ ?_⟩
    · refine isPerturbedTrajectoryOn_of_hasDerivWithinAt hT rfl continuousOn_const fun t _ ↦ ?_
      rw [mem_singleton_iff.mp hw₀]
      exact hasDerivWithinAt_const t (Icc 0 T) x₀
    · have hzero : EqOn w (fun _ ↦ 0) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]; exact fun τ hτ ↦ mem_singleton_iff.mp (hw τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      have hint0 : (∫ τ in (0 : ℝ)..t, w τ) = 0 := by
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      have hxt := hx.2.2.2 t ht; rw [hint0, add_zero] at hxt; exact hxt ▸ hx₀
  refine ⟨hX, hU, hW, hLip, hssub, hΩ_nom, ?_⟩
  rintro ⟨_, κ, _, _, _, hinv⟩
  have hfr_ne : (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).Nonempty :=
    frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self zero_le_one⟩
      isBounded_closedBall
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by rw [norm_single_euclid]; norm_num
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hx₀_eq : x₀ = (1 / 2 : ℝ) • e := by ext i; fin_cases i; simp [x₀, e]
  have hx₀_bt : x₀ ∈ boundaryTightened (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (1 / 2) :=
    single_mem_boundaryTightened_closedBall one_pos (by positivity) (by norm_num)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 / 2 + t / 2) • e
  let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e
  have hw_mem : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
      := fun _ _ ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm]; norm_num
  have hx_traj : IsPerturbedTrajectoryOn (fun (_ _ w' : EuclideanSpace ℝ (Fin 1)) ↦ w') 1 x₀ x
      (fun t ↦ κ (x t)) w := by
    refine isPerturbedTrajectoryOn_of_hasDerivWithinAt zero_le_one
      (by simp [x, hx₀_eq]) continuousOn_const fun t _ ↦ ?_
    exact ((((hasDerivAt_id t).div_const 2).const_add (1 / 2 : ℝ)).smul_const e).hasDerivWithinAt
  have hx1_bt := hinv x₀ hx₀_bt 1 x w hw_mem hx_traj 1 ⟨zero_le_one, le_rfl⟩
  have hx1_ball := (mem_boundaryTightened_iff_closedBall_subset
    isClosed_closedBall hfr_ne (by positivity)).mp hx1_bt
  have hz_Ω := hx1_ball (show (3 / 2 : ℝ) • e ∈ Metric.closedBall (x 1) (1 / 2) by
    rw [mem_closedBall, dist_eq_norm,
      show (3 / 2 : ℝ) • e - x 1 = (1 / 2 : ℝ) • e by simp [x]; module,
      norm_smul, Real.norm_eq_abs, he_norm]; norm_num)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm] at hz_Ω; norm_num at hz_Ω

/-- **Counterexample to `Ω₀ ⊆ maximalRCIUnion`**: in the same `EuclideanSpace ℝ (Fin 1)` system as
`not_forall_boundaryTightened_isRobustControlInvariant`, `boundaryTightened Ω (1/2)` is not even
contained in `maximalRCIUnion F X U W`. -/
theorem not_boundaryTightened_subset_maximalRCIUnion :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -3) (fun _ ↦ 3)
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1) := fun _ _ w ↦ w
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    ¬ boundaryTightened Ω (1 / 2) ⊆ maximalRCIUnion F X U W := by
  dsimp only
  intro hsub
  have h0_bt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 2) := by
    have h0 := single_mem_boundaryTightened_closedBall (R := 1) (r := 1 / 2) (c := 0)
      one_pos (by positivity) (by norm_num)
    have heq : (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by ext i; simp
    rwa [heq] at h0
  rcases Set.mem_sUnion.mp (hsub h0_bt) with ⟨S, hS_rci, h0_S⟩
  rcases hS_rci with ⟨hSX, κ, _, _, _, hinv⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by rw [norm_single_euclid]; norm_num
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t / 2 : ℝ) • e
  let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e
  have hw_mem : ∀ t ∈ Icc (0 : ℝ) 10, w t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
      := fun _ _ ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm]; norm_num
  have hx_traj : IsPerturbedTrajectoryOn (fun (_ _ w' : EuclideanSpace ℝ (Fin 1)) ↦ w') 10 0 x
      (fun t ↦ κ (x t)) w := by
    refine isPerturbedTrajectoryOn_of_hasDerivWithinAt (by positivity)
      (by simp [x]) continuousOn_const fun t _ ↦ ?_
    exact (((hasDerivAt_id t).div_const 2).smul_const e).hasDerivWithinAt
  have hx10_X := hSX (hinv 0 h0_S 10 x w hw_mem hx_traj 10 ⟨by positivity, le_rfl⟩)
  have hx10_coord := (mem_stateHypercube_iff.mp hx10_X 0).2
  have he0 : e 0 = 1 := by simp [e]
  have hx10_val : x 10 0 = 5 := by simp [x, he0]; norm_num
  linarith

/-- **Refutation of uncontracted boundary-tightening RCI and `Ω₀ ⊆ maximalRCIUnion` under all
standing hypotheses**: on `EuclideanSpace ℝ (Fin 1)` with `F x u w = -(1/8) • x + u + w`,
`X = [-3/2, 3/2]`, `U = [-1/8, 1/8]`, `W = closedBall 0 (1/2)`, `Ψ x u = ‖x‖^2 + ‖u‖^2`,
`Φ x = 4 * ‖x‖^2`, `κ = 0`, and `Ω = closedBall 0 1`, all of Assumptions 1, 2, and 3 hold, `Ω` is
nominally RCI, `closedBall 0 (1/2) ⊂ Ω`, and `0 ∈ boundaryTightened Ω (1/2)`, yet
`maximalRCIUnion F X U W = ∅`, so `boundaryTightened Ω (1/2)` is neither `IsRobustControlInvariant`
nor contained in `maximalRCIUnion F X U W`. -/
theorem not_lemma1_and_theorem2_rci_under_all_standing_hypotheses :
    let aX : Fin 1 → ℝ := fun _ ↦ -(3 / 2)
    let bX : Fin 1 → ℝ := fun _ ↦ 3 / 2
    let aU : Fin 1 → ℝ := fun _ ↦ -(1 / 8)
    let bU : Fin 1 → ℝ := fun _ ↦ 1 / 8
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
    let w_bar : ℝ := 1 / 2
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(1 / 8 : ℝ) • x + u + w
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 * ‖x‖ ^ 2
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    IsHypercubeStateSet aX bX X ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W (1 / 8) id ∧
      IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 3 ∧
      IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω
        (fun r ↦ 4 * r ^ 2) (fun r ↦ 4 * r ^ 2) κ 8 ∧
      IsRobustControlInvariant F X U {0} Ω ∧
      Metric.closedBall 0 w_bar ⊂ Ω ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened Ω w_bar ∧
      ¬ IsRobustControlInvariant F X U W (boundaryTightened Ω w_bar) ∧
      maximalRCIUnion F X U W = ∅ ∧
      ¬ boundaryTightened Ω w_bar ⊆ maximalRCIUnion F X U W := by
  dsimp only
  let aX : Fin 1 → ℝ := fun _ ↦ -(3 / 2)
  let bX : Fin 1 → ℝ := fun _ ↦ 3 / 2
  let aU : Fin 1 → ℝ := fun _ ↦ -(1 / 8)
  let bU : Fin 1 → ℝ := fun _ ↦ 1 / 8
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
  let w_bar : ℝ := 1 / 2
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
      → EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(1 / 8 : ℝ) • x + u + w
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 * ‖x‖ ^ 2
  let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hX : IsHypercubeStateSet aX bX X :=
    isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num [aX], by norm_num [bX]⟩⟩
  have hU : IsInputConstraintSet U :=
    isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num [aU], by norm_num [bU]⟩
  have hW : W = disturbanceBox w_bar := closedBall_zero_eq_disturbanceBox_fin_one w_bar
  have hLip : IsPerturbedLipschitzOn F X U W (1 / 8) id := by
    refine isPerturbedLipschitzOn_iff.mpr ⟨by positivity, ODE.isClassK_id,
      fun x₁ _ x₂ _ u _ w _ ↦ ?_⟩
    have hdiff : F x₁ u w - F x₂ u 0 = -(1 / 8 : ℝ) • (x₁ - x₂) + w := by
      simp only [F, add_zero]; module
    have hw_norm : ‖w‖ ≤ ‖WithLp.ofLp w‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0
    rw [hdiff, id_eq]
    calc ‖-(1 / 8 : ℝ) • (x₁ - x₂) + w‖
      _ ≤ ‖-(1 / 8 : ℝ) • (x₁ - x₂)‖ + ‖w‖ := norm_add_le _ _
      _ = (1 / 8 : ℝ) * ‖x₁ - x₂‖ + ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ (1 / 8 : ℝ) * ‖x₁ - x₂‖ + ‖WithLp.ofLp w‖ := by linarith
  have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  have hStage : IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 3 := by
    refine isStageCostOn_iff.mpr ⟨by simp [Ψ], hsq, by positivity,
      fun x _ u _ ↦ by dsimp only [Ψ]; nlinarith [sq_nonneg ‖u‖],
      fun x₁ hx₁ x₂ hx₂ u _ ↦ ?_⟩
    have hX_ball : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2) :=
      stateHypercube_symm_eq_closedBall_fin_one (3 / 2)
    rw [hX_ball, mem_closedBall_zero_iff] at hx₁ hx₂
    have hsum : ‖x₁‖ + ‖x₂‖ ≤ 3 := by linarith
    have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
    calc |Ψ x₁ u - Ψ x₂ u|
      _ = |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| := by dsimp only [Ψ]; ring_nf
      _ = |(‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by ring_nf
      _ = (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 3 * ‖x₁ - x₂‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
  have h4sq : ODE.IsClassKInf (fun r : ℝ ↦ 4 * r ^ 2) := by
    refine ODE.isClassKInf_iff.mpr ⟨⟨by fun_prop, by norm_num, fun a ha b hb hab ↦ ?_⟩, ?_⟩
    · have hlt : a ^ 2 < b ^ 2 := hsq.1.2.2 ha hb hab
      linarith
    · exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hsq.2
  have hnorm_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hΦ_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt Φ ((4 : ℝ) • (2 • innerSL ℝ x)) x :=
    (hnorm_fderiv x).const_mul (4 : ℝ)
  have hTerm : IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω
      (fun r ↦ 4 * r ^ 2) (fun r ↦ 4 * r ^ 2) κ 8 := by
    refine ⟨h4sq, h4sq, continuous_const, rfl, by positivity,
      fun x _ ↦ (hΦ_fderiv x).differentiableAt, fun x _ ↦ ⟨le_rfl, le_rfl⟩,
      fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [mem_closedBall_zero_iff] at hx₁ hx₂
      have hsum : ‖x₁‖ + ‖x₂‖ ≤ 2 := by linarith
      have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
      calc |Φ x₁ - Φ x₂|
        _ = |4 * (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by dsimp only [Φ]; ring_nf
        _ = 4 * (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 8 * ‖x₁ - x₂‖ := mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
    · rw [(hΦ_fderiv x).fderiv]
      have hnom : nominalField F x (κ x) = -(1 / 8 : ℝ) • x := by
        simp [nominalField_apply, F, κ]
      rw [hnom]
      have hval : ((4 : ℝ) • (2 • innerSL ℝ x)) (-(1 / 8 : ℝ) • x) = -‖x‖ ^ 2 := by
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
          real_inner_self_eq_norm_sq, smul_eq_mul]
        rw [nsmul_eq_mul, Nat.cast_ofNat]
        ring
      rw [hval]
      simp [Ψ, κ]
  have hΩ_sub_X : Ω ⊆ X := by
    intro x hx i
    rcases abs_le.mp (closedBall_zero_subset_disturbanceBox 1 hx i) with ⟨hl, hr⟩
    exact ⟨by dsimp only [aX]; linarith, by dsimp only [bX]; linarith⟩
  have hΩ_nom : IsRobustControlInvariant F X U {0} Ω := by
    refine ⟨hΩ_sub_X, κ, continuous_const,
      fun _ _ _ ↦ ⟨by norm_num [aU, κ], by norm_num [bU, κ]⟩,
      fun x₀ _ T hT w₀ hw₀ ↦ ⟨fun t ↦ Real.exp (-t / 8) • x₀, ?_⟩,
      fun x₀ hx₀ T x w hw hx t₁ ht₁ ↦ ?_⟩
    · have hw₀_eq : w₀ = 0 := mem_singleton_iff.mp hw₀
      refine isPerturbedTrajectoryOn_of_hasDerivWithinAt hT (by simp)
        (by dsimp only [F, κ]; fun_prop) fun t _ ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s / 8) (-(1 / 8 : ℝ)) t := by
        simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (8 : ℝ)
      have hd2 := hd1.exp.smul_const x₀
      have hvel : (Real.exp (-t / 8) * (-(1 / 8 : ℝ))) • x₀ =
          F (Real.exp (-t / 8) • x₀) (κ (Real.exp (-t / 8) • x₀)) w₀ := by
        simp only [F, κ, hw₀_eq, add_zero, smul_smul, mul_comm]
      exact (hvel ▸ hd2).hasDerivWithinAt
    · have hx₀_sq : ‖x₀‖ ^ 2 ≤ 1 := by
        rw [mem_closedBall_zero_iff] at hx₀; nlinarith [norm_nonneg x₀]
      have hsq_le : ‖x t₁‖ ^ 2 ≤ 1 :=
        sublevel_invariance_of_collar_fderiv (V := fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
          hx.1 one_pos (contDiff_norm_sq ℝ) hx.2.1 hx.2.2.1 hx.2.2.2 hx₀_sq (fun t ht _ _ ↦ by
            have hwt : w t = 0 := mem_singleton_iff.mp (hw t ht)
            rw [(hnorm_fderiv (x t)).fderiv]
            have hft : F (x t) (κ (x t)) (w t) = -(1 / 8 : ℝ) • x t := by
              simp [F, κ, hwt]
            rw [hft]
            simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
              real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
            nlinarith [sq_nonneg ‖x t‖]) t₁ ht₁
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (x t₁)]
  have hssub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) w_bar ⊂ Ω := by
    refine ⟨closedBall_subset_closedBall (by norm_num [w_bar]), fun hsub ↦ ?_⟩
    have hp := hsub (show EuclideanSpace.single 0 1 ∈ Ω by
      rw [mem_closedBall_zero_iff, norm_single_euclid]; norm_num)
    rw [mem_closedBall_zero_iff, norm_single_euclid] at hp; norm_num [w_bar] at hp
  have h0_bt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened Ω w_bar := by
    have h0 := single_mem_boundaryTightened_closedBall (R := 1) (r := 1 / 2) (c := 0)
      one_pos (by positivity) (by norm_num)
    have heq : (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := by ext i; simp
    rwa [heq] at h0
  have hmax_empty : maximalRCIUnion F X U W = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x₀ hx₀_mem ↦ ?_
    rcases Set.mem_sUnion.mp hx₀_mem with ⟨S, hS_rci, hx₀_S⟩
    rcases hS_rci with ⟨hSX, κ', _, hκ'U, hexists, hinv⟩
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    have hw₀_mem : w₀ ∈ W := by
      rw [mem_closedBall_zero_iff, norm_single_euclid]; norm_num [w_bar]
    obtain ⟨x, hx_traj⟩ := hexists x₀ hx₀_S 20 (by norm_num) w₀ hw₀_mem
    have hx_S : ∀ t ∈ Icc (0 : ℝ) 20, x t ∈ S :=
      hinv x₀ hx₀_S 20 x (fun _ ↦ w₀) (fun _ _ ↦ hw₀_mem) hx_traj
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hInt : IntervalIntegrable (fun τ ↦ F (x τ) (κ' (x τ)) w₀) volume 0 20 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hx_traj.2.2.1
    have hInt_L : IntervalIntegrable (fun τ ↦ L (F (x τ) (κ' (x τ)) w₀)) volume 0 20 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (L.integrable_comp hx_traj.2.2.1)
    have hEq20 : x 20 0 = x₀ 0 + ∫ τ in (0 : ℝ)..20, L (F (x τ) (κ' (x τ)) w₀) := by
      have hvec := congr_arg L (hx_traj.2.2.2 20 ⟨by norm_num, le_rfl⟩)
      rw [map_add, ← L.intervalIntegral_comp_comm hInt] at hvec
      simpa [L] using hvec
    have hlb : ∀ τ ∈ Icc (0 : ℝ) 20, (3 / 16 : ℝ) ≤ L (F (x τ) (κ' (x τ)) w₀) := by
      intro τ hτ
      have hxτ_X : x τ ∈ X := hSX (hx_S τ hτ)
      have huτ_U : κ' (x τ) ∈ U := hκ'U (x τ) (hx_S τ hτ)
      have hxτ_le : x τ 0 ≤ 3 / 2 := (mem_stateHypercube_iff.mp hxτ_X 0).2
      have huτ_ge : -(1 / 8 : ℝ) ≤ κ' (x τ) 0 := (mem_stateHypercube_iff.mp huτ_U 0).1
      have hw₀0 : w₀ 0 = 1 / 2 := by simp [w₀]
      have hval : L (F (x τ) (κ' (x τ)) w₀) = -(1 / 8 : ℝ) * x τ 0 + κ' (x τ) 0 + 1 / 2 := by
        simp [L, F, hw₀0]
      rw [hval]; linarith
    have hint_ge : (15 / 4 : ℝ) ≤ ∫ τ in (0 : ℝ)..20, L (F (x τ) (κ' (x τ)) w₀) := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 20)
        intervalIntegrable_const hInt_L hlb
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      linarith
    have hx₀_ge : -(3 / 2 : ℝ) ≤ x₀ 0 := (mem_stateHypercube_iff.mp (hSX hx₀_S) 0).1
    have hx20_le : x 20 0 ≤ 3 / 2 :=
      (mem_stateHypercube_iff.mp (hSX (hx_S 20 ⟨by norm_num, le_rfl⟩)) 0).2
    linarith
  have hnot_sub : ¬ boundaryTightened Ω w_bar ⊆ maximalRCIUnion F X U W := by
    intro hsub
    have hmem := hsub h0_bt
    rw [hmax_empty] at hmem
    exact hmem
  have hnot_rci : ¬ IsRobustControlInvariant F X U W (boundaryTightened Ω w_bar) :=
    fun hrci ↦ hnot_sub (subset_maximalRCIUnion hrci)
  exact ⟨hX, hU, hW, hLip, hStage, hTerm, hΩ_nom, hssub, h0_bt, hnot_rci, hmax_empty, hnot_sub⟩

/-- **Continuous-time perturbed Lyapunov sublevel RCI theorem**: if `V` is `C¹`, `{x | V x ≤ μ} ⊆ X`
has continuous `κ` with `κ x ∈ U`, constant-disturbance trajectories exist from `{x | V x ≤ μ}`,
and on a collar `μ - η ≤ V x ≤ μ + η` (`0 < η`) `fderiv ℝ V x (F x (κ x) w) ≤ 0` for all `w ∈ W`,
then `{x | V x ≤ μ}` is continuous-time RCI and lies in `maximalRCIUnion`. -/
theorem isRobustControlInvariant_sublevel_of_strict_decay
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {μ η : ℝ}
    (hη : 0 < η) (hV : ContDiff ℝ 1 V) (hsub : {z | V z ≤ μ} ⊆ X)
    (hκ_cont : Continuous κ) (hκ : ∀ z, V z ≤ μ → κ z ∈ U)
    (hexists : ∀ x₀, V x₀ ≤ μ → ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀))
    (hdecay : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ∀ w ∈ W, fderiv ℝ V z (F z (κ z) w) ≤ 0) :
    IsRobustControlInvariant F X U W {z | V z ≤ μ} ∧
      {z | V z ≤ μ} ⊆ maximalRCIUnion F X U W := by
  have hrci : IsRobustControlInvariant F X U W {z | V z ≤ μ} :=
    ⟨hsub, κ, hκ_cont, hκ, hexists, fun x₀ hx₀ T x w hw hx t₁ ht₁ ↦
      sublevel_invariance_of_collar_fderiv hx.1 hη hV hx.2.1 hx.2.2.1 hx.2.2.2 hx₀
        (fun t ht h1 h2 ↦ hdecay (x t) h1 h2 (w t) (hw t ht)) t₁ ht₁⟩
  exact ⟨hrci, subset_maximalRCIUnion hrci⟩

/-- **Nominal-decay plus disturbance-margin RCI corollary**: nominal Lie decay `≤ -c`, dual norm
`‖fderiv ℝ V z‖ ≤ L_V`, and disturbance bound `‖F z (κ z) w - nominalField F z (κ z)‖ ≤ δ_w`
with `L_V * δ_w ≤ c` on `μ - η ≤ V z ≤ μ + η` imply continuous-time RCI of `{z | V z ≤ μ}`. -/
theorem isRobustControlInvariant_sublevel_of_nominal_decay
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {μ η c L_V δ_w : ℝ} (hη : 0 < η) (hL_V : 0 ≤ L_V) (hmargin : L_V * δ_w ≤ c)
    (hV : ContDiff ℝ 1 V) (hsub : {z | V z ≤ μ} ⊆ X)
    (hκ_cont : Continuous κ) (hκ : ∀ z, V z ≤ μ → κ z ∈ U)
    (hexists : ∀ x₀, V x₀ ≤ μ → ∀ T : ℝ, 0 ≤ T → ∀ w₀ ∈ W,
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsPerturbedTrajectoryOn F T x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀))
    (hnom : ∀ z, μ - η ≤ V z → V z ≤ μ + η →
      fderiv ℝ V z (nominalField F z (κ z)) ≤ -c)
    (hgrad : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ‖fderiv ℝ V z‖ ≤ L_V)
    (hdist : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ∀ w ∈ W,
      ‖F z (κ z) w - nominalField F z (κ z)‖ ≤ δ_w) :
    IsRobustControlInvariant F X U W {z | V z ≤ μ} :=
  (isRobustControlInvariant_sublevel_of_strict_decay hη hV hsub hκ_cont hκ hexists
    fun z hz1 hz2 w hw ↦ by
      have hsplit : F z (κ z) w =
          nominalField F z (κ z) + (F z (κ z) w - nominalField F z (κ z)) := by abel
      rw [hsplit, map_add]
      have hpert : fderiv ℝ V z (F z (κ z) w - nominalField F z (κ z)) ≤ L_V * δ_w :=
        (le_abs_self _).trans <|
          (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (fderiv ℝ V z) _).trans <|
            mul_le_mul (hgrad z hz1 hz2) (hdist z hz1 hz2 w hw) (norm_nonneg _) hL_V
      linarith [hnom z hz1 hz2]).1

end BoundaryTighteningAndRCI

end Papers.arxiv_2012_03428
