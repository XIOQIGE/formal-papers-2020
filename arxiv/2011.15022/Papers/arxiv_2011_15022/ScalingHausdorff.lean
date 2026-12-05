module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2011_15022.ScalingBasic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Local Hausdorff Convergence of Scaled Planar Domains

This module formalizes local Hausdorff convergence of closed and open sets in $\mathbb{C}$,
compact-subset absorption and closure exclusion, and local Hausdorff convergence of both scaled
local domains $D_j' = T_j(U \cap D)$ and scaled global domains $D_j = T_j(D)$ to
`limitHalfSpace ψ p`, under standard Lean axioms, for Amar Deep Sarkar, *Boundary behaviour of
the Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`).

## Main declarations

* `Papers.arxiv_2011_15022.truncClosedBall`, `Papers.arxiv_2011_15022.localHausdorffDist`,
  `Papers.arxiv_2011_15022.TendstoClosedLocalHausdorff`,
  `Papers.arxiv_2011_15022.TendstoOpenLocalHausdorff`:
  local Hausdorff convergence of closed and open planar sets, compact-subset absorption, and
  closure exclusion.
* `Papers.arxiv_2011_15022.IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledLocalDomain`,
  `Papers.arxiv_2011_15022.IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledDomain`:
  local Hausdorff convergence $D_j' \to \mathcal{H}$ and $D_j \to \mathcal{H}$.

## Source correspondence

* `main.tex`, Section 2 (,
  lines 377–400): `truncClosedBall`, `localHausdorffDist`, `TendstoClosedLocalHausdorff`,
  `TendstoOpenLocalHausdorff`, `TendstoOpenLocalHausdorff.eventually_subset_of_isCompact_subset`,
  `TendstoOpenLocalHausdorff.eventually_disjoint_closure_of_isCompact_disjoint`,
  `IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledLocalDomain`,
  `IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledDomain`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2011_15022

/-! ### Local Hausdorff convergence of closed and open planar sets -/

/-- Truncation `A^R = A ∩ Metric.closedBall 0 R` of a planar set `A`. -/
noncomputable def truncClosedBall (R : ℝ) (A : Set ℂ) : Set ℂ :=
  A ∩ Metric.closedBall 0 R

/-- Definitional formula for `truncClosedBall`. -/
theorem truncClosedBall_def (R : ℝ) (A : Set ℂ) :
    truncClosedBall R A = A ∩ Metric.closedBall 0 R := rfl

/-- Simp membership characterization of `truncClosedBall`. -/
@[simp, grind =]
theorem mem_truncClosedBall_iff {R : ℝ} {A : Set ℂ} {z : ℂ} :
    z ∈ truncClosedBall R A ↔ z ∈ A ∧ z ∈ Metric.closedBall 0 R := Iff.rfl

private lemma isBounded_truncClosedBall (R : ℝ) (A : Set ℂ) :
    Bornology.IsBounded (truncClosedBall R A) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_right

/-- The local Hausdorff semi-distance `d_H^(R)(A, B) = d_H(A ∩ B̄(0, R), B ∩ B̄(0, R))`. -/
noncomputable def localHausdorffDist (R : ℝ) (A B : Set ℂ) : ℝ :=
  Metric.hausdorffDist (truncClosedBall R A) (truncClosedBall R B)

/-- Definitional formula for `localHausdorffDist`. -/
theorem localHausdorffDist_def (R : ℝ) (A B : Set ℂ) :
    localHausdorffDist R A B =
      Metric.hausdorffDist (truncClosedBall R A) (truncClosedBall R B) := rfl

/-- Local Hausdorff convergence of closed sets in `ℂ`, guarding against `hausdorffDist ∅ K = 0`. -/
def TendstoClosedLocalHausdorff (A_seq : ℕ → Set ℂ) (A : Set ℂ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    (∀ᶠ n in atTop, (truncClosedBall R (A_seq n)).Nonempty ↔ (truncClosedBall R A).Nonempty) ∧
      Tendsto (fun n ↦ localHausdorffDist R (A_seq n) A) atTop (𝓝 0)

/-- Definitional characterization of `TendstoClosedLocalHausdorff`. -/
theorem tendstoClosedLocalHausdorff_def (A_seq : ℕ → Set ℂ) (A : Set ℂ) :
    TendstoClosedLocalHausdorff A_seq A ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        (∀ᶠ n in atTop,
          (truncClosedBall R (A_seq n)).Nonempty ↔ (truncClosedBall R A).Nonempty) ∧
          Tendsto (fun n ↦ localHausdorffDist R (A_seq n) A) atTop (𝓝 0) := Iff.rfl

/-- Simp characterization of `TendstoClosedLocalHausdorff`. -/
@[simp, grind =]
theorem tendstoClosedLocalHausdorff_iff {A_seq : ℕ → Set ℂ} {A : Set ℂ} :
    TendstoClosedLocalHausdorff A_seq A ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        (∀ᶠ n in atTop,
          (truncClosedBall R (A_seq n)).Nonempty ↔ (truncClosedBall R A).Nonempty) ∧
          Tendsto (fun n ↦ localHausdorffDist R (A_seq n) A) atTop (𝓝 0) := Iff.rfl

/-- Equivalence of `TendstoClosedLocalHausdorff` with `Metric.hausdorffEDist` convergence on
`truncClosedBall R`. -/
theorem tendstoClosedLocalHausdorff_iff_hausdorffEDist {A_seq : ℕ → Set ℂ} {A : Set ℂ} :
    TendstoClosedLocalHausdorff A_seq A ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        Tendsto (fun n ↦ Metric.hausdorffEDist (truncClosedBall R (A_seq n))
          (truncClosedBall R A)) atTop (𝓝 0) := by
  refine ⟨fun ⟨R₀, hR₀, hR⟩ ↦ ⟨R₀, hR₀, fun R hle ↦ ?_⟩,
    fun ⟨R₀, hR₀, hR⟩ ↦ ⟨R₀, hR₀, fun R hle ↦ ?_⟩⟩
  · obtain ⟨hne, hdist⟩ := hR R hle
    rcases (truncClosedBall R A).eq_empty_or_nonempty with hemp | hnonemp
    · have hev : (fun _ : ℕ ↦ (0 : ENNReal)) =ᶠ[atTop]
          fun n ↦ Metric.hausdorffEDist (truncClosedBall R (A_seq n)) (truncClosedBall R A) := by
        filter_upwards [hne] with n hn
        have hn_emp : truncClosedBall R (A_seq n) = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (by simpa [hemp] using hn.mp)
        simp [hemp, hn_emp]
      exact tendsto_const_nhds.congr' hev
    · have hev_fin : (fun n ↦ ENNReal.ofReal (localHausdorffDist R (A_seq n) A)) =ᶠ[atTop]
          fun n ↦ Metric.hausdorffEDist (truncClosedBall R (A_seq n)) (truncClosedBall R A) := by
        filter_upwards [hne] with n hn
        exact ENNReal.ofReal_toReal (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (hn.mpr hnonemp) hnonemp (isBounded_truncClosedBall R _) (isBounded_truncClosedBall R _))
      have hconv : Tendsto (ENNReal.ofReal ∘ fun n ↦ localHausdorffDist R (A_seq n) A)
          atTop (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hdist
      rw [ENNReal.ofReal_zero] at hconv
      exact hconv.congr' hev_fin
  · have hed := hR R hle
    refine ⟨?_, (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hed⟩
    filter_upwards [hed (Iio_mem_nhds zero_lt_one)] with n hn
    rcases Metric.empty_or_nonempty_of_hausdorffEDist_ne_top (ne_top_of_lt hn) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- Local Hausdorff convergence of open sets in `ℂ`: both closures and frontiers converge in
`TendstoClosedLocalHausdorff`. -/
def TendstoOpenLocalHausdorff (Ω_seq : ℕ → Set ℂ) (Ω : Set ℂ) : Prop :=
  TendstoClosedLocalHausdorff (fun j ↦ closure (Ω_seq j)) (closure Ω) ∧
    TendstoClosedLocalHausdorff (fun j ↦ frontier (Ω_seq j)) (frontier Ω)

/-- Definitional characterization of `TendstoOpenLocalHausdorff`. -/
theorem tendstoOpenLocalHausdorff_def (Ω_seq : ℕ → Set ℂ) (Ω : Set ℂ) :
    TendstoOpenLocalHausdorff Ω_seq Ω ↔
      TendstoClosedLocalHausdorff (fun j ↦ closure (Ω_seq j)) (closure Ω) ∧
        TendstoClosedLocalHausdorff (fun j ↦ frontier (Ω_seq j)) (frontier Ω) := Iff.rfl

/-- Simp characterization of `TendstoOpenLocalHausdorff`. -/
@[simp, grind =]
theorem tendstoOpenLocalHausdorff_iff {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} :
    TendstoOpenLocalHausdorff Ω_seq Ω ↔
      TendstoClosedLocalHausdorff (fun j ↦ closure (Ω_seq j)) (closure Ω) ∧
        TendstoClosedLocalHausdorff (fun j ↦ frontier (Ω_seq j)) (frontier Ω) := Iff.rfl

/-- **Compact closure exclusion:** if `TendstoOpenLocalHausdorff Ω_seq Ω` and `K` is compact and
disjoint from `closure Ω`, then eventually `K` is disjoint from `closure (Ω_seq j)`. -/
theorem TendstoOpenLocalHausdorff.eventually_disjoint_closure_of_isCompact_disjoint
    {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} (h : TendstoOpenLocalHausdorff Ω_seq Ω) {K : Set ℂ}
    (hK : IsCompact K) (hdisj : Disjoint K (closure Ω)) :
    ∀ᶠ j in atTop, Disjoint K (closure (Ω_seq j)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ ↦ disjoint_bot_left
  obtain ⟨R₀, _, hcl⟩ := h.1
  obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall 0
  rcases (closure Ω).eq_empty_or_nonempty with hclemp | ⟨w₀, hw₀⟩
  · let R : ℝ := max R₀ (max M 1)
    obtain ⟨hne, _⟩ := hcl R (le_max_left _ _)
    filter_upwards [hne] with j hj
    have hj_emp : truncClosedBall R (closure (Ω_seq j)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (by simpa [truncClosedBall, hclemp] using hj.mp)
    refine Set.disjoint_left.mpr fun x hxK hxcl ↦ ?_
    have hxR : x ∈ Metric.closedBall (0 : ℂ) R :=
      Metric.closedBall_subset_closedBall ((le_max_left M 1).trans (le_max_right R₀ _)) (hKM hxK)
    have : x ∈ truncClosedBall R (closure (Ω_seq j)) := ⟨hxcl, hxR⟩
    rwa [hj_emp] at this
  · let R : ℝ := max R₀ (max M ‖w₀‖ + 1)
    have hw₀_mem : w₀ ∈ truncClosedBall R (closure Ω) :=
      ⟨hw₀, mem_closedBall_zero_iff.mpr (by
        linarith [le_max_right M ‖w₀‖, le_max_right R₀ (max M ‖w₀‖ + 1)])⟩
    have hCR_ne : (truncClosedBall R (closure Ω)).Nonempty := ⟨w₀, hw₀_mem⟩
    have hCR_closed : IsClosed (truncClosedBall R (closure Ω)) :=
      isClosed_closure.inter Metric.isClosed_closedBall
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne
      (Metric.continuous_infDist_pt (truncClosedBall R (closure Ω))).continuousOn
    have hδ_pos : 0 < Metric.infDist x₀ (truncClosedBall R (closure Ω)) :=
      (hCR_closed.notMem_iff_infDist_pos hCR_ne).mp fun hx₀C ↦
        Set.disjoint_left.mp hdisj hx₀K hx₀C.1
    obtain ⟨hne, hdist⟩ := hcl R (le_max_left _ _)
    filter_upwards [hne, hdist (Iio_mem_nhds hδ_pos)] with j hj_ne hj_lt
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hj_ne.mpr hCR_ne) hCR_ne
      (isBounded_truncClosedBall R _) (isBounded_truncClosedBall R _)
    refine Set.disjoint_left.mpr fun x hxK hxcl ↦ ?_
    have hxR : x ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp (hKM hxK), le_max_left M ‖w₀‖,
        le_max_right R₀ (max M ‖w₀‖ + 1)])
    obtain ⟨y, hyC, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
      (⟨hxcl, hxR⟩ : x ∈ truncClosedBall R (closure (Ω_seq j)))
      (Set.mem_Iio.mp hj_lt) hfin
    have hmin_x : Metric.infDist x₀ (truncClosedBall R (closure Ω)) ≤
        Metric.infDist x (truncClosedBall R (closure Ω)) := hx₀_min hxK
    linarith [Metric.infDist_le_dist_of_mem (x := x) hyC]

private lemma eventually_ball_subset_of_tendstoOpenLocalHausdorff {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ_seq : ∀ᶠ j in atTop, IsOpen (Ω_seq j))
    (hconv : TendstoOpenLocalHausdorff Ω_seq Ω) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x (2 * r) ⊆ Ω) :
    ∀ᶠ j in atTop, Metric.ball x r ⊆ Ω_seq j := by
  obtain ⟨R₁, _, hcl⟩ := hconv.1
  obtain ⟨R₂, _, hfr⟩ := hconv.2
  let R : ℝ := max (max R₁ R₂) (‖x‖ + 2 * r + 1)
  have hxR : x ∈ truncClosedBall R (closure Ω) :=
    ⟨subset_closure (hball (Metric.mem_closedBall_self (by positivity))),
      mem_closedBall_zero_iff.mpr (by linarith [le_max_right (max R₁ R₂) (‖x‖ + 2 * r + 1)])⟩
  have hCR_ne : (truncClosedBall R (closure Ω)).Nonempty := ⟨x, hxR⟩
  obtain ⟨hne_cl, hdist_cl⟩ := hcl R ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hne_fr, hdist_fr⟩ := hfr R ((le_max_right _ _).trans (le_max_left _ _))
  have hy_in_R : ∀ y ∈ Metric.ball x r, y ∈ Metric.closedBall (0 : ℂ) R := fun y hyb ↦ by
    rw [mem_closedBall_zero_iff]
    linarith [mem_ball_iff_norm.mp hyb, norm_le_insert' y x,
      le_max_right (max R₁ R₂) (‖x‖ + 2 * r + 1)]
  have hdisj_fr : ∀ᶠ j in atTop, Disjoint (Metric.ball x r) (frontier (Ω_seq j)) := by
    rcases (truncClosedBall R (frontier Ω)).eq_empty_or_nonempty with hfr_emp | hfr_ne
    · filter_upwards [hne_fr] with j hj_ne
      have hj_emp : truncClosedBall R (frontier (Ω_seq j)) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (by simpa [hfr_emp] using hj_ne.mp)
      refine Set.disjoint_left.mpr fun y hyb hyfr ↦ ?_
      have : y ∈ truncClosedBall R (frontier (Ω_seq j)) := ⟨hyfr, hy_in_R y hyb⟩
      rwa [hj_emp] at this
    · filter_upwards [hne_fr, hdist_fr (Iio_mem_nhds (half_pos hr))] with j hj_ne hj_lt
      have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hj_ne.mpr hfr_ne) hfr_ne
        (isBounded_truncClosedBall R _) (isBounded_truncClosedBall R _)
      refine Set.disjoint_left.mpr fun y hyb hyfr ↦ ?_
      obtain ⟨z, hzC, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
        (⟨hyfr, hy_in_R y hyb⟩ : y ∈ truncClosedBall R (frontier (Ω_seq j)))
        (Set.mem_Iio.mp hj_lt) hfin
      have hzΩ : z ∈ Ω := hball (Metric.mem_closedBall.mpr (by
        have h1 : dist y x < r := Metric.mem_ball.mp hyb
        have h2 : dist y z < r / 2 := hyz
        calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
          _ = dist y z + dist y x := by rw [dist_comm z y]
          _ ≤ r / 2 + r := by linarith
          _ ≤ 2 * r := by linarith))
      exact hzC.1.2 (hΩ.interior_eq.symm ▸ hzΩ)
  filter_upwards [hΩ_seq, hne_cl, hdist_cl (Iio_mem_nhds hr), hdisj_fr] with
    j hj_open hj_ne hj_lt hj_disj
  have hfin_cl := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hj_ne.mpr hCR_ne) hCR_ne
    (isBounded_truncClosedBall R _) (isBounded_truncClosedBall R _)
  obtain ⟨w, hwC, hwx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hxR
    (Set.mem_Iio.mp hj_lt) hfin_cl
  have hw_ball : w ∈ Metric.ball x r := Metric.mem_ball.mpr hwx
  have hcov : Metric.ball x r ⊆ Ω_seq j ∪ (closure (Ω_seq j))ᶜ := fun y hy ↦ by
    by_cases hycl : y ∈ closure (Ω_seq j)
    · left
      have hy_not_fr : y ∉ frontier (Ω_seq j) := Set.disjoint_left.mp hj_disj hy
      rw [frontier, hj_open.interior_eq, Set.mem_sdiff, not_and] at hy_not_fr
      exact not_not.mp (hy_not_fr hycl)
    · exact Or.inr hycl
  intro y hy
  rcases hcov hy with hy_in | hy_out
  · exact hy_in
  · obtain ⟨z, _, hz_in, hz_out⟩ :=
      (convex_ball x r).isPreconnected (Ω_seq j) (closure (Ω_seq j))ᶜ hj_open
        isClosed_closure.isOpen_compl hcov
        ⟨w, hw_ball, (hcov hw_ball).resolve_right fun hno ↦ hno hwC.1⟩ ⟨y, hy, hy_out⟩
    exact False.elim (hz_out (subset_closure hz_in))

/-- **Compact subset absorption:** if `IsOpen Ω`, eventually `IsOpen (Ω_seq j)`, and
`TendstoOpenLocalHausdorff Ω_seq Ω`, then every compact `K ⊆ Ω` is eventually contained in
`Ω_seq j`. -/
theorem TendstoOpenLocalHausdorff.eventually_subset_of_isCompact_subset
    {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} (hconv : TendstoOpenLocalHausdorff Ω_seq Ω)
    (hΩ : IsOpen Ω) (hΩ_seq : ∀ᶠ j in atTop, IsOpen (Ω_seq j)) {K : Set ℂ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ᶠ j in atTop, K ⊆ Ω_seq j := by
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ Ω := fun x hx ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hΩ x (hKΩ hx)
    exact ⟨δ / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨s, hs_cov⟩ :=
    hK.elim_nhds_subcover' (fun x hx ↦ Metric.ball x (r x hx)) fun x hx ↦
      Metric.ball_mem_nhds x (hr_pos x hx)
  have hall : ∀ᶠ j in atTop, ∀ x ∈ s, Metric.ball (x : ℂ) (r x.1 x.2) ⊆ Ω_seq j :=
    (Filter.eventually_all_finset s).mpr fun x _ ↦
      eventually_ball_subset_of_tendstoOpenLocalHausdorff hΩ hΩ_seq hconv (hr_pos x.1 x.2)
        (hr_sub x.1 x.2)
  filter_upwards [hall] with j hj z hzK
  obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs_cov hzK)
  exact hj x hxs hzx

private lemma inter_closure_local_eq {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) :
    U ∩ closure (U ∩ D) = {u ∈ U | ψ u ≤ 0} := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨huU, hucl⟩
    refine ⟨huU, ?_⟩
    by_contra hpos
    push Not at hpos
    have hopen : IsOpen {y ∈ U | 0 < ψ y} :=
      h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 isOpen_Ioi
    obtain ⟨y, ⟨⟨_, hypos⟩, hyUD⟩⟩ := _root_.mem_closure_iff.mp hucl _ hopen ⟨huU, hpos⟩
    linarith [(h.mem_inter_iff.mp hyUD).2]
  · rintro ⟨huU, hψu⟩
    refine ⟨huU, ?_⟩
    rcases lt_or_eq_of_le hψu with hlt | heq
    · exact subset_closure (h.mem_inter_iff.mpr ⟨huU, hlt⟩)
    · have huF : u ∈ U ∩ frontier D := h.mem_inter_frontier_iff.mpr ⟨huU, heq⟩
      set ω := limitNormalVec ψ u
      have hω_ne : ω ≠ 0 := h.limitNormalVec_ne_zero_of_mem huF
      have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
      have hd : HasDerivAt (fun t : ℝ ↦ ψ (u - (t : ℂ) * ω)) (-(‖ω‖ ^ 2)) 0 := by
        have hline : HasFDerivAt (fun t : ℝ ↦ u - (t : ℂ) * ω)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (-ω)) 0 := by
          have h1 : (fun t : ℝ ↦ u - (t : ℂ) * ω) = fun t : ℝ ↦ u + t • (-ω) := by
            ext t; rw [Complex.real_smul]; ring
          rw [h1]
          simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const (-ω)).const_add u
        have hcomp := (by simpa using (h.differentiableAt huU).hasFDerivAt :
          HasFDerivAt ψ (fderiv ℝ ψ u) (u - ((0 : ℝ) : ℂ) * ω)).comp (0 : ℝ) hline
        refine hcomp.hasDerivAt.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, one_smul, map_neg, ← re_conj_limitNormalVec_mul]
        have hmul : (starRingEnd ℂ (limitNormalVec ψ u) * ω).re = ‖ω‖ ^ 2 := by
          change (starRingEnd ℂ ω * ω).re = ‖ω‖ ^ 2
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hU_ball⟩ := Metric.isOpen_iff.mp h.1 u huU
      have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (u - (t : ℂ) * ω) - ψ u) / t < 0 := by
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (u - ((0 + t : ℝ) : ℂ) * ω) -
            ψ (u - ((0 : ℝ) : ℂ) * ω))) (𝓝[>] 0) (𝓝 (-(‖ω‖ ^ 2))) :=
          hd.tendsto_slope_zero_right
        filter_upwards [htend (Iio_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hω_pos)))] with t ht
        simpa [div_eq_inv_mul] using ht
      obtain ⟨δ₂, hδ₂, hψ_neg⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hneg_ev)
      set t : ℝ := min (min (δ₁ / (2 * ‖ω‖)) (δ₂ / 2)) (ε / (2 * ‖ω‖))
      have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have ht_δ₂ : dist t 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [(min_le_left (min (δ₁ / (2 * ‖ω‖)) (δ₂ / 2)) (ε / (2 * ‖ω‖))).trans
          (min_le_right _ _)]
      have hdiv_neg := hψ_neg ht_δ₂ ht_pos
      rw [heq, sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hdiv_neg
      have hdist_u : dist u (u - (t : ℂ) * ω) = t * ‖ω‖ := by
        rw [dist_eq_norm, show u - (u - (t : ℂ) * ω) = (t : ℂ) * ω by ring, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have hu_in_U : u - (t : ℂ) * ω ∈ U := hU_ball (Metric.mem_ball.mpr (by
        rw [dist_comm, hdist_u]
        have hle : t ≤ δ₁ / (2 * ‖ω‖) := (min_le_left _ _).trans (min_le_left _ _)
        have h1 : t * ‖ω‖ ≤ δ₁ / 2 := by
          calc t * ‖ω‖ ≤ δ₁ / (2 * ‖ω‖) * ‖ω‖ := mul_le_mul_of_nonneg_right hle hω_pos.le
            _ = δ₁ / 2 := by field_simp [hω_pos.ne']
        linarith))
      refine ⟨u - (t : ℂ) * ω, h.mem_inter_iff.mpr ⟨hu_in_U, hdiv_neg⟩, ?_⟩
      rw [hdist_u]
      have hle : t ≤ ε / (2 * ‖ω‖) := min_le_right _ _
      calc t * ‖ω‖ ≤ ε / (2 * ‖ω‖) * ‖ω‖ := mul_le_mul_of_nonneg_right hle hω_pos.le
        _ = ε / 2 := by field_simp [hω_pos.ne']
        _ < ε := half_lt_self hε

private lemma inter_frontier_local_eq {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) :
    U ∩ frontier (U ∩ D) = {u ∈ U | ψ u = 0} := by
  have hUD_open : IsOpen (U ∩ D) := by
    rw [h.2.2.2.2.1]
    exact h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 isOpen_Iio
  rw [frontier, hUD_open.interior_eq]
  ext u
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨huU, hucl, hunot⟩ ↦ ⟨huU, le_antisymm
      (((Set.ext_iff.mp (inter_closure_local_eq h) u).mp ⟨huU, hucl⟩).2)
      (not_lt.mp fun hlt ↦ hunot (h.mem_inter_iff.mpr ⟨huU, hlt⟩))⟩,
    fun ⟨huU, hψ0⟩ ↦ ⟨huU,
      ((Set.ext_iff.mp (inter_closure_local_eq h) u).mpr ⟨huU, hψ0.le⟩).2,
      fun huUD ↦ (h.mem_inter_iff.mp huUD).2.ne hψ0⟩⟩

private lemma open_inter_closure_and_frontier_eq {B S₁ S₂ : Set ℂ} (hB : IsOpen B)
    (heq : B ∩ S₁ = B ∩ S₂) :
    B ∩ closure S₁ = B ∩ closure S₂ ∧ B ∩ frontier S₁ = B ∩ frontier S₂ := by
  have hcl : B ∩ closure S₁ = B ∩ closure S₂ := by
    ext x
    simp only [Set.mem_inter_iff, _root_.mem_closure_iff]
    refine ⟨fun ⟨hxB, hx1⟩ ↦ ⟨hxB, fun V hV hxV ↦ ?_⟩,
      fun ⟨hxB, hx2⟩ ↦ ⟨hxB, fun V hV hxV ↦ ?_⟩⟩
    · obtain ⟨y, ⟨hyV, hyB⟩, hyS₁⟩ := hx1 (V ∩ B) (hV.inter hB) ⟨hxV, hxB⟩
      have hy2 : y ∈ B ∩ S₂ := heq ▸ ⟨hyB, hyS₁⟩
      exact ⟨y, hyV, hy2.2⟩
    · obtain ⟨y, ⟨hyV, hyB⟩, hyS₂⟩ := hx2 (V ∩ B) (hV.inter hB) ⟨hxV, hxB⟩
      have hy1 : y ∈ B ∩ S₁ := heq.symm ▸ ⟨hyB, hyS₂⟩
      exact ⟨y, hyV, hy1.2⟩
  have hint : B ∩ interior S₁ = B ∩ interior S₂ := by
    ext x
    simp only [Set.mem_inter_iff, mem_interior_iff_mem_nhds]
    exact ⟨fun ⟨hxB, hx1⟩ ↦ ⟨hxB, Filter.mem_of_superset
        (heq ▸ Filter.inter_mem (hB.mem_nhds hxB) hx1) Set.inter_subset_right⟩,
      fun ⟨hxB, hx2⟩ ↦ ⟨hxB, Filter.mem_of_superset
        (heq.symm ▸ Filter.inter_mem (hB.mem_nhds hxB) hx2) Set.inter_subset_right⟩⟩
  refine ⟨hcl, ?_⟩
  ext x
  simp only [frontier, Set.mem_inter_iff, Set.mem_sdiff]
  exact ⟨fun ⟨hxB, hxcl, hxint⟩ ↦ ⟨hxB, ((Set.ext_iff.mp hcl x).mp ⟨hxB, hxcl⟩).2,
      fun h2 ↦ hxint ((Set.ext_iff.mp hint x).mpr ⟨hxB, h2⟩).2⟩,
    fun ⟨hxB, hxcl, hxint⟩ ↦ ⟨hxB, ((Set.ext_iff.mp hcl x).mpr ⟨hxB, hxcl⟩).2,
      fun h1 ↦ hxint ((Set.ext_iff.mp hint x).mp ⟨hxB, h1⟩).2⟩⟩

private lemma pull_to_frontier_closedBall {ψ : ℂ → ℝ} {p w : ℂ} {R r δ : ℝ}
    (hω : limitNormalVec ψ p ≠ 0) (hR : 2 / ‖limitNormalVec ψ p‖ ≤ R) (hr_pos : 0 < r)
    (hr_le : r ≤ 1 / (2 * ‖limitNormalVec ψ p‖))
    (hδ_s : δ ≤ r / (4 * (R + 1)) * R * ‖limitNormalVec ψ p‖ / 4)
    (hδ_r : δ ≤ r * ‖limitNormalVec ψ p‖ / 2)
    (hwR : w ∈ Metric.closedBall (0 : ℂ) R) (hw_abs : |limitDefiningFun ψ p w| ≤ δ) :
    ∃ z ∈ truncClosedBall R (frontier (limitHalfSpace ψ p)), dist w z ≤ r := by
  set ω := limitNormalVec ψ p
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  set ν : ℂ := ω / (‖ω‖ : ℂ)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, div_self hω_pos.ne']
  have hω_ν : fderiv ℝ ψ p ν = ‖ω‖ := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) = starRingEnd ℂ ω from rfl]
    dsimp only [ν]
    rw [mul_div_assoc', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hω_pos.ne']
  set z₀ : ℂ := (1 / ‖ω‖) • ν
  have hz₀_fr : fderiv ℝ ψ p z₀ = 1 := by
    rw [map_smul, smul_eq_mul, hω_ν, div_mul_cancel₀ _ hω_pos.ne']
  have hz₀_norm : ‖z₀‖ ≤ R / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hν_norm, mul_one]
    calc 1 / ‖ω‖ = (2 / ‖ω‖) / 2 := by ring
      _ ≤ R / 2 := by linarith
  set z₁ : ℂ := w - (limitDefiningFun ψ p w / ‖ω‖) • ν
  have hz₁_fr : fderiv ℝ ψ p z₁ = 1 := by
    rw [map_sub, map_smul, smul_eq_mul, hω_ν, div_mul_cancel₀ _ hω_pos.ne',
      limitDefiningFun_eq_fderiv]
    ring
  set s : ℝ := r / (4 * (R + 1))
  have hs_pos : 0 < s := by positivity
  have hr_le_R : r ≤ R / 4 := by
    have : 1 / (2 * ‖ω‖) = (2 / ‖ω‖) / 4 := by ring
    linarith
  have hs_lt1 : s < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hwz₁ : ‖w - z₁‖ ≤ δ / ‖ω‖ := by
    rw [show w - z₁ = (limitDefiningFun ψ p w / ‖ω‖) • ν by dsimp only [z₁]; module,
      norm_smul, Real.norm_eq_abs, hν_norm, mul_one, abs_div, abs_of_pos hω_pos]
    exact div_le_div_of_nonneg_right hw_abs hω_pos.le
  have hδ_s' : δ / ‖ω‖ ≤ s * R / 4 := (div_le_iff₀ hω_pos).mpr (by linarith)
  have hδ_r' : δ / ‖ω‖ ≤ r / 2 := (div_le_iff₀ hω_pos).mpr (by linarith)
  have hz₁_norm : ‖z₁‖ ≤ R + s * R / 4 := by
    have htri : ‖z₁‖ ≤ ‖w‖ + ‖w - z₁‖ := by
      have h1 := norm_sub_le w (w - z₁)
      rwa [sub_sub_cancel] at h1
    linarith [mem_closedBall_zero_iff.mp hwR, hwz₁.trans hδ_s']
  set z₂ : ℂ := (1 - s) • z₁ + s • z₀
  refine ⟨z₂, ⟨?_, ?_⟩, ?_⟩
  · rw [frontier_limitHalfSpace, Set.mem_ofPred_eq, limitDefiningFun_eq_fderiv,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz₁_fr, hz₀_fr]
    ring
  · rw [mem_closedBall_zero_iff]
    calc ‖z₂‖ ≤ ‖(1 - s) • z₁‖ + ‖s • z₀‖ := norm_add_le _ _
      _ = (1 - s) * ‖z₁‖ + s * ‖z₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hs_pos.le]
      _ ≤ (1 - s) * (R + s * R / 4) + s * (R / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁_norm (by linarith))
            (mul_le_mul_of_nonneg_left hz₀_norm hs_pos.le)
      _ ≤ R := by
          have : (1 - s) * (R + s * R / 4) + s * (R / 2) = R - s * R * (1 + s) / 4 := by ring
          rw [this]
          have : 0 ≤ s * R * (1 + s) / 4 := by positivity
          linarith
  · have hz₁z₂ : ‖z₁ - z₂‖ ≤ r / 2 := by
      rw [show z₁ - z₂ = s • (z₁ - z₀) by dsimp only [z₂]; module, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      have hsum : ‖z₁ - z₀‖ ≤ 2 * (R + 1) := by
        have htri := norm_sub_le z₁ z₀
        have : s * R / 4 ≤ R / 4 := by nlinarith
        linarith
      calc s * ‖z₁ - z₀‖ ≤ r / (4 * (R + 1)) * (2 * (R + 1)) :=
            mul_le_mul_of_nonneg_left hsum hs_pos.le
        _ = r / 2 := by field_simp [(by positivity : R + 1 ≠ 0)]; ring
    rw [dist_eq_norm]
    calc ‖w - z₂‖ ≤ ‖w - z₁‖ + ‖z₁ - z₂‖ := norm_sub_le_norm_sub_add_norm_sub w z₁ z₂
      _ ≤ r / 2 + r / 2 := add_le_add (hwz₁.trans hδ_r') hz₁z₂
      _ = r := add_halves r

/-- **Local Hausdorff convergence of scaled local domains `D_j' = T_j(U ∩ D)` to
`limitHalfSpace ψ p`.** -/
theorem IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledLocalDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoOpenLocalHausdorff (fun j ↦ scaledLocalDomain D U ψ (p_seq j))
      (limitHalfSpace ψ p) := by
  set ω := limitNormalVec ψ p
  have hω_ne : ω ≠ 0 := h.limitNormalVec_ne_zero
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
  set ν : ℂ := ω / (‖ω‖ : ℂ)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, div_self hω_pos.ne']
  have hω_ν : fderiv ℝ ψ p ν = ‖ω‖ := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) = starRingEnd ℂ ω from rfl]
    dsimp only [ν]
    rw [mul_div_assoc', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hω_pos.ne']
  have hψ_shift : ∀ (z : ℂ) (t : ℝ),
      limitDefiningFun ψ p (z + t • ν) = limitDefiningFun ψ p z + t * ‖ω‖ := fun z t ↦ by
    rw [limitDefiningFun_eq_fderiv, limitDefiningFun_eq_fderiv, map_add, map_smul, smul_eq_mul,
      hω_ν, add_assoc]
  set z₀ : ℂ := (1 / ‖ω‖) • ν
  have hz₀_fr : limitDefiningFun ψ p z₀ = 0 := by
    have h0 := hψ_shift 0 (1 / ‖ω‖)
    rw [zero_add, limitDefiningFun_zero, div_mul_cancel₀ _ hω_pos.ne'] at h0
    linarith
  have hz₀_norm : ‖z₀‖ = 1 / ‖ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hν_norm, mul_one]
  set R₀ : ℝ := 2 / ‖ω‖
  have hR₀_pos : 0 < R₀ := by positivity
  have htrunc_char : ∀ R : ℝ, ∀ᶠ j in atTop,
      truncClosedBall R (closure (scaledLocalDomain D U ψ (p_seq j))) =
        {z ∈ Metric.closedBall 0 R | scaledDefiningFun ψ (p_seq j) z ≤ 0} ∧
      truncClosedBall R (frontier (scaledLocalDomain D U ψ (p_seq j))) =
        {z ∈ Metric.closedBall 0 R | scaledDefiningFun ψ (p_seq j) z = 0} ∧
      ContinuousOn (scaledDefiningFun ψ (p_seq j)) (Metric.closedBall 0 R) := fun R ↦ by
    filter_upwards [h.eventually_mem_inter_and_neg hpD hpt,
      h.eventually_subset_image_scalingMap hpD hpt (isCompact_closedBall 0 R)] with
      j ⟨_, hψj⟩ hcov
    let Tj := scalingHomeomorph hψj.ne
    have hcl_img : closure (scaledLocalDomain D U ψ (p_seq j)) = Tj '' closure (U ∩ D) :=
      (Tj.image_closure (U ∩ D)).symm
    have hfr_img : frontier (scaledLocalDomain D U ψ (p_seq j)) = Tj '' frontier (U ∩ D) :=
      (Tj.image_frontier (U ∩ D)).symm
    have hinvU : ∀ z ∈ Metric.closedBall (0 : ℂ) R, scalingMapInv ψ (p_seq j) z ∈ U := by
      intro z hz; obtain ⟨u, huU, rfl⟩ := hcov hz; rwa [scalingMapInv_scalingMap hψj.ne]
    have hsign_pos : 0 < (-(ψ (p_seq j)))⁻¹ := inv_pos.mpr (neg_pos.mpr hψj)
    refine ⟨?_, ?_, continuousOn_const.mul (h.2.2.2.1.continuousOn.comp
      (differentiable_scalingMapInv ψ (p_seq j)).continuous.continuousOn hinvU)⟩
    · ext z
      simp only [mem_truncClosedBall_iff, hcl_img, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, hucl, hz_eq⟩, hzR⟩
        have hz_eq' : scalingMap ψ (p_seq j) u = z := hz_eq
        have hu_eq : u = scalingMapInv ψ (p_seq j) z := by
          rw [← hz_eq', scalingMapInv_scalingMap hψj.ne]
        have huU : u ∈ U := hu_eq ▸ hinvU z hzR
        have hψu : ψ u ≤ 0 := ((Set.ext_iff.mp (inter_closure_local_eq h) u).mp ⟨huU, hucl⟩).2
        refine ⟨hzR, ?_⟩
        rw [← hz_eq', scaledDefiningFun_apply, scalingMapInv_scalingMap hψj.ne]
        exact mul_nonpos_of_nonneg_of_nonpos hsign_pos.le hψu
      · rintro ⟨hzR, hψz⟩
        rw [scaledDefiningFun_apply, mul_nonpos_iff] at hψz
        have hψ_le : ψ (scalingMapInv ψ (p_seq j) z) ≤ 0 :=
          (hψz.resolve_right fun h1 ↦ not_le_of_gt hsign_pos h1.1).2
        have hucl := ((Set.ext_iff.mp (inter_closure_local_eq h) _).mpr ⟨hinvU z hzR, hψ_le⟩).2
        exact ⟨⟨_, hucl, scalingMap_scalingMapInv hψj.ne z⟩, hzR⟩
    · ext z
      simp only [mem_truncClosedBall_iff, hfr_img, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, hufr, hz_eq⟩, hzR⟩
        have hz_eq' : scalingMap ψ (p_seq j) u = z := hz_eq
        have hu_eq : u = scalingMapInv ψ (p_seq j) z := by
          rw [← hz_eq', scalingMapInv_scalingMap hψj.ne]
        have huU : u ∈ U := hu_eq ▸ hinvU z hzR
        have hψu : ψ u = 0 := ((Set.ext_iff.mp (inter_frontier_local_eq h) u).mp ⟨huU, hufr⟩).2
        refine ⟨hzR, ?_⟩
        rw [← hz_eq', scaledDefiningFun_apply, scalingMapInv_scalingMap hψj.ne, hψu, mul_zero]
      · rintro ⟨hzR, hψz⟩
        rw [scaledDefiningFun_apply, mul_eq_zero] at hψz
        have hufr := ((Set.ext_iff.mp (inter_frontier_local_eq h) _).mpr
          ⟨hinvU z hzR, hψz.resolve_left hsign_pos.ne'⟩).2
        exact ⟨⟨_, hufr, scalingMap_scalingMapInv hψj.ne z⟩, hzR⟩
  refine ⟨⟨R₀, hR₀_pos, fun R hR_ge ↦ ?_⟩, ⟨R₀, hR₀_pos, fun R hR_ge ↦ ?_⟩⟩
  · have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
    have hH_ne : (truncClosedBall R (closure (limitHalfSpace ψ p))).Nonempty :=
      ⟨0, subset_closure (zero_mem_limitHalfSpace ψ p), Metric.mem_closedBall_self hR_pos.le⟩
    have h0_ev : ∀ᶠ j in atTop,
        (truncClosedBall R (closure (scaledLocalDomain D U ψ (p_seq j)))).Nonempty := by
      filter_upwards [htrunc_char R, Metric.tendstoUniformlyOn_iff.mp
        (h.tendstoUniformlyOn_scaledDefiningFun hpD hpt (isCompact_closedBall 0 R)) (1 / 2)
        (by norm_num)] with j ⟨hcl_eq, _, _⟩ hj0
      refine ⟨0, ?_⟩
      rw [hcl_eq]
      have h0 := hj0 0 (Metric.mem_closedBall_self hR_pos.le)
      rw [Real.dist_eq, limitDefiningFun_zero] at h0
      exact ⟨Metric.mem_closedBall_self hR_pos.le, by linarith [abs_lt.mp h0]⟩
    refine ⟨h0_ev.mono fun j hj ↦ ⟨fun _ ↦ hH_ne, fun _ ↦ hj⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    set r : ℝ := min (ε / 2) (1 / (2 * ‖ω‖))
    have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
    have hr_R4 : r ≤ R / 4 := by
      have : 1 / (2 * ‖ω‖) = R₀ / 4 := by dsimp only [R₀]; ring
      linarith [min_le_right (ε / 2) (1 / (2 * ‖ω‖))]
    set s₁ : ℝ := r / (R + 1)
    have hs₁_pos : 0 < s₁ := by positivity
    have hs₁_lt1 : s₁ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set δ : ℝ := min s₁ (min (r / (4 * (R + 1)) * R * ‖ω‖ / 4) (r * ‖ω‖ / 2))
    have hδ_pos : 0 < δ := lt_min hs₁_pos (lt_min (by positivity) (by positivity))
    filter_upwards [htrunc_char R, Metric.tendstoUniformlyOn_iff.mp
      (h.tendstoUniformlyOn_scaledDefiningFun hpD hpt (isCompact_closedBall 0 R)) δ hδ_pos] with
      j ⟨hcl_eq, _, _⟩ hj_unif
    rw [Real.dist_eq, sub_zero, localHausdorffDist_def, abs_of_nonneg Metric.hausdorffDist_nonneg]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ ?_)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    · intro w hw
      rw [hcl_eq] at hw
      obtain ⟨hwR, hψjw⟩ := hw
      by_cases hψw : limitDefiningFun ψ p w ≤ 0
      · exact ⟨w, ⟨(closure_limitHalfSpace ψ p).symm ▸ hψw, hwR⟩, by simp [hr_pos.le]⟩
      · push Not at hψw
        have hd := hj_unif w hwR
        rw [Real.dist_eq] at hd
        have habs : |limitDefiningFun ψ p w| ≤ δ := by
          rw [abs_of_pos hψw]
          linarith [(abs_lt.mp hd).2]
        obtain ⟨z, ⟨hzfr, hzR⟩, hwz⟩ := pull_to_frontier_closedBall hω_ne hR_ge hr_pos
          (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) hwR habs
        exact ⟨z, ⟨frontier_subset_closure hzfr, hzR⟩, hwz⟩
    · intro z ⟨hzcl, hzR⟩
      rw [closure_limitHalfSpace, Set.mem_ofPred_eq] at hzcl
      let w : ℂ := (1 - s₁) • z
      have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [mem_closedBall_zero_iff.mp hzR, norm_nonneg z]
      have hψw : limitDefiningFun ψ p w ≤ -s₁ := by
        rw [limitDefiningFun_eq_fderiv, map_smul, smul_eq_mul]
        rw [limitDefiningFun_eq_fderiv] at hzcl
        nlinarith
      have hd := hj_unif w hwR
      rw [Real.dist_eq] at hd
      have hψjw : scaledDefiningFun ψ (p_seq j) w ≤ 0 := by
        have hδs : δ ≤ s₁ := min_le_left _ _
        linarith [(abs_lt.mp hd).1]
      refine ⟨w, hcl_eq.symm ▸ ⟨hwR, hψjw⟩, ?_⟩
      rw [dist_eq_norm, show z - w = s₁ • z by dsimp only [w]; module, norm_smul,
        Real.norm_of_nonneg hs₁_pos.le]
      calc s₁ * ‖z‖ ≤ r / (R + 1) * (R + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hzR]) hs₁_pos.le
        _ = r := div_mul_cancel₀ r (by positivity)
  · have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
    have hz₀_le_half : ‖z₀‖ ≤ R / 2 := by
      rw [hz₀_norm]
      have : 1 / ‖ω‖ = R₀ / 2 := by dsimp only [R₀]; ring
      linarith
    have hz₀_mem_frH : z₀ ∈ truncClosedBall R (frontier (limitHalfSpace ψ p)) :=
      ⟨(frontier_limitHalfSpace ψ p).symm ▸ hz₀_fr, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hfrH_ne : (truncClosedBall R (frontier (limitHalfSpace ψ p))).Nonempty := ⟨z₀, hz₀_mem_frH⟩
    have hex_zero : ∀ r : ℝ, 0 < r → r ≤ 1 / (2 * ‖ω‖) →
        ∀ᶠ j in atTop, ∀ z ∈ truncClosedBall R (frontier (limitHalfSpace ψ p)),
          ∃ w ∈ truncClosedBall R (frontier (scaledLocalDomain D U ψ (p_seq j))),
            dist z w ≤ r := fun r hr_pos hr_le ↦ by
      have hr_R4 : r ≤ R / 4 := by
        have : 1 / (2 * ‖ω‖) = R₀ / 4 := by dsimp only [R₀]; ring
        linarith
      set s : ℝ := r / (4 * (R + 1))
      have hs_pos : 0 < s := by positivity
      have hs_lt1 : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      set τ : ℝ := min (r / 2) (s * R / 2)
      have hτ_pos : 0 < τ := lt_min (half_pos hr_pos) (by positivity)
      set δ : ℝ := τ * ‖ω‖ / 2
      have hδ_eq : τ * ‖ω‖ = 2 * δ := by dsimp only [δ]; ring
      have hδ_pos : 0 < δ := by positivity
      filter_upwards [htrunc_char R, Metric.tendstoUniformlyOn_iff.mp
        (h.tendstoUniformlyOn_scaledDefiningFun hpD hpt (isCompact_closedBall 0 R)) δ hδ_pos] with
        j ⟨_, hfr_eq, hcont_j⟩ hj_unif z ⟨hzfr, hzR⟩
      rw [frontier_limitHalfSpace, Set.mem_ofPred_eq] at hzfr
      set z' : ℂ := (1 - s) • z + s • z₀
      have hz'_fr : limitDefiningFun ψ p z' = 0 := by
        have hfz : fderiv ℝ ψ p z = 1 := by rw [limitDefiningFun_eq_fderiv] at hzfr; linarith
        have hfz₀ : fderiv ℝ ψ p z₀ = 1 := by rw [limitDefiningFun_eq_fderiv] at hz₀_fr; linarith
        rw [limitDefiningFun_eq_fderiv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hfz, hfz₀]
        ring
      have hz'_norm : ‖z'‖ ≤ R - s * R / 2 := by
        calc ‖z'‖ ≤ ‖(1 - s) • z‖ + ‖s • z₀‖ := norm_add_le _ _
          _ = (1 - s) * ‖z‖ + s * ‖z₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hs_pos.le]
          _ ≤ (1 - s) * R + s * (R / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hzR) (by linarith))
                (mul_le_mul_of_nonneg_left hz₀_le_half hs_pos.le)
          _ = R - s * R / 2 := by ring
      have hseg_R : ∀ t ∈ Set.Icc (-τ) τ, z' + t • ν ∈ Metric.closedBall (0 : ℂ) R := fun t ht ↦ by
        rw [mem_closedBall_zero_iff]
        calc ‖z' + t • ν‖ ≤ ‖z'‖ + ‖t • ν‖ := norm_add_le _ _
          _ = ‖z'‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
          _ ≤ (R - s * R / 2) + s * R / 2 :=
              add_le_add hz'_norm ((abs_le.mpr ht).trans (min_le_right _ _))
          _ = R := by ring
      have hneg_end : scaledDefiningFun ψ (p_seq j) (z' + (-τ) • ν) ≤ 0 := by
        have hd := hj_unif _ (hseg_R (-τ) ⟨le_rfl, by linarith⟩)
        rw [Real.dist_eq, hψ_shift z' (-τ), hz'_fr, zero_add, neg_mul, hδ_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hpos_end : 0 ≤ scaledDefiningFun ψ (p_seq j) (z' + τ • ν) := by
        have hd := hj_unif _ (hseg_R τ ⟨by linarith, le_rfl⟩)
        rw [Real.dist_eq, hψ_shift z' τ, hz'_fr, zero_add, hδ_eq] at hd
        linarith [(abs_lt.mp hd).2]
      obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ)
        (hcont_j.comp (by fun_prop) hseg_R) ⟨hneg_end, hpos_end⟩
      refine ⟨z' + t₀ • ν, hfr_eq.symm ▸ ⟨hseg_R t₀ ht₀_mem, ht₀_zero⟩, ?_⟩
      have hzz' : ‖z - z'‖ ≤ r / 2 := by
        rw [show z - z' = s • (z - z₀) by dsimp only [z']; module, norm_smul,
          Real.norm_of_nonneg hs_pos.le]
        have hsum : ‖z - z₀‖ ≤ 2 * (R + 1) := by
          linarith [norm_sub_le z z₀, mem_closedBall_zero_iff.mp hzR]
        calc s * ‖z - z₀‖ ≤ r / (4 * (R + 1)) * (2 * (R + 1)) :=
              mul_le_mul_of_nonneg_left hsum hs_pos.le
          _ = r / 2 := by field_simp [(by positivity : R + 1 ≠ 0)]; ring
      rw [dist_eq_norm, show z - (z' + t₀ • ν) = (z - z') - t₀ • ν by module]
      calc ‖(z - z') - t₀ • ν‖ ≤ ‖z - z'‖ + ‖t₀ • ν‖ := norm_sub_le _ _
        _ = ‖z - z'‖ + |t₀| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
        _ ≤ r / 2 + r / 2 := add_le_add hzz' ((abs_le.mpr ht₀_mem).trans (min_le_left _ _))
        _ = r := add_halves r
    have hfr_ev_ne : ∀ᶠ j in atTop,
        (truncClosedBall R (frontier (scaledLocalDomain D U ψ (p_seq j)))).Nonempty := by
      filter_upwards [hex_zero (1 / (2 * ‖ω‖)) (by positivity) le_rfl] with j hj
      obtain ⟨w, hw, _⟩ := hj z₀ hz₀_mem_frH; exact ⟨w, hw⟩
    refine ⟨hfr_ev_ne.mono fun j hj ↦ ⟨fun _ ↦ hfrH_ne, fun _ ↦ hj⟩,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    set r : ℝ := min (ε / 2) (1 / (2 * ‖ω‖))
    have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
    set δ₂ : ℝ := min (r / (4 * (R + 1)) * R * ‖ω‖ / 4) (r * ‖ω‖ / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
    filter_upwards [htrunc_char R, Metric.tendstoUniformlyOn_iff.mp
      (h.tendstoUniformlyOn_scaledDefiningFun hpD hpt (isCompact_closedBall 0 R)) δ₂ hδ₂_pos,
      hex_zero r hr_pos (min_le_right _ _)] with j ⟨_, hfr_eq, _⟩ hj_unif₂ hj_ex
    rw [Real.dist_eq, sub_zero, localHausdorffDist_def, abs_of_nonneg Metric.hausdorffDist_nonneg]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ hj_ex)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    intro w hw
    rw [hfr_eq] at hw
    obtain ⟨hwR, hψjw⟩ := hw
    have hd := hj_unif₂ w hwR
    rw [Real.dist_eq, hψjw, sub_zero] at hd
    exact pull_to_frontier_closedBall hω_ne hR_ge hr_pos (min_le_right _ _)
      (min_le_left _ _) (min_le_right _ _) hwR hd.le

/-- **Local Hausdorff convergence of scaled global domains `D_j = T_j(D)` to
`limitHalfSpace ψ p`.** -/
theorem IsLocalC2DefiningFunction.tendstoOpenLocalHausdorff_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoOpenLocalHausdorff (fun j ↦ scaledDomain D ψ (p_seq j)) (limitHalfSpace ψ p) := by
  have hloc := h.tendstoOpenLocalHausdorff_scaledLocalDomain hpD hpt
  have hev_trunc : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop,
      truncClosedBall R (closure (scaledDomain D ψ (p_seq j))) =
        truncClosedBall R (closure (scaledLocalDomain D U ψ (p_seq j))) ∧
      truncClosedBall R (frontier (scaledDomain D ψ (p_seq j))) =
        truncClosedBall R (frontier (scaledLocalDomain D U ψ (p_seq j))) := fun R _ ↦ by
    filter_upwards [h.eventually_mem_inter_and_neg hpD hpt,
      h.eventually_subset_image_scalingMap hpD hpt (isCompact_closedBall 0 (R + 1))] with
      j ⟨_, hψj⟩ hcov
    have hB_eq : Metric.ball (0 : ℂ) (R + 1) ∩ scaledDomain D ψ (p_seq j) =
        Metric.ball (0 : ℂ) (R + 1) ∩ scaledLocalDomain D U ψ (p_seq j) := by
      ext z
      simp only [Set.mem_inter_iff, scaledDomain_def, scaledLocalDomain_def, Set.mem_image]
      refine ⟨fun ⟨hzB, u, huD, hzu⟩ ↦ ⟨hzB, u, ⟨?_, huD⟩, hzu⟩,
        fun ⟨hzB, u, ⟨_, huD⟩, hzu⟩ ↦ ⟨hzB, u, huD, hzu⟩⟩
      obtain ⟨v, hvU, hvz⟩ := hcov (Metric.ball_subset_closedBall hzB)
      have huv : u = v := by
        rw [← scalingMapInv_scalingMap hψj.ne u, hzu, ← hvz, scalingMapInv_scalingMap hψj.ne v]
      rwa [huv]
    obtain ⟨hcl_B, hfr_B⟩ := open_inter_closure_and_frontier_eq Metric.isOpen_ball hB_eq
    have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (R + 1) :=
      Metric.closedBall_subset_ball (by linarith)
    refine ⟨?_, ?_⟩ <;> ext z <;> simp only [mem_truncClosedBall_iff]
    · exact ⟨fun ⟨hzcl, hzR⟩ ↦ ⟨((Set.ext_iff.mp hcl_B z).mp ⟨hsub hzR, hzcl⟩).2, hzR⟩,
        fun ⟨hzcl, hzR⟩ ↦ ⟨((Set.ext_iff.mp hcl_B z).mpr ⟨hsub hzR, hzcl⟩).2, hzR⟩⟩
    · exact ⟨fun ⟨hzfr, hzR⟩ ↦ ⟨((Set.ext_iff.mp hfr_B z).mp ⟨hsub hzR, hzfr⟩).2, hzR⟩,
        fun ⟨hzfr, hzR⟩ ↦ ⟨((Set.ext_iff.mp hfr_B z).mpr ⟨hsub hzR, hzfr⟩).2, hzR⟩⟩
  obtain ⟨⟨R₁, hR₁, hcl⟩, ⟨R₂, hR₂, hfr⟩⟩ := hloc
  refine ⟨⟨R₁, hR₁, fun R hR ↦ ?_⟩, ⟨R₂, hR₂, fun R hR ↦ ?_⟩⟩
  · obtain ⟨hne, hdist⟩ := hcl R hR
    have heq := hev_trunc R (lt_of_lt_of_le hR₁ hR)
    refine ⟨by filter_upwards [hne, heq] with j hj ⟨hjcl, _⟩; rwa [hjcl], hdist.congr' ?_⟩
    filter_upwards [heq] with j ⟨hjcl, _⟩
    simp [localHausdorffDist, hjcl]
  · obtain ⟨hne, hdist⟩ := hfr R hR
    have heq := hev_trunc R (lt_of_lt_of_le hR₂ hR)
    refine ⟨by filter_upwards [hne, heq] with j hj ⟨_, hjfr⟩; rwa [hjfr], hdist.congr' ?_⟩
    filter_upwards [heq] with j ⟨_, hjfr⟩
    simp [localHausdorffDist, hjfr]


end Papers.arxiv_2011_15022
