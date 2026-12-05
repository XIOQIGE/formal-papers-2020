module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10022.Case1Derivative

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Switch Point Algorithm Case 2: Generalized Costates, Switch Derivatives, and State-Only Reduction

Generalized State Regularity and its reduction to Case 1 State Regularity on the coupled
state-costate space `E × (E →L[ℝ] ℝ)`, equivalence, global existence, and uniqueness of the Case 2
generalized costate `(y₁, y₂)` (`\label{case2-x}`, `\label{case2-p}`), Case 2 switch-point
objective derivatives (`\label{case2d}`), and state-only reduction to Case 1 (`\label{nop}`) for
`arXiv:2011.10022` (Section 3) under standard Lean axioms.

## Main declarations

* `HasGeneralizedStateRegularity`, `hasGeneralizedStateRegularity_of_contDiff`,
  `HasGeneralizedStateRegularity.hasStateRegularity`.
* `isCase2GenCostateSol_iff_isCase1CostateSol`, `exists_case2GenCostateSol`.
* `case2StateTrajectory`, `case2CostateTrajectory`, `isCase2CoupledSol_case2Trajectory`,
  `hasDerivAt_cost_case2_perturbSwitch_of_family`, `hasDerivAt_cost_case2_perturbSwitch`,
  `generalizedHamiltonian_eq_of_isLocalMin_perturbSwitch`.
* `neg_fderiv_generalizedHamiltonian_costate_stateOnly`,
  `eq_zero_of_isCase2GenCostateSol_stateOnly_of_continuousOn`,
  `eq_zero_of_isCase2GenCostateSol_stateOnly`,
  `isCase1CostateSol_of_isCase2GenCostateSol_stateOnly`,
  `generalizedHamiltonian_sub_eq_switchedHamiltonian_sub_stateOnly`.
* `witness_not_hasGeneralizedStateRegularity`, `witness_not_isCase2GenCostateSol`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 3 (`\label{dscase2}`,
  `\label{coupled}`, Generalized State Regularity lines 1026–1044, `\label{case2-x}`,
  `\label{case2-p}`, `\label{case2d}`, Remark 3.1 `\label{nop}`, lines 961–1104).

## Formalization notes

Line 1036 writes `\m{x}(t)` for the generalized state `(\m{x}(t), \m{p}(t))` and line 1044
writes `[s_j^-, s_j^+]` for `[s_j^-, s_{j+1}^+]` matching `\C{T}_j` on line 1035;
`IsExtendedTubeBounds` indexes the `k + 1` extended subinterval endpoints directly as
`s_minus, s_plus : Fin (k + 1) → ℝ`.
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Generalized State Regularity and reduction to coupled Case 1 State Regularity -/

section GeneralizedStateRegularity

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Generalized State Regularity property:** `C¹` regularity and uniform Lipschitz
`(x, p)`-derivatives of `(f_j, f_{jx})` on extended tubes around `(x(t), p(t))`. -/
def HasGeneralizedStateRegularity (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  ∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
    0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
    (∀ j : Fin (k + 1), ∀ q ∈ stateTube (fun t ↦ (x t, p t)) ρ (s_minus j) (s_plus j),
      ContDiffAt ℝ 1
        (fun z : (E × (E →L[ℝ] ℝ)) × ℝ ↦ (f j z.1.1 z.1.2 z.2, f_x j z.1.1 z.1.2 z.2)) q) ∧
    (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal L)
        (fun χ : E × (E →L[ℝ] ℝ) ↦
          fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) ↦ (f j z.1 z.2 t, f_x j z.1 z.2 t)) χ)
        (Metric.closedBall (x t, p t) ρ))

/-- Definitional unfolding of `HasGeneralizedStateRegularity`. -/
theorem hasGeneralizedStateRegularity_def (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) :
    HasGeneralizedStateRegularity s f f_x x p =
      (∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
        0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
        (∀ j : Fin (k + 1), ∀ q ∈ stateTube (fun t ↦ (x t, p t)) ρ (s_minus j) (s_plus j),
          ContDiffAt ℝ 1
            (fun z : (E × (E →L[ℝ] ℝ)) × ℝ ↦ (f j z.1.1 z.1.2 z.2, f_x j z.1.1 z.1.2 z.2)) q) ∧
        (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
          LipschitzOnWith (Real.toNNReal L)
            (fun χ : E × (E →L[ℝ] ℝ) ↦
              fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) ↦ (f j z.1 z.2 t, f_x j z.1 z.2 t)) χ)
            (Metric.closedBall (x t, p t) ρ))) := by rfl

@[simp, grind =] theorem hasGeneralizedStateRegularity_iff {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)} :
    HasGeneralizedStateRegularity s f f_x x p ↔
      ∃ (ρ L : ℝ) (s_minus s_plus : Fin (k + 1) → ℝ),
        0 < ρ ∧ 0 ≤ L ∧ IsExtendedTubeBounds s s_minus s_plus ∧
        (∀ j : Fin (k + 1), ∀ q ∈ stateTube (fun t ↦ (x t, p t)) ρ (s_minus j) (s_plus j),
          ContDiffAt ℝ 1
            (fun z : (E × (E →L[ℝ] ℝ)) × ℝ ↦ (f j z.1.1 z.1.2 z.2, f_x j z.1.1 z.1.2 z.2)) q) ∧
        (∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
          LipschitzOnWith (Real.toNNReal L)
            (fun χ : E × (E →L[ℝ] ℝ) ↦
              fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) ↦ (f j z.1 z.2 t, f_x j z.1 z.2 t)) χ)
            (Metric.closedBall (x t, p t) ρ)) := Iff.rfl

/-- Constructor for `HasGeneralizedStateRegularity` from bounds on the global `[0, T]` tube. -/
theorem hasGeneralizedStateRegularity_of_contDiff {T ρ L : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcd : ∀ j : Fin (k + 1), ∀ q ∈ stateTube (fun t ↦ (x t, p t)) ρ 0 T,
      ContDiffAt ℝ 1
        (fun z : (E × (E →L[ℝ] ℝ)) × ℝ ↦ (f j z.1.1 z.1.2 z.2, f_x j z.1.1 z.1.2 z.2)) q)
    (hlip : ∀ j : Fin (k + 1), ∀ t ∈ Icc 0 T,
      LipschitzOnWith (Real.toNNReal L)
        (fun χ : E × (E →L[ℝ] ℝ) ↦
          fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) ↦ (f j z.1 z.2 t, f_x j z.1 z.2 t)) χ)
        (Metric.closedBall (x t, p t) ρ)) :
    HasGeneralizedStateRegularity s f f_x x p := by
  obtain ⟨s_minus, s_plus, hb⟩ := exists_isExtendedTubeBounds hs
  exact ⟨ρ, L, s_minus, s_plus, hρ, hL, hb,
    fun j q hq ↦ hcd j q (stateTube_mono (hb.Icc_subset hs j) le_rfl hq),
    fun j t ht ↦ hlip j t (hb.Icc_subset hs j ht)⟩

private lemma partial_fderiv_eq_comp_inl_gen {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → ℝ → Y} {χ : X} {t : ℝ}
    (hd : DifferentiableAt ℝ (fun q : X × ℝ ↦ g q.1 q.2) (χ, t)) :
    fderiv ℝ (fun z ↦ g z t) χ =
      (fderiv ℝ (fun q : X × ℝ ↦ g q.1 q.2) (χ, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
  change fderiv ℝ ((fun q : X × ℝ ↦ g q.1 q.2) ∘ fun z : X ↦ (z, t)) χ = _
  exact (hd.hasFDerivAt.comp χ ((hasFDerivAt_id χ).prodMk (hasFDerivAt_const t χ))).fderiv

private lemma continuousOn_fderiv_along_curve_gen {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b ρ : ℝ} {g : X → ℝ → Y} {x : ℝ → X} (hρ : 0 < ρ) (hx : ContinuousOn x (Icc a b))
    (hcd : ∀ q ∈ stateTube x ρ a b, ContDiffAt ℝ 1 (fun z : X × ℝ ↦ g z.1 z.2) q) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun z ↦ g z t) (x t)) (Icc a b) := by
  let L_inl : (X × ℝ →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X (X × ℝ) Y).flip (ContinuousLinearMap.inl ℝ X ℝ)
  have hfd_c : ContinuousOn (fderiv ℝ fun z : X × ℝ ↦ g z.1 z.2) ((fun t ↦ (x t, t)) '' Icc a b) :=
    fun _ ⟨t, ht, hq⟩ ↦ hq ▸ ((hcd (x t, t) (mem_stateTube_iff.mpr
      ⟨ht, Metric.mem_closedBall_self hρ.le⟩)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact (L_inl.continuous.comp_continuousOn (hfd_c.comp (hx.prodMk continuousOn_id)
    (mapsTo_image _ _))).congr fun t ht ↦ partial_fderiv_eq_comp_inl_gen
      ((hcd (x t, t) (mem_stateTube_iff.mpr
        ⟨ht, Metric.mem_closedBall_self hρ.le⟩)).differentiableAt one_ne_zero)

/-- **Generalized State Regularity implies `HasStateRegularity` for `case2CoupledField`:**
along any coupled solution `(x, p)` of `(3.1)`, `HasGeneralizedStateRegularity` upgrades to
`HasStateRegularity` for the coupled vector field `(f_j(x, p, t), -p ∘ f_{jx}(x, p, t))`. -/
theorem HasGeneralizedStateRegularity.hasStateRegularity {T : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hreg : HasGeneralizedStateRegularity s f f_x x p)
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p) :
    HasStateRegularity s (case2CoupledField f f_x) (fun t ↦ (x t, p t)) := by
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ :=
    hasGeneralizedStateRegularity_iff.mp hreg
  let xp : ℝ → E × (E →L[ℝ] ℝ) := fun t ↦ (x t, p t)
  let G : Fin (k + 1) → (E × (E →L[ℝ] ℝ)) → ℝ → E × (E →L[ℝ] E) :=
    fun j z t ↦ (f j z.1 z.2 t, f_x j z.1 z.2 t)
  have hxp_c : ContinuousOn xp (Icc 0 T) :=
    (isCase2CoupledSol_iff.mp hsol).continuousOn hs.isOrderedPartition
  obtain ⟨M_p0, hMp0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_snd.comp_continuousOn hxp_c)
  let M_p : ℝ := max M_p0 0
  have hMp_nn : 0 ≤ M_p := le_max_right _ _
  have hMp : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ M_p := fun t ht ↦ (hMp0 t ht).trans (le_max_left _ _)
  have hG_diff : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j), ∀ χ ∈ Metric.closedBall (xp t) ρ,
      DifferentiableAt ℝ (fun z ↦ G j z t) χ := fun j t ht χ hχ ↦ by
    change DifferentiableAt ℝ ((fun q : (E × (E →L[ℝ] ℝ)) × ℝ ↦ G j q.1 q.2) ∘ fun z ↦ (z, t)) χ
    exact ((hcd j (χ, t) (mem_stateTube_iff.mpr ⟨ht, hχ⟩)).differentiableAt one_ne_zero).comp χ
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hfd_j : ∀ j, ∃ a ≥ 0, ∀ t ∈ Icc (s_minus j) (s_plus j),
      ‖fderiv ℝ (fun z ↦ G j z t) (xp t)‖ ≤ a := fun j ↦ by
    obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_fderiv_along_curve_gen (g := G j) (x := xp) hρ
        (hxp_c.mono (hb.Icc_subset hs j)) (hcd j))
    exact ⟨max a 0, le_max_right _ _, fun t ht ↦ (ha t ht).trans (le_max_left _ _)⟩
  let a_max : ℝ := ∑ j : Fin (k + 1), Classical.choose (hfd_j j)
  have ha0 : 0 ≤ a_max := Finset.sum_nonneg fun j _ ↦ (Classical.choose_spec (hfd_j j)).1
  let K_G : ℝ := a_max + L * ρ
  have hKG_nn : 0 ≤ K_G := add_nonneg ha0 (mul_nonneg hL hρ.le)
  have hDG_le : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j), ∀ χ ∈ Metric.closedBall (xp t) ρ,
      ‖fderiv ℝ (fun z ↦ G j z t) χ‖ ≤ K_G := fun j t ht χ hχ ↦ by
    have ha_le := Finset.single_le_sum (fun r _ ↦ (Classical.choose_spec (hfd_j r)).1)
      (Finset.mem_univ j)
    have hld := (hlip j t ht).dist_le_mul χ hχ (xp t) (Metric.mem_closedBall_self hρ.le)
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hld
    rw [Metric.mem_closedBall, dist_eq_norm] at hχ
    exact (norm_le_norm_add_norm_sub' _ (fderiv ℝ (fun z ↦ G j z t) (xp t))).trans
      (add_le_add (((Classical.choose_spec (hfd_j j)).2 t ht).trans ha_le)
        (hld.trans (mul_le_mul_of_nonneg_left hχ hL)))
  have hG_lip : ∀ j, ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal K_G) (fun χ ↦ G j χ t) (Metric.closedBall (xp t) ρ) :=
    fun j t ht ↦ (convex_closedBall (xp t) ρ).lipschitzOnWith_of_nnNorm_fderiv_le
      (hG_diff j t ht) fun χ hχ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K_G hKG_nn]
        exact hDG_le j t ht χ hχ
  let B : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ E E ℝ
  let π₂ : E × (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  let L_out : ℝ := L + 2 * K_G + (M_p + ρ) * L
  have hL_out_nn : 0 ≤ L_out := by positivity
  rw [hasStateRegularity_iff]
  refine ⟨ρ, L_out, s_minus, s_plus, hρ, hL_out_nn, hb, fun j q hq ↦ ?_, fun j t ht ↦ ?_⟩
  · have hcd_G := hcd j q hq
    have h1 : ContDiffAt ℝ 1 (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦ f j r.1.1 r.1.2 r.2) q :=
      contDiff_fst.contDiffAt.comp q hcd_G
    have h2 : ContDiffAt ℝ 1 (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦ f_x j r.1.1 r.1.2 r.2) q :=
      contDiff_snd.contDiffAt.comp q hcd_G
    have hq2 : ContDiffAt ℝ 1 (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦ B r.1.2) q :=
      ((B.comp π₂).comp (ContinuousLinearMap.fst ℝ (E × (E →L[ℝ] ℝ)) ℝ)).contDiff.contDiffAt
    have hfn : (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦ case2CoupledField f f_x j r.1 r.2) =
        fun r ↦ (f j r.1.1 r.1.2 r.2, -(B r.1.2) (f_x j r.1.1 r.1.2 r.2)) := by
      ext r <;> simp [B, case2CoupledField_apply]
    rw [hfn]; exact h1.prodMk (hq2.clm_apply h2).neg
  · refine LipschitzOnWith.of_dist_le_mul fun χ₁ hχ₁ χ₂ hχ₂ ↦ ?_
    rw [Real.coe_toNNReal L_out hL_out_nn, dist_eq_norm, dist_eq_norm]
    let fstW := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
    let sndW := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
    have hfd_eq : ∀ χ ∈ Metric.closedBall (xp t) ρ,
        fderiv ℝ (fun z ↦ case2CoupledField f f_x j z t) χ =
          (fstW.comp (fderiv ℝ (fun z ↦ G j z t) χ)).prod
            (-((B χ.2).comp (sndW.comp (fderiv ℝ (fun z ↦ G j z t) χ)) +
              (B.comp π₂).flip (f_x j χ.1 χ.2 t))) := fun χ hχ ↦ by
      have hdG := (hG_diff j t ht χ hχ).hasFDerivAt
      have hdf : HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) ↦ f j z.1 z.2 t)
          (fstW.comp (fderiv ℝ (fun z ↦ G j z t) χ)) χ := fstW.hasFDerivAt.comp χ hdG
      have hdfx : HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) ↦ f_x j z.1 z.2 t)
          (sndW.comp (fderiv ℝ (fun z ↦ G j z t) χ)) χ := sndW.hasFDerivAt.comp χ hdG
      have hcomp := (((B.comp π₂).hasFDerivAt).clm_apply hdfx).neg
      have hfn : (fun z : E × (E →L[ℝ] ℝ) ↦ case2CoupledField f f_x j z t) =
          fun z ↦ (f j z.1 z.2 t,
            (-fun y : E × (E →L[ℝ] ℝ) ↦ ((B.comp π₂) y) (f_x j y.1 y.2 t)) z) := by
        ext z <;> simp [B, π₂, case2CoupledField_apply]
      have hd_prod := (hdf.prodMk hcomp).fderiv
      rw [hfn]; exact hd_prod
    rw [hfd_eq χ₁ hχ₁, hfd_eq χ₂ hχ₂]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hL_out_nn (norm_nonneg _)) fun δ ↦ ?_
    have hDG_lip := (hlip j t ht).dist_le_mul χ₁ hχ₁ χ₂ hχ₂
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hDG_lip
    have hG_dist := (hG_lip j t ht).dist_le_mul χ₁ hχ₁ χ₂ hχ₂
    rw [Real.coe_toNNReal K_G hKG_nn, dist_eq_norm, dist_eq_norm] at hG_dist
    have hχ₂_p : ‖χ₂.2‖ ≤ M_p + ρ := by
      have h0 : ‖χ₂ - xp t‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hχ₂
      have h1 : ‖χ₂.2 - p t‖ ≤ ρ := (norm_snd_le (χ₂ - xp t)).trans h0
      exact (norm_le_norm_add_norm_sub' χ₂.2 (p t)).trans
        (add_le_add (hMp t (hb.Icc_subset hs j ht)) h1)
    rw [sub_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.prod_apply, Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
    constructor
    · have hb1 : ‖((fderiv ℝ (fun z ↦ G j z t) χ₁ - fderiv ℝ (fun z ↦ G j z t) χ₂) δ).1‖ ≤
          L * ‖χ₁ - χ₂‖ * ‖δ‖ :=
        (norm_fst_le _).trans (((fderiv ℝ (fun z ↦ G j z t) χ₁ -
          fderiv ℝ (fun z ↦ G j z t) χ₂).le_opNorm δ).trans
          (mul_le_mul_of_nonneg_right hDG_lip (norm_nonneg δ)))
      have hextra : 0 ≤ (2 * K_G + (M_p + ρ) * L) * ‖χ₁ - χ₂‖ * ‖δ‖ := by positivity
      have hb1' : ‖(fstW.comp (fderiv ℝ (fun z ↦ G j z t) χ₁)) δ -
          (fstW.comp (fderiv ℝ (fun z ↦ G j z t) χ₂)) δ‖ ≤ L * ‖χ₁ - χ₂‖ * ‖δ‖ := by
        simpa [fstW] using hb1
      exact hb1'.trans (by dsimp [L_out]; linarith)
    · have hrew : (-((B χ₁.2).comp (sndW.comp (fderiv ℝ (fun z ↦ G j z t) χ₁)) +
            (B.comp π₂).flip (f_x j χ₁.1 χ₁.2 t))) δ -
          (-((B χ₂.2).comp (sndW.comp (fderiv ℝ (fun z ↦ G j z t) χ₂)) +
            (B.comp π₂).flip (f_x j χ₂.1 χ₂.2 t))) δ =
          -((χ₁.2 - χ₂.2).comp ((fderiv ℝ (fun z ↦ G j z t) χ₁ δ).2) +
            χ₂.2.comp (((fderiv ℝ (fun z ↦ G j z t) χ₁ - fderiv ℝ (fun z ↦ G j z t) χ₂) δ).2) +
            δ.2.comp (f_x j χ₁.1 χ₁.2 t - f_x j χ₂.1 χ₂.2 t)) := by
        ext v; simp [B, π₂, sndW, sub_eq_add_neg]; ring
      rw [hrew, norm_neg]
      have ht1 : ‖(χ₁.2 - χ₂.2).comp ((fderiv ℝ (fun z ↦ G j z t) χ₁ δ).2)‖ ≤
          K_G * ‖χ₁ - χ₂‖ * ‖δ‖ := by
        have hd1 : ‖(fderiv ℝ (fun z ↦ G j z t) χ₁ δ).2‖ ≤ K_G * ‖δ‖ :=
          (norm_snd_le _).trans (((fderiv ℝ (fun z ↦ G j z t) χ₁).le_opNorm δ).trans
            (mul_le_mul_of_nonneg_right (hDG_le j t ht χ₁ hχ₁) (norm_nonneg δ)))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (norm_snd_le (χ₁ - χ₂)) hd1 (norm_nonneg _) (norm_nonneg _)).trans_eq
            (by ring))
      have ht2 : ‖χ₂.2.comp
          (((fderiv ℝ (fun z ↦ G j z t) χ₁ - fderiv ℝ (fun z ↦ G j z t) χ₂) δ).2)‖ ≤
          (M_p + ρ) * L * ‖χ₁ - χ₂‖ * ‖δ‖ := by
        have hd2 : ‖((fderiv ℝ (fun z ↦ G j z t) χ₁ - fderiv ℝ (fun z ↦ G j z t) χ₂) δ).2‖ ≤
            L * ‖χ₁ - χ₂‖ * ‖δ‖ :=
          (norm_snd_le _).trans (((fderiv ℝ (fun z ↦ G j z t) χ₁ -
            fderiv ℝ (fun z ↦ G j z t) χ₂).le_opNorm δ).trans
            (mul_le_mul_of_nonneg_right hDG_lip (norm_nonneg δ)))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hχ₂_p hd2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have ht3 : ‖δ.2.comp (f_x j χ₁.1 χ₁.2 t - f_x j χ₂.1 χ₂.2 t)‖ ≤
          K_G * ‖χ₁ - χ₂‖ * ‖δ‖ := by
        have hfx_le : ‖f_x j χ₁.1 χ₁.2 t - f_x j χ₂.1 χ₂.2 t‖ ≤ K_G * ‖χ₁ - χ₂‖ :=
          (norm_snd_le (G j χ₁ t - G j χ₂ t)).trans hG_dist
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (norm_snd_le δ) hfx_le (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
      let e1 := (χ₁.2 - χ₂.2).comp ((fderiv ℝ (fun z ↦ G j z t) χ₁ δ).2)
      let e2 := χ₂.2.comp (((fderiv ℝ (fun z ↦ G j z t) χ₁ - fderiv ℝ (fun z ↦ G j z t) χ₂) δ).2)
      let e3 := δ.2.comp (f_x j χ₁.1 χ₁.2 t - f_x j χ₂.1 χ₂.2 t)
      have htri := (norm_add_le (e1 + e2) e3).trans (add_le_add (norm_add_le e1 e2) le_rfl)
      have hextra : 0 ≤ L * ‖χ₁ - χ₂‖ * ‖δ‖ := by positivity
      exact htri.trans (by dsimp [e1, e2, e3, L_out] at ht1 ht2 ht3 ⊢; linarith)

end GeneralizedStateRegularity

/-! ### Generalized costate equivalence, global existence, and uniqueness -/

section GeneralizedCostate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def embedCoprod₁ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F →L[ℝ] ℝ) →L[ℝ] (F × (F →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (F × (F →L[ℝ] ℝ)) F ℝ).flip
    (ContinuousLinearMap.fst ℝ F (F →L[ℝ] ℝ))

private noncomputable def embedCoprod₂ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ((F →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (F × (F →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (F × (F →L[ℝ] ℝ)) (F →L[ℝ] ℝ) ℝ).flip
    (ContinuousLinearMap.snd ℝ F (F →L[ℝ] ℝ))

private lemma embedCoprod_add_eq (u₁ : E →L[ℝ] ℝ) (u₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    embedCoprod₁ E u₁ + embedCoprod₂ E u₂ = u₁.coprod u₂ := by
  apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp [embedCoprod₁, embedCoprod₂]

private lemma coprod_comp_inl (u₁ : E →L[ℝ] ℝ) (u₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    (u₁.coprod u₂).comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)) = u₁ := by
  ext v; simp

private lemma coprod_comp_inr (u₁ : E →L[ℝ] ℝ) (u₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    (u₁.coprod u₂).comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)) = u₂ := by
  ext w; simp

private lemma comp_inl_coprod_comp_inr (L : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    (L.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ))).coprod
      (L.comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ))) = L := by
  apply ContinuousLinearMap.ext; rintro ⟨v, w⟩
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma coprod_eq_coprod_iff {u₁ v₁ : E →L[ℝ] ℝ} {u₂ v₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} :
    u₁.coprod u₂ = v₁.coprod v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (·.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ))) h,
    by simpa using congrArg (·.comp (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ))) h⟩,
   fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- **Equivalence between the Case 2 generalized costate ODE `(3.2)`–`(3.3)` and the Case 1 dual
costate ODE on the coupled state space `E × (E →L[ℝ] ℝ)`.** -/
theorem isCase2GenCostateSol_iff_isCase1CostateSol {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    {C : E → ℝ} {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s f f_x x p) (hC : DifferentiableAt ℝ C (x T)) :
    IsCase2GenCostateSol s C f f_x x p y₁ y₂ ↔
      IsCase1CostateSol s (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (case2CoupledField f f_x)
        (fun t ↦ (x t, p t)) (fun t ↦ (y₁ t).coprod (y₂ t)) := by
  let inl := ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)
  let inr := ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)
  let proj₁ : (E × (E →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × (E →L[ℝ] ℝ)) ℝ).flip inl
  let proj₂ : (E × (E →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] ℝ) (E × (E →L[ℝ] ℝ)) ℝ).flip inr
  have hfn_coprod : (fun t ↦ embedCoprod₁ E (y₁ t) + embedCoprod₂ E (y₂ t)) =
      fun t ↦ (y₁ t).coprod (y₂ t) := funext fun t ↦ embedCoprod_add_eq (y₁ t) (y₂ t)
  have hfn_proj₁ : (proj₁ ∘ fun t ↦ (y₁ t).coprod (y₂ t)) = y₁ :=
    funext fun t ↦ coprod_comp_inl (y₁ t) (y₂ t)
  have hfn_proj₂ : (proj₂ ∘ fun t ↦ (y₁ t).coprod (y₂ t)) = y₂ :=
    funext fun t ↦ coprod_comp_inr (y₁ t) (y₂ t)
  have hac_iff :
      (AbsolutelyContinuousOnInterval y₁ 0 T ∧ AbsolutelyContinuousOnInterval y₂ 0 T) ↔
        AbsolutelyContinuousOnInterval (fun t ↦ (y₁ t).coprod (y₂ t)) 0 T := by
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · rw [← hfn_coprod]
      exact ((embedCoprod₁ E).lipschitzWith.comp_absolutelyContinuousOnInterval h₁).add
        ((embedCoprod₂ E).lipschitzWith.comp_absolutelyContinuousOnInterval h₂)
    · rw [← hfn_proj₁]; exact proj₁.lipschitzWith.comp_absolutelyContinuousOnInterval h
    · rw [← hfn_proj₂]; exact proj₂.lipschitzWith.comp_absolutelyContinuousOnInterval h
  have hterm_C : fderiv ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (x T, p T) =
      (fderiv ℝ C (x T)).coprod 0 := by
    have hf : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1)
        ((fderiv ℝ C (x T)).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))) (x T, p T) :=
      hC.hasFDerivAt.comp (x T, p T) (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt
    rw [hf.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp
  obtain ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd_F, _⟩ :=
    hasStateRegularity_iff.mp (hreg.hasStateRegularity hs hsol)
  rw [isCase2GenCostateSol_iff, isCase1CostateSol_iff, isSwitchedDualCostateSol_iff,
    hs.zero_eq, hs.last_eq, ← and_assoc, hac_iff, hterm_C, coprod_eq_coprod_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ eventually_congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  have ht_ext : t ∈ Icc (s_minus j) (s_plus j) := hb.subinterval_subset j ht
  have hd_F : DifferentiableAt ℝ (fun q ↦ case2CoupledField f f_x j q t) (x t, p t) := by
    change DifferentiableAt ℝ
      ((fun q : (E × (E →L[ℝ] ℝ)) × ℝ ↦ case2CoupledField f f_x j q.1 q.2) ∘ fun q ↦ (q, t))
      (x t, p t)
    exact ((hcd_F j ((x t, p t), t) (mem_stateTube_iff.mpr
      ⟨ht_ext, Metric.mem_closedBall_self hρ.le⟩)).differentiableAt one_ne_zero).comp (x t, p t)
      (differentiableAt_id.prodMk (differentiableAt_const t))
  let yt := (y₁ t).coprod (y₂ t)
  have hd_H : HasFDerivAt (fun q : E × (E →L[ℝ] ℝ) ↦
      generalizedHamiltonian f f_x j q.1 q.2 (y₁ t) (y₂ t) t)
      (yt.comp (case1Linearization (case2CoupledField f f_x) (fun r ↦ (x r, p r)) j t))
      (x t, p t) := by
    have heq : (fun q : E × (E →L[ℝ] ℝ) ↦
        generalizedHamiltonian f f_x j q.1 q.2 (y₁ t) (y₂ t) t) =
        yt ∘ fun q ↦ case2CoupledField f f_x j q t := by
      ext ⟨z, q⟩; simp [yt, sub_eq_add_neg]
    rw [heq, case1Linearization_apply]
    exact yt.hasFDerivAt.comp (x t, p t) hd_F.hasFDerivAt
  have hd_Hx : fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p t) (y₁ t) (y₂ t) t) (x t) =
      (yt.comp (case1Linearization (case2CoupledField f f_x) (fun r ↦ (x r, p r)) j t)).comp
        inl := by
    change fderiv ℝ ((fun q : E × (E →L[ℝ] ℝ) ↦
      generalizedHamiltonian f f_x j q.1 q.2 (y₁ t) (y₂ t) t) ∘ fun z ↦ (z, p t)) (x t) = _
    exact (hd_H.comp (x t) ((hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const (p t) (x t)))).fderiv
  have hd_Hp : fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x t) q (y₁ t) (y₂ t) t) (p t) =
      (yt.comp (case1Linearization (case2CoupledField f f_x) (fun r ↦ (x r, p r)) j t)).comp
        inr := by
    change fderiv ℝ ((fun q : E × (E →L[ℝ] ℝ) ↦
      generalizedHamiltonian f f_x j q.1 q.2 (y₁ t) (y₂ t) t) ∘ fun q ↦ (x t, q)) (p t) = _
    exact (hd_H.comp (p t) ((hasFDerivAt_const (x t) (p t)).prodMk (hasFDerivAt_id (p t)))).fderiv
  rw [hd_Hx, hd_Hp]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have hc := ((embedCoprod₁ E).hasFDerivAt.comp_hasDerivAt t h₁).add
      ((embedCoprod₂ E).hasFDerivAt.comp_hasDerivAt t h₂)
    have hval : embedCoprod₁ E
          (-((yt.comp (case1Linearization (case2CoupledField f f_x)
            (fun r ↦ (x r, p r)) j t)).comp inl)) +
        embedCoprod₂ E
          (-((yt.comp (case1Linearization (case2CoupledField f f_x)
            (fun r ↦ (x r, p r)) j t)).comp inr)) =
        -(yt.comp (case1Linearization (case2CoupledField f f_x) (fun r ↦ (x r, p r)) j t)) := by
      apply ContinuousLinearMap.ext; rintro ⟨v, w⟩
      dsimp [embedCoprod₁, embedCoprod₂, inl, inr]
      simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply]
      rw [← neg_add, ← map_add, ← map_add, Prod.mk_add_mk]; simp
    change HasDerivAt (fun r ↦ embedCoprod₁ E (y₁ r) + embedCoprod₂ E (y₂ r)) _ t at hc
    rwa [hfn_coprod, hval] at hc
  · have hc₁ := proj₁.hasFDerivAt.comp_hasDerivAt t h
    have hval₁ : proj₁ (-(yt.comp (case1Linearization (case2CoupledField f f_x)
        (fun r ↦ (x r, p r)) j t))) =
        -((yt.comp (case1Linearization (case2CoupledField f f_x)
          (fun r ↦ (x r, p r)) j t)).comp inl) := by simp [proj₁]
    rwa [hfn_proj₁, hval₁] at hc₁
  · have hc₂ := proj₂.hasFDerivAt.comp_hasDerivAt t h
    have hval₂ : proj₂ (-(yt.comp (case1Linearization (case2CoupledField f f_x)
        (fun r ↦ (x r, p r)) j t))) =
        -((yt.comp (case1Linearization (case2CoupledField f f_x)
          (fun r ↦ (x r, p r)) j t)).comp inr) := by simp [proj₂]
    rwa [hfn_proj₂, hval₂] at hc₂

/-- **Global existence and uniqueness of the Case 2 generalized costate `(y₁, y₂)` on `[0, T]`.**
Corresponds to `(3.2)`–`(3.3)` (`\label{case2-x}`, `\label{case2-p}`) in `paper.tex` lines
1059–1070. -/
theorem exists_case2GenCostateSol {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ} (C : E → ℝ)
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s f f_x x p) (hC : DifferentiableAt ℝ C (x T)) :
    ∃ (y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)),
      IsCase2GenCostateSol s C f f_x x p y₁ y₂ ∧
      ∀ (z₁ : ℝ → (E →L[ℝ] ℝ)) (z₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)),
        IsCase2GenCostateSol s C f f_x x p z₁ z₂ →
          EqOn z₁ y₁ (Icc 0 T) ∧ EqOn z₂ y₂ (Icc 0 T) := by
  obtain ⟨Y, hY, hY_uniq⟩ := exists_case1CostateSol (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) hs
    (isCase2CoupledSol_iff.mp hsol) (hreg.hasStateRegularity hs hsol)
  let inl := ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)
  let inr := ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)
  let y₁ : ℝ → (E →L[ℝ] ℝ) := fun t ↦ (Y t).comp inl
  let y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := fun t ↦ (Y t).comp inr
  have hY_eq : (fun t ↦ (y₁ t).coprod (y₂ t)) = Y := funext fun t ↦ comp_inl_coprod_comp_inr (Y t)
  refine ⟨y₁, y₂,
    (isCase2GenCostateSol_iff_isCase1CostateSol hs hsol hreg hC).mpr (hY_eq.symm ▸ hY),
    fun z₁ z₂ hz ↦ ?_⟩
  have hz_eq := hY_uniq (fun t ↦ (z₁ t).coprod (z₂ t))
    ((isCase2GenCostateSol_iff_isCase1CostateSol hs hsol hreg hC).mp hz)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hz_eq ht; rw [← hY_eq] at h; exact (coprod_eq_coprod_iff.mp h).1
  · have h := hz_eq ht; rw [← hY_eq] at h; exact (coprod_eq_coprod_iff.mp h).2

end GeneralizedCostate

/-! ### Case 2 canonical coupled flow and switch-point objective derivatives (`\label{case2d}`) -/

section Case2SwitchDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State component of the canonical coupled Case 2 trajectory from `(x₀, p₀)` on `s'`. -/
noncomputable def case2StateTrajectory {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) (t : ℝ) : E :=
  (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).1

/-- Definitional unfolding of `case2StateTrajectory`. -/
theorem case2StateTrajectory_def {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) :
    case2StateTrajectory f f_x x₀ p₀ s' =
      fun t ↦ (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).1 := by rfl

@[simp, grind =] theorem case2StateTrajectory_apply {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) (t : ℝ) :
    case2StateTrajectory f f_x x₀ p₀ s' t =
      (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).1 := by rfl

/-- Costate component of the canonical coupled Case 2 trajectory from `(x₀, p₀)` on `s'`. -/
noncomputable def case2CostateTrajectory {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) (t : ℝ) : E →L[ℝ] ℝ :=
  (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).2

/-- Definitional unfolding of `case2CostateTrajectory`. -/
theorem case2CostateTrajectory_def {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) :
    case2CostateTrajectory f f_x x₀ p₀ s' =
      fun t ↦ (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).2 := by rfl

@[simp, grind =] theorem case2CostateTrajectory_apply {k : ℕ}
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x₀ : E) (p₀ : E →L[ℝ] ℝ) (s' : Fin (k + 2) → ℝ) (t : ℝ) :
    case2CostateTrajectory f f_x x₀ p₀ s' t =
      (switchedTrajectory (case2CoupledField f f_x) (x₀, p₀) s' t).2 := by rfl

/-- Whenever `IsCase2CoupledSol s' f f_x x₀ p₀` admits a solution, `(case2StateTrajectory,
case2CostateTrajectory)` solves it. -/
theorem isCase2CoupledSol_case2Trajectory {k : ℕ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {s' : Fin (k + 2) → ℝ}
    (h : ∃ x p, IsCase2CoupledSol s' f f_x x₀ p₀ x p) :
    IsCase2CoupledSol s' f f_x x₀ p₀
      (case2StateTrajectory f f_x x₀ p₀ s') (case2CostateTrajectory f f_x x₀ p₀ s') := by
  obtain ⟨x, p, hsol⟩ := h
  rw [isCase2CoupledSol_iff]
  simpa only [case2StateTrajectory_apply, case2CostateTrajectory_apply, Prod.mk.eta] using
    isSwitchedIVPSol_switchedTrajectory ⟨fun t ↦ (x t, p t), isCase2CoupledSol_iff.mp hsol⟩

/-- **Case 2 switch-point objective derivative along any perturbed coupled trajectory family
(`\label{case2d}`).** -/
theorem hasDerivAt_cost_case2_perturbSwitch_of_family [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    {x_fam : ℝ → ℝ → E} {p_fam : ℝ → ℝ → (E →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s f f_x x p) (hC : DifferentiableAt ℝ C (x T))
    (hy : IsCase2GenCostateSol s C f f_x x p y₁ y₂) (i : Fin k)
    (hfam : ∀ᶠ Δ in 𝓝 0, IsCase2CoupledSol (perturbSwitch s i Δ) f f_x x₀ p₀ (x_fam Δ) (p_fam Δ)) :
    HasDerivAt (fun Δ ↦ C (x_fam Δ T))
      (generalizedHamiltonian f f_x i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ) -
        generalizedHamiltonian f f_x i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ)) 0 := by
  have hC_prod : DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (x T, p T) :=
    hC.comp (x T, p T) differentiableAt_fst
  have hy_c1 := (isCase2GenCostateSol_iff_isCase1CostateSol hs hsol hreg hC).mp hy
  have hd := hasDerivAt_cost_of_perturbSwitch_family (y := fun Δ t ↦ (x_fam Δ t, p_fam Δ t))
    hs (isCase2CoupledSol_iff.mp hsol) (hreg.hasStateRegularity hs hsol) hC_prod hy_c1 i
    (hfam.mono fun _ h ↦ isCase2CoupledSol_iff.mp h)
  simpa only [switchedHamiltonian_case2CoupledField] using hd

/-- **Canonical Switch Point Algorithm Case 2 switch-point objective derivative (`\label{case2d}`,
`paper.tex` lines 1071–1080).** -/
theorem hasDerivAt_cost_case2_perturbSwitch [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s f f_x x p) (hC : DifferentiableAt ℝ C (x T))
    (hy : IsCase2GenCostateSol s C f f_x x p y₁ y₂) (i : Fin k) :
    HasDerivAt (fun Δ ↦ C (case2StateTrajectory f f_x x₀ p₀ (perturbSwitch s i Δ) T))
      (generalizedHamiltonian f f_x i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ) -
        generalizedHamiltonian f f_x i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ)) 0 := by
  have hC_prod : DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (x T, p T) :=
    hC.comp (x T, p T) differentiableAt_fst
  have hy_c1 := (isCase2GenCostateSol_iff_isCase1CostateSol hs hsol hreg hC).mp hy
  simpa only [case2StateTrajectory_apply, switchedHamiltonian_case2CoupledField] using
    hasDerivAt_cost_perturbSwitch hs (isCase2CoupledSol_iff.mp hsol)
      (hreg.hasStateRegularity hs hsol) hC_prod hy_c1 i

/-- **First-order necessary condition at an optimal interior Case 2 switch point.** -/
theorem generalizedHamiltonian_eq_of_isLocalMin_perturbSwitch [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)}
    {x₀ : E} {p₀ : E →L[ℝ] ℝ} {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s) (hsol : IsCase2CoupledSol s f f_x x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s f f_x x p) (hC : DifferentiableAt ℝ C (x T))
    (hy : IsCase2GenCostateSol s C f f_x x p y₁ y₂) (i : Fin k)
    (hmin : IsLocalMin (fun Δ ↦ C (case2StateTrajectory f f_x x₀ p₀ (perturbSwitch s i Δ) T)) 0) :
    generalizedHamiltonian f f_x i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
        (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ) =
      generalizedHamiltonian f f_x i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
        (y₁ (s i.castSucc.succ)) (y₂ (s i.castSucc.succ)) (s i.castSucc.succ) :=
  sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    (hasDerivAt_cost_case2_perturbSwitch hs hsol hreg hC hy i))

end Case2SwitchDerivative

/-! ### Remark 3.1 (`\label{nop}`): reduction to Case 1 when feedback is independent of `p` -/

section StateOnlyReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `f` and `f_x` are independent of `p`, `-∇_p 𝓗_j` reduces to `y₂ ∘ (q ↦ q ∘ f₀_x(x, t))`
(`paper.tex` lines 1091–1096). -/
theorem neg_fderiv_generalizedHamiltonian_costate_stateOnly {k : ℕ}
    (f₀ : Fin (k + 1) → E → ℝ → E) (f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E))
    (j : Fin (k + 1)) (x : E) (p y₁ : E →L[ℝ] ℝ) (y₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) (t : ℝ) :
    -fderiv ℝ (fun q ↦ generalizedHamiltonian (fun r z _ τ ↦ f₀ r z τ)
        (fun r z _ τ ↦ f₀_x r z τ) j x q y₁ y₂ t) p =
      y₂.comp ((ContinuousLinearMap.compL ℝ E E ℝ).flip (f₀_x j x t)) := by
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip (f₀_x j x t)
  have hd : HasFDerivAt
      (fun q : E →L[ℝ] ℝ ↦ y₁ (f₀ j x t) - (y₂.comp pre) q) (-(y₂.comp pre)) p := by
    simpa only [zero_sub] using
      (hasFDerivAt_const (y₁ (f₀ j x t)) p).fun_sub (y₂.comp pre).hasFDerivAt
  have hfn : (fun q ↦ generalizedHamiltonian (fun r z _ τ ↦ f₀ r z τ)
      (fun r z _ τ ↦ f₀_x r z τ) j x q y₁ y₂ t) =
      fun q ↦ y₁ (f₀ j x t) - (y₂.comp pre) q := by
    ext q; simp [pre]
  rw [hfn, hd.fderiv, neg_neg]

/-- **Vanishing of `y₂` under state-only feedback (`\label{nop}`, `ContinuousOn` form):**
if `f` and `f_x` do not depend on `p` and `t ↦ f₀_x j (x t) t` is continuous on each subinterval,
every generalized costate solution satisfies `y₂ t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_isCase2GenCostateSol_stateOnly_of_continuousOn {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f₀ : Fin (k + 1) → E → ℝ → E}
    {f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E)} {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)}
    {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s)
    (hfx_cont : ∀ j : Fin (k + 1), ContinuousOn (fun t ↦ f₀_x j (x t) t)
      (Icc (s j.castSucc) (s j.succ)))
    (hy : IsCase2GenCostateSol s C (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t) x p y₁ y₂) :
    ∀ t ∈ Icc 0 T, y₂ t = 0 := by
  let A₂ : Fin (k + 1) → ℝ → ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) :=
    fun j t ↦ -((ContinuousLinearMap.compL ℝ E E ℝ).flip (f₀_x j (x t) t))
  have hA₂_cont : ∀ j : Fin (k + 1), ContinuousOn (A₂ j) (Icc (s j.castSucc) (s j.succ)) :=
    fun j ↦ (((ContinuousLinearMap.compL ℝ E E ℝ).flip).continuous.comp_continuousOn
      (hfx_cont j)).neg
  obtain ⟨_, hy₂_ac, _, hy₂_T, hy_ae⟩ := isCase2GenCostateSol_iff.mp hy
  have hy₂_dual : IsSwitchedDualCostateSol s A₂ 0 y₂ := by
    rw [isSwitchedDualCostateSol_iff]
    refine ⟨hy₂_ac, hy₂_T, fun j ↦ (hy_ae j).mono fun t ⟨_, hd₂⟩ ↦ ?_⟩
    rw [neg_fderiv_generalizedHamiltonian_costate_stateOnly] at hd₂
    simpa only [A₂, ContinuousLinearMap.comp_neg, neg_neg] using hd₂
  exact eq_zero_of_isSwitchedDualCostateSol_zero hs.isOrderedPartition
    (fun j ↦ (hA₂_cont j).aestronglyMeasurable measurableSet_Icc)
    (fun j ↦ (hA₂_cont j).norm.integrableOn_Icc) hy₂_dual rfl

/-- **Vanishing of `y₂` under `HasGeneralizedStateRegularity` (`\label{nop}`).** -/
theorem eq_zero_of_isCase2GenCostateSol_stateOnly {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f₀ : Fin (k + 1) → E → ℝ → E}
    {f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E)} {x₀ : E} {p₀ : E →L[ℝ] ℝ}
    {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)} {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t) x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x p)
    (hy : IsCase2GenCostateSol s C (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t) x p y₁ y₂) :
    ∀ t ∈ Icc 0 T, y₂ t = 0 := by
  obtain ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd, _⟩ := hasGeneralizedStateRegularity_iff.mp hreg
  have hxp_c := (isCase2CoupledSol_iff.mp hsol).continuousOn hs.isOrderedPartition
  refine eq_zero_of_isCase2GenCostateSol_stateOnly_of_continuousOn hs (fun j ↦ ?_) hy
  have hfx_tube : ContinuousOn (fun q : (E × (E →L[ℝ] ℝ)) × ℝ ↦ f₀_x j q.1.1 q.2)
      (stateTube (fun t ↦ (x t, p t)) ρ (s_minus j) (s_plus j)) :=
    fun q hq ↦ (contDiff_snd.contDiffAt.comp q (hcd j q hq)).continuousAt.continuousWithinAt
  exact hfx_tube.comp ((hxp_c.mono
      (Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2)).prodMk continuousOn_id)
    fun t ht ↦ mem_stateTube_iff.mpr ⟨hb.subinterval_subset j ht, Metric.mem_closedBall_self hρ.le⟩

/-- **Reduction of `y₁` to the Case 1 costate `(2.6)` (`\label{nop}`, `paper.tex` lines
1099–1102):** when `f` and `f_x` are independent of `p`, `y₂ = 0` and `y₁` solves
`IsCase1CostateSol s C f₀ x y₁` (agreeing with any Case 1 costate `p_c1` on `[0, T]`). -/
theorem isCase1CostateSol_of_isCase2GenCostateSol_stateOnly {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f₀ : Fin (k + 1) → E → ℝ → E}
    {f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E)} {x₀ : E} {p₀ : E →L[ℝ] ℝ}
    {x : ℝ → E} {p y₁ : ℝ → (E →L[ℝ] ℝ)} {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s)
    (hsol : IsCase2CoupledSol s (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t) x₀ p₀ x p)
    (hreg : HasGeneralizedStateRegularity s (fun j z _ t ↦ f₀ j z t)
      (fun j z _ t ↦ f₀_x j z t) x p)
    (hy : IsCase2GenCostateSol s C (fun j z _ t ↦ f₀ j z t) (fun j z _ t ↦ f₀_x j z t) x p y₁ y₂) :
    IsCase1CostateSol s C f₀ x y₁ := by
  have hy₂_zero := eq_zero_of_isCase2GenCostateSol_stateOnly hs hsol hreg hy
  obtain ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd, _⟩ := hasGeneralizedStateRegularity_iff.mp hreg
  obtain ⟨hy₁_ac, _, hy₁_T, _, hy_ae⟩ := isCase2GenCostateSol_iff.mp hy
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff]
  refine ⟨hy₁_ac, hy₁_T, fun j ↦ ?_⟩
  filter_upwards [hy_ae j, ae_restrict_mem measurableSet_Icc] with t ⟨hd₁, _⟩ ht
  have ht_0T : t ∈ Icc 0 T := ⟨(hs.mem_Icc _).1.trans ht.1, ht.2.trans (hs.mem_Icc _).2⟩
  have ht_ext : t ∈ Icc (s_minus j) (s_plus j) := hb.subinterval_subset j ht
  have hdf₀ : DifferentiableAt ℝ (fun z ↦ f₀ j z t) (x t) := by
    have hcd_j := contDiff_fst.contDiffAt.comp ((x t, p t), t)
      (hcd j ((x t, p t), t) (mem_stateTube_iff.mpr ⟨ht_ext, Metric.mem_closedBall_self hρ.le⟩))
    change DifferentiableAt ℝ
      ((fun q : (E × (E →L[ℝ] ℝ)) × ℝ ↦ f₀ j q.1.1 q.2) ∘ fun z ↦ ((z, p t), t)) (x t)
    exact (hcd_j.differentiableAt one_ne_zero).comp (x t)
      ((differentiableAt_id.prodMk (differentiableAt_const (p t))).prodMk
        (differentiableAt_const t))
  rw [hy₂_zero t ht_0T] at hd₁
  have hfn : (fun z ↦ generalizedHamiltonian (fun r w _ τ ↦ f₀ r w τ)
      (fun r w _ τ ↦ f₀_x r w τ) j z (p t) (y₁ t) 0 t) = (y₁ t) ∘ fun z ↦ f₀ j z t := by
    ext z; simp
  rw [hfn, ((y₁ t).hasFDerivAt.comp (x t) hdf₀.hasFDerivAt).fderiv] at hd₁
  simpa only [case1Linearization_apply] using hd₁

/-- **Coincidence of Case 2 and Case 1 Hamiltonian jumps when `y₂ = 0` (`\label{nop}`).** -/
theorem generalizedHamiltonian_sub_eq_switchedHamiltonian_sub_stateOnly {k : ℕ}
    (f₀ : Fin (k + 1) → E → ℝ → E) (f₀_x : Fin (k + 1) → E → ℝ → (E →L[ℝ] E))
    (j₁ j₂ : Fin (k + 1)) (x : E) (p y₁ : E →L[ℝ] ℝ) (t : ℝ) :
    generalizedHamiltonian (fun r z _ τ ↦ f₀ r z τ) (fun r z _ τ ↦ f₀_x r z τ) j₁ x p y₁ 0 t -
      generalizedHamiltonian (fun r z _ τ ↦ f₀ r z τ) (fun r z _ τ ↦ f₀_x r z τ) j₂ x p y₁ 0 t =
      switchedHamiltonian f₀ j₁ x y₁ t - switchedHamiltonian f₀ j₂ x y₁ t := by
  simp

end StateOnlyReduction

/-! ### Non-tautology witnesses -/

section Witnesses

/-- Negative witness showing `HasGeneralizedStateRegularity` is refuted by `z ↦ |z|` on `ℝ`. -/
theorem witness_not_hasGeneralizedStateRegularity :
    ¬ HasGeneralizedStateRegularity (uniformSwitchSchedule 0 1)
      (fun (_ : Fin 1) (z : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ |z|)
      (fun (_ : Fin 1) (_ : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ (0 : ℝ →L[ℝ] ℝ))
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [hasGeneralizedStateRegularity_iff]
  rintro ⟨ρ, _, s_minus, s_plus, hρ, _, hb, hcd, _⟩
  rw [isExtendedTubeBounds_iff] at hb
  have hs0 : s_minus 0 = 0 := by simpa using hb.1
  have hs1 : s_plus 0 = 1 := by simpa using hb.2.1
  let q₀ : (ℝ × (ℝ →L[ℝ] ℝ)) × ℝ := (((0 : ℝ), (0 : ℝ →L[ℝ] ℝ)), (0 : ℝ))
  have hmem : q₀ ∈
      stateTube (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ →L[ℝ] ℝ))) ρ (s_minus 0) (s_plus 0) := by
    rw [hs0, hs1, mem_stateTube_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self hρ.le⟩
  have hemb : ContDiffAt ℝ 1 (fun z : ℝ ↦ ((z, (0 : ℝ →L[ℝ] ℝ)), (0 : ℝ))) 0 :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  have h1 : ContDiffAt ℝ 1 (fun z : ℝ ↦ |z|) 0 :=
    ContDiffAt.comp (f := fun z : ℝ ↦ ((z, (0 : ℝ →L[ℝ] ℝ)), (0 : ℝ))) 0
      (contDiff_fst.contDiffAt.comp q₀ (hcd 0 q₀ hmem)) hemb
  exact not_differentiableAt_abs_zero (h1.differentiableAt one_ne_zero)

/-- Negative witness showing `IsCase2GenCostateSol` is non-tautological on `ℝ`. -/
theorem witness_not_isCase2GenCostateSol :
    ¬ IsCase2GenCostateSol (uniformSwitchSchedule 0 1) (fun z : ℝ ↦ z)
      (fun (_ : Fin 1) (_ : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ (0 : ℝ))
      (fun (_ : Fin 1) (_ : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ (0 : ℝ →L[ℝ] ℝ))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isCase2GenCostateSol_iff]
  rintro ⟨_, _, hT, _, _⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hT
  simp at h1

end Witnesses

end Papers.arxiv_2011_10022
