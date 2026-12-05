module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.MirrorRegularizer
public import TauCeti.Analysis.ODE.GlobalSolution

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Actor-Critic Game Dynamics: Global Well-Posedness, Invariance, and Rest Points

This module formalizes the continuous-time Actor-Critic (AC) differential system on a real inner
product space `F` with mirror regularizer `h` on nonempty compact convex `Ω`, under standard Lean
axioms:

1. **Actor-Critic ODE system and stacked vector field**: `IsACSolution` and `acVectorField`, with
   global Lipschitz continuity (`lipschitzWith_acVectorField`) under `IsMirrorRegularizerOn` and
   Lipschitz pseudo-gradient `U`.
2. **Global Picard–Lindelöf well-posedness**: unique global solution `acSolution`, initial
   condition `acSolution_zero`, ODE verification `isACSolution_acSolution`, and global uniqueness
   `eq_acSolution`.
3. **Forward invariance and rest points**: forward invariance of `Ω`
   (`IsACSolution.mem_of_mem_zero`), topological interior invariance
   (`IsACSolution.mem_interior_of_mem_zero`), finite-dimensional relative interior invariance
   (`IsACSolution.mem_intrinsicInterior_of_mem_zero`), rest-point equivalence
   `isACRestPoint_iff`, and nontrivial positive/negative witnesses.

## Main declarations

- `Papers.arxiv_2011_10682.IsACSolution`, `Papers.arxiv_2011_10682.acVectorField`,
  `Papers.arxiv_2011_10682.lipschitzWith_acVectorField`: AC ODE system and stacked Lipschitz
  vector field.
- `Papers.arxiv_2011_10682.acSolution`, `Papers.arxiv_2011_10682.acSolution_zero`,
  `Papers.arxiv_2011_10682.isACSolution_acSolution`, `Papers.arxiv_2011_10682.eq_acSolution`:
  global existence and uniqueness of AC trajectories.
- `Papers.arxiv_2011_10682.IsACSolution.mem_of_mem_zero`,
  `Papers.arxiv_2011_10682.IsACSolution.mem_interior_of_mem_zero`,
  `Papers.arxiv_2011_10682.IsACSolution.mem_intrinsicInterior_of_mem_zero`,
  `Papers.arxiv_2011_10682.isACRestPoint_iff`,
  `Papers.arxiv_2011_10682.exists_nontrivial_isACSolution`,
  `Papers.arxiv_2011_10682.exists_nontrivial_not_isACSolution`: forward invariance, rest points,
  and nontrivial separation witnesses.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Equation (3.4) and Equation (AC): `Papers.arxiv_2011_10682.IsACSolution`,
  `Papers.arxiv_2011_10682.acVectorField`, `Papers.arxiv_2011_10682.acSolution`,
  `Papers.arxiv_2011_10682.IsACSolution.mem_of_mem_zero`,
  `Papers.arxiv_2011_10682.IsACSolution.mem_interior_of_mem_zero`,
  `Papers.arxiv_2011_10682.IsACSolution.mem_intrinsicInterior_of_mem_zero`,
  `Papers.arxiv_2011_10682.isACRestPoint_iff`.

## Formalization notes

None in this module (see `Papers.arxiv_2011_10682.ActorCriticCounterexample` for Note 3).
-/

public section

namespace Papers.arxiv_2011_10682

open Filter Set
open scoped NNReal Topology

/-! ### Section 1: Actor-Critic Dynamics, Global ODE Solution, Invariance, and Rest Points -/

section ACDynamicsDef

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Continuous-time Actor-Critic (AC) differential system on a real inner product space `F`:
`z'(t) = γ • U (x t)` and `x'(t) = r • (mirrorMap Ω ε h (z t) - x t)` for all `t : ℝ`. -/
@[expose] def IsACSolution (Ω : Set F) (ε γ r : ℝ) (h : F → ℝ) (U : F → F)
    (z x : ℝ → F) : Prop :=
  ∀ t : ℝ, HasDerivAt z (γ • U (x t)) t ∧ HasDerivAt x (r • (mirrorMap Ω ε h (z t) - x t)) t

/-- Definitional equality for `Papers.arxiv_2011_10682.IsACSolution`. -/
theorem isACSolution_def (Ω : Set F) (ε γ r : ℝ) (h : F → ℝ) (U : F → F) (z x : ℝ → F) :
    IsACSolution Ω ε γ r h U z x = (∀ t : ℝ, HasDerivAt z (γ • U (x t)) t ∧
      HasDerivAt x (r • (mirrorMap Ω ε h (z t) - x t)) t) := rfl

/-- Logical characterization of `Papers.arxiv_2011_10682.IsACSolution`. -/
@[simp, grind =]
theorem isACSolution_iff {Ω : Set F} {ε γ r : ℝ} {h : F → ℝ} {U : F → F} {z x : ℝ → F} :
    IsACSolution Ω ε γ r h U z x ↔ ∀ t : ℝ, HasDerivAt z (γ • U (x t)) t ∧
      HasDerivAt x (r • (mirrorMap Ω ε h (z t) - x t)) t := Iff.rfl

/-- Dual-state derivative from `IsACSolution`. -/
theorem IsACSolution.hasDerivAt_z {Ω : Set F} {ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) (t : ℝ) :
    HasDerivAt z (γ • U (x t)) t := (hac t).1

/-- Primal-state derivative from `IsACSolution`. -/
theorem IsACSolution.hasDerivAt_x {Ω : Set F} {ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) (t : ℝ) :
    HasDerivAt x (r • (mirrorMap Ω ε h (z t) - x t)) t := (hac t).2

/-- Global continuity of the dual trajectory `z` for any `IsACSolution`. -/
theorem IsACSolution.continuous_z {Ω : Set F} {ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t ↦ (hac.hasDerivAt_z t).continuousAt

/-- Global continuity of the primal trajectory `x` for any `IsACSolution`. -/
theorem IsACSolution.continuous_x {Ω : Set F} {ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hac.hasDerivAt_x t).continuousAt

/-- Stacked vector field `(z, x) ↦ (γ • U x, r • (mirrorMap Ω ε h z - x))` on `F × F`. -/
@[expose] noncomputable def acVectorField (Ω : Set F) (ε γ r : ℝ) (h : F → ℝ) (U : F → F)
    (p : F × F) : F × F :=
  (γ • U p.2, r • (mirrorMap Ω ε h p.1 - p.2))

/-- Definitional equality for `Papers.arxiv_2011_10682.acVectorField`. -/
theorem acVectorField_def (Ω : Set F) (ε γ r : ℝ) (h : F → ℝ) (U : F → F) (p : F × F) :
    acVectorField Ω ε γ r h U p = (γ • U p.2, r • (mirrorMap Ω ε h p.1 - p.2)) := rfl

/-- Evaluation of `Papers.arxiv_2011_10682.acVectorField`. -/
@[simp, grind =]
theorem acVectorField_apply (Ω : Set F) (ε γ r : ℝ) (h : F → ℝ) (U : F → F) (p : F × F) :
    acVectorField Ω ε γ r h U p = (γ • U p.2, r • (mirrorMap Ω ε h p.1 - p.2)) := rfl

/-- Global Lipschitz continuity of `acVectorField Ω ε γ r h U` on `F × F`. -/
theorem lipschitzWith_acVectorField {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) :
    LipschitzWith (max (Real.toNNReal |γ| * K)
        (Real.toNNReal |r| * (Real.toNNReal (ε * ρ)⁻¹ + 1))) (acVectorField Ω ε γ r h U) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  set L : ℝ≥0 := max (Real.toNNReal |γ| * K) (Real.toNNReal |r| * (Real.toNNReal (ε * ρ)⁻¹ + 1))
  have h1 : dist (γ • U p.2) (γ • U q.2) ≤ (L : ℝ) * dist p q := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    have hL : |γ| * (K : ℝ) ≤ L := by
      simpa [NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg γ)] using
        (NNReal.coe_le_coe.mpr (le_max_left _ _) : (Real.toNNReal |γ| * K : ℝ≥0) ≤ L)
    calc |γ| * dist (U p.2) (U q.2)
        ≤ |γ| * ((K : ℝ) * dist p.2 q.2) :=
          mul_le_mul_of_nonneg_left (hU.dist_le_mul p.2 q.2) (abs_nonneg γ)
      _ ≤ (L : ℝ) * dist p q := by
          rw [← mul_assoc]; exact mul_le_mul hL (le_max_right _ _) dist_nonneg (NNReal.coe_nonneg _)
  have h2 : dist (r • (mirrorMap Ω ε h p.1 - p.2)) (r • (mirrorMap Ω ε h q.1 - q.2)) ≤
      (L : ℝ) * dist p q := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖(mirrorMap Ω ε h p.1 - p.2) - (mirrorMap Ω ε h q.1 - q.2)‖ ≤
        ((ε * ρ)⁻¹ + 1) * dist p q := by
      have hm : dist (mirrorMap Ω ε h p.1) (mirrorMap Ω ε h q.1) ≤ (ε * ρ)⁻¹ * dist p.1 q.1 := by
        simpa only [← dist_eq_norm] using norm_mirrorMap_sub_le hreg hε p.1 q.1
      rw [show (mirrorMap Ω ε h p.1 - p.2) - (mirrorMap Ω ε h q.1 - q.2) =
        (mirrorMap Ω ε h p.1 - mirrorMap Ω ε h q.1) - (p.2 - q.2) by abel]
      calc ‖(mirrorMap Ω ε h p.1 - mirrorMap Ω ε h q.1) - (p.2 - q.2)‖
          ≤ ‖mirrorMap Ω ε h p.1 - mirrorMap Ω ε h q.1‖ + ‖p.2 - q.2‖ := norm_sub_le _ _
        _ ≤ (ε * ρ)⁻¹ * dist p q + dist p q := by
            gcongr
            · rw [← dist_eq_norm]
              exact hm.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
                (inv_nonneg.mpr (mul_pos hε hreg.rho_pos).le))
            · rw [← dist_eq_norm]; exact le_max_right _ _
        _ = ((ε * ρ)⁻¹ + 1) * dist p q := by ring
    have hL : |r| * ((ε * ρ)⁻¹ + 1) ≤ L := by
      have h0 : ((Real.toNNReal |r| * (Real.toNNReal (ε * ρ)⁻¹ + 1) : ℝ≥0) : ℝ) ≤ L :=
        NNReal.coe_le_coe.mpr (le_max_right _ _)
      rwa [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (abs_nonneg r),
        Real.coe_toNNReal _ (inv_nonneg.mpr (mul_pos hε hreg.rho_pos).le)] at h0
    exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg r)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL dist_nonneg)
  exact max_le h1 h2

end ACDynamicsDef

section ACGlobalExistenceAndInvariance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Complete

variable [CompleteSpace F]

/-- Unique global solution `(z, x) : ℝ → F × F` of the Actor-Critic ODE system starting at
`(z₀, x₀)` when `h` is a mirror regularizer on `Ω`, `0 < ε`, and `U` is globally Lipschitz. -/
@[expose] noncomputable def acSolution {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) (z₀ x₀ : F) : ℝ → F × F :=
  ODE.globalSolution (acVectorField Ω ε γ r h U)
    (lipschitzWith_acVectorField hreg hε γ r hU) (z₀, x₀)

/-- Definitional equality for `Papers.arxiv_2011_10682.acSolution`. -/
theorem acSolution_def {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) (z₀ x₀ : F) :
    acSolution hreg hε γ r hU z₀ x₀ = ODE.globalSolution (acVectorField Ω ε γ r h U)
      (lipschitzWith_acVectorField hreg hε γ r hU) (z₀, x₀) := rfl

/-- Initial condition `acSolution ... z₀ x₀ 0 = (z₀, x₀)`. -/
@[simp, grind =]
theorem acSolution_zero {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) (z₀ x₀ : F) :
    acSolution hreg hε γ r hU z₀ x₀ 0 = (z₀, x₀) :=
  ODE.globalSolution_zero _ _ _

/-- `acSolution` solves the Actor-Critic differential system on all of `ℝ`. -/
theorem isACSolution_acSolution {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) (z₀ x₀ : F) :
    IsACSolution Ω ε γ r h U (fun t ↦ (acSolution hreg hε γ r hU z₀ x₀ t).1)
      (fun t ↦ (acSolution hreg hε γ r hU z₀ x₀ t).2) := fun t ↦
  let hd := ODE.hasDerivAt_globalSolution (acVectorField Ω ε γ r h U)
    (lipschitzWith_acVectorField hreg hε γ r hU) (z₀, x₀) t
  ⟨hd.fst, hd.snd⟩

/-- Uniqueness of global Actor-Critic solutions: every `IsACSolution` `(z, x)` agrees everywhere on
`ℝ` with `acSolution` initialized at `(z 0, x 0)`. -/
theorem eq_acSolution {Ω : Set F} {ρ : ℝ} {h : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) {ε : ℝ} (hε : 0 < ε) (γ r : ℝ)
    {U : F → F} {K : ℝ≥0} (hU : LipschitzWith K U) {z x : ℝ → F}
    (hac : IsACSolution Ω ε γ r h U z x) :
    (fun t ↦ (z t, x t)) = acSolution hreg hε γ r hU (z 0) (x 0) :=
  ODE.eq_globalSolution (acVectorField Ω ε γ r h U)
    (lipschitzWith_acVectorField hreg hε γ r hU) fun t ↦ (hac t).1.prodMk (hac t).2

end Complete

private lemma sep_functional_exp_le {Ω : Set F} {ρ ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) (hreg : IsMirrorRegularizerOn Ω ρ h)
    (hε : 0 < ε) (hr : 0 ≤ r) (f : F →L[ℝ] ℝ) (u : ℝ) (hf_le : ∀ y ∈ Ω, f y ≤ u)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (r * t) * (f (x t) - u) ≤ f (x 0) - u := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (f (x s) - u)
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ (r * Real.exp (r * s) * (f (mirrorMap Ω ε h (z s)) - u)) s := fun s ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
    have hfx : HasDerivAt (fun s : ℝ ↦ f (x s) - u)
        (r * (f (mirrorMap Ω ε h (z s)) - f (x s))) s := by
      simpa [Function.comp_def, map_smul, map_sub, smul_eq_mul] using
        (f.hasFDerivAt.comp_hasDerivAt s (hac.hasDerivAt_x s)).sub_const u
    convert hexp.mul hfx using 1; ring
  have hle := antitone_of_hasDerivAt_nonpos hφ_deriv (fun s ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (Real.exp_pos _).le)
      (sub_nonpos.mpr (hf_le (mirrorMap Ω ε h (z s)) (mirrorMap_mem hreg hε (z s))))) ht
  simpa only [φ, mul_zero, Real.exp_zero, one_mul] using hle

/-- **Forward invariance of `Ω` for Actor-Critic**: if `h` is a mirror regularizer on `Ω`,
`0 < ε`, `0 ≤ r`, `(z, x)` solves AC on `ℝ`, and `x 0 ∈ Ω`, then `x t ∈ Ω` for all `t ≥ 0`. -/
theorem IsACSolution.mem_of_mem_zero {Ω : Set F} {ρ ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) (hreg : IsMirrorRegularizerOn Ω ρ h)
    (hε : 0 < ε) (hr : 0 ≤ r) (hx0 : x 0 ∈ Ω) {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ω := by
  by_contra hnot
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hreg.convex hreg.isClosed hnot
  have hle := sep_functional_exp_le hac hreg hε hr f u (fun y hy ↦ (hlt y hy).le) ht
  have h0_neg : f (x 0) - u < 0 := sub_neg.mpr (hlt (x 0) hx0)
  have ht_pos : 0 < Real.exp (r * t) * (f (x t) - u) := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt)
  linarith

/-- **Forward invariance of `interior Ω` for Actor-Critic**: if `h` is a mirror regularizer on `Ω`,
`0 < ε`, `0 ≤ r`, `(z, x)` solves AC on `ℝ`, and `x 0 ∈ interior Ω`, then `x t ∈ interior Ω` for
all `t ≥ 0`. -/
theorem IsACSolution.mem_interior_of_mem_zero {Ω : Set F} {ρ ε γ r : ℝ} {h : F → ℝ} {U : F → F}
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h U z x) (hreg : IsMirrorRegularizerOn Ω ρ h)
    (hε : 0 < ε) (hr : 0 ≤ r) (hx0 : x 0 ∈ interior Ω) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ interior Ω := by
  by_contra hnot
  obtain ⟨f, hf_ne, hf_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hreg.convex hnot ⟨x 0, hx0⟩
  have hf_lt : f (x 0) < f (x t) := by
    refine lt_of_le_of_ne (hf_le (x 0) (interior_subset hx0)) fun heq ↦ hf_ne ?_
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx0)
    ext w
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set c : ℝ := δ / (2 * ‖w‖)
      have hc_pos : 0 < c := div_pos hδ_pos (mul_pos two_pos hnw)
      have hball_mem : ∀ s : ℝ, |s| ≤ c → x 0 + s • w ∈ Ω := fun s hs ↦
        hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul s w, Real.norm_eq_abs]
          calc |s| * ‖w‖ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hs hnw.le
            _ = δ / 2 := by dsimp only [c]; field_simp [hnw.ne']
            _ < δ := half_lt_self hδ_pos
      have hpos := hf_le (x 0 + c • w) (hball_mem c (abs_of_pos hc_pos).le)
      have hneg := hf_le (x 0 + (-c) • w) (hball_mem (-c) (by rw [abs_neg, abs_of_pos hc_pos]))
      rw [map_add, map_smul, smul_eq_mul] at hpos hneg
      have h1 : c * f w ≤ 0 := by linarith
      have h2 : (-c) * f w ≤ 0 := by linarith
      have h3 : 0 ≤ c * f w := by linarith
      exact (mul_eq_zero.mp (le_antisymm h1 h3)).resolve_left hc_pos.ne'
  have hle := sep_functional_exp_le hac hreg hε hr f (f (x t)) hf_le ht
  rw [sub_self, mul_zero] at hle
  linarith

/-- **Forward invariance of `intrinsicInterior ℝ Ω` in finite dimensions**: if `h` is a mirror
regularizer on `Ω`, `0 < ε`, `0 ≤ r`, `(z, x)` solves AC on `ℝ`, and
`x 0 ∈ intrinsicInterior ℝ Ω`, then `x t ∈ intrinsicInterior ℝ Ω` for all `t ≥ 0`. -/
theorem IsACSolution.mem_intrinsicInterior_of_mem_zero [FiniteDimensional ℝ F]
    {Ω : Set F} {ρ ε γ r : ℝ} {h : F → ℝ} {U : F → F} {z x : ℝ → F}
    (hac : IsACSolution Ω ε γ r h U z x) (hreg : IsMirrorRegularizerOn Ω ρ h)
    (hε : 0 < ε) (hr : 0 ≤ r) (hx0 : x 0 ∈ intrinsicInterior ℝ Ω) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ intrinsicInterior ℝ Ω := by
  have hxt_Ω : x t ∈ Ω := hac.mem_of_mem_zero hreg hε hr (intrinsicInterior_subset hx0) ht
  by_contra hnot
  obtain ⟨x₁, hx₁⟩ := hreg.nonempty.intrinsicInterior hreg.convex
  have hx₁_Ω : x₁ ∈ Ω := intrinsicInterior_subset hx₁
  let V : Submodule ℝ F := (affineSpan ℝ Ω).direction
  let S : Set V := {v : V | x₁ + (v : F) ∈ Ω}
  let projL : F →L[ℝ] V :=
    V.starProjection.codRestrict V (fun y ↦ Submodule.starProjection_apply_mem V y)
  have hproj_mem : ∀ {w : F} (hw : w ∈ V), projL w = ⟨w, hw⟩ := fun {w} hw ↦
    Subtype.ext (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := w) hw
      fun _ _ ↦ by rw [sub_self, inner_zero_left])
  have hmem_V : ∀ {y : F}, y ∈ Ω → y - x₁ ∈ V := fun {y} hy ↦ by
    change y - x₁ ∈ (affineSpan ℝ Ω).direction
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hy hx₁_Ω
  have hxt_dir := hmem_V hxt_Ω
  let vt : V := ⟨x t - x₁, hxt_dir⟩
  have hvt_not : vt ∉ interior S := fun hvt_int ↦ hnot <| by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ Ω hxt_Ω, ?_⟩
    have hnhds : (fun y ↦ projL (y - x₁)) ⁻¹' interior S ∈ 𝓝 (x t) :=
      (projL.continuous.comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa [hproj_mem hxt_dir] using isOpen_interior.mem_nhds hvt_int)
    filter_upwards [hnhds] with y hy hy_aff
    have hy_dir : y - x₁ ∈ V :=
      AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ Ω hx₁_Ω)
    have hmemS : projL (y - x₁) ∈ S := interior_subset hy
    change x₁ + ((projL (y - x₁) : V) : F) ∈ Ω at hmemS
    rw [hproj_mem hy_dir] at hmemS; simpa [add_sub_cancel] using hmemS
  obtain ⟨g, hg_ne, hg_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (TauCeti.convex_setOf_add_mem hreg.convex) hvt_not
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₁)⟩
  let f : F →L[ℝ] ℝ := g.comp projL
  have hf_le : ∀ y ∈ Ω, f y ≤ f (x t) := fun y hy ↦ by
    have hyd := hmem_V hy
    have hgle := hg_le ⟨y - x₁, hyd⟩ (by simpa [S] using hy)
    have hfy : f y - f x₁ = g ⟨y - x₁, hyd⟩ := by
      simp only [f, ContinuousLinearMap.comp_apply, ← map_sub, hproj_mem hyd]
    have hfxt : f (x t) - f x₁ = g vt := by
      simp only [f, ContinuousLinearMap.comp_apply, ← map_sub, hproj_mem hxt_dir]; rfl
    linarith
  have hf_lt : f (x 0) < f (x t) := by
    refine lt_of_le_of_ne (hf_le (x 0) (intrinsicInterior_subset hx0)) fun heq ↦ hg_ne ?_
    let aff : F →ᵃ[ℝ] ℝ := AffineMap.const ℝ F (f (x t)) - f.toLinearMap.toAffineMap
    have haff_zero : ∀ y ∈ Ω, f y = f (x t) := fun y hy ↦ by
      have hz := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := aff)
        (fun w hw ↦ by change 0 ≤ f (x t) - f w; linarith [hf_le w hw])
        hx0 (by change f (x t) - f (x 0) = 0; linarith) hy
      change f (x t) - f y = 0 at hz; linarith
    ext v
    have hv_span : (v : F) ∈ Submodule.span ℝ ((fun y : F ↦ y -ᵥ x₁) '' Ω) := by
      let vF : F := v
      have hv2 : vF ∈ (affineSpan ℝ Ω).direction := v.2
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx₁_Ω] at hv2; exact hv2
    have hker : Submodule.span ℝ ((fun y : F ↦ y -ᵥ x₁) '' Ω) ≤ LinearMap.ker (f.toLinearMap) := by
      rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
        map_sub, haff_zero y hy, haff_zero x₁ hx₁_Ω, sub_self]
    simpa [f, hproj_mem v.2] using hker hv_span
  have hle := sep_functional_exp_le hac hreg hε hr f (f (x t)) hf_le ht
  rw [sub_self, mul_zero] at hle
  linarith

/-- Rest-point equivalence for Actor-Critic dynamics: when `0 < r` and `0 < γ`,
`(r • (mirrorMap Ω ε h zStar - xStar) = 0 ∧ γ • U xStar = 0) ↔
(xStar = mirrorMap Ω ε h zStar ∧ U xStar = 0)`. -/
theorem isACRestPoint_iff {Ω : Set F} {ε γ r : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    {h : F → ℝ} {U : F → F} {zStar xStar : F} :
    (r • (mirrorMap Ω ε h zStar - xStar) = 0 ∧ γ • U xStar = 0) ↔
      (xStar = mirrorMap Ω ε h zStar ∧ U xStar = 0) := by
  rw [smul_eq_zero_iff_right hr.ne', smul_eq_zero_iff_right hγ.ne', sub_eq_zero,
    eq_comm (a := xStar)]

/-- Nontrivial positive witness for `IsACSolution` on any nontrivial real inner product space
`F`. -/
theorem exists_nontrivial_isACSolution [Nontrivial F] :
    ∃ (Ω : Set F) (h : F → ℝ) (U : F → F) (z x : ℝ → F),
      (∃ a ∈ Ω, ∃ b ∈ Ω, a ≠ b) ∧ IsMirrorRegularizerOn Ω 1 h ∧ IsACSolution Ω 1 1 1 h U z x := by
  obtain ⟨Ω, h, hne, hreg⟩ := exists_nontrivial_isMirrorRegularizerOn (E := F)
  exact ⟨Ω, h, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ mirrorMap Ω 1 h 0, hne, hreg,
    fun t ↦ ⟨by simpa using hasDerivAt_const t (0 : F),
      by simpa using hasDerivAt_const t (mirrorMap Ω 1 h 0)⟩⟩

/-- Nontrivial negative witness for `IsACSolution` on any nontrivial real inner product space. -/
theorem exists_nontrivial_not_isACSolution [Nontrivial F] :
    ∃ (Ω : Set F) (h : F → ℝ) (U : F → F) (z x : ℝ → F),
      (∃ a ∈ Ω, ∃ b ∈ Ω, a ≠ b) ∧ IsMirrorRegularizerOn Ω 1 h ∧ ¬ IsACSolution Ω 1 1 1 h U z x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let Ω : Set F := segment ℝ (0 : F) v
  let h : F → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hreg : IsMirrorRegularizerOn Ω 1 h := IsMirrorRegularizerOn.of_continuousOn
    ⟨0, left_mem_segment ℝ 0 v⟩ isCompact_segment (convex_segment 0 v) one_pos
    (by fun_prop : Continuous h).continuousOn (strongConvexOn_half_norm_sq (convex_segment 0 v))
  refine ⟨Ω, h, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ t • v,
    ⟨0, left_mem_segment ℝ 0 v, v, right_mem_segment ℝ 0 v, hv.symm⟩, hreg, fun hac ↦ ?_⟩
  have hmir0 : mirrorMap Ω 1 h 0 = 0 := by
    rw [mirrorMap_eq_iff hreg one_pos]
    refine ⟨left_mem_segment ℝ 0 v, fun y _ ↦ ?_⟩
    simp only [inner_zero_right, zero_sub, one_mul, h, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, neg_zero]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg _))
  have heq := (hac 0).2.unique (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  simp only [one_smul, hmir0, zero_smul, sub_self] at heq; exact hv heq.symm

end ACGlobalExistenceAndInvariance

end Papers.arxiv_2011_10682

end
