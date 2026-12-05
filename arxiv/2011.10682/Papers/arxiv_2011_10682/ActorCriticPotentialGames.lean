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

public import Papers.arxiv_2011_10682.ActorCriticRates
public import Papers.arxiv_2011_10682.ProductMirrorMap

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Multi-Player Potential-Game Actor-Critic Convergence Rates on `PiLp 2 E`

This module specializes the Hilbert-space Actor-Critic convergence rates of
`Papers.arxiv_2011_10682.ActorCriticRates` to `N`-player continuous potential games on
`PiLp 2 E` with product mirror regularizers `productRegularizer ϑ` and pseudo-gradient
`gamePseudogradient u`, under standard Lean axioms:

1. **Equilibrium variational inequality & product smoothness**:
   `inner_gradient_le_zero_of_isExactPotentialOn_of_isNashEquilibriumOn` and
   `isSmoothGradientOn_productRegularizer`.
2. **Guarded exact multi-player rates**: `ac_playerGame_convergence_relative_sc_guarded`,
   `ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn`, and smoothness-free steep
   variants `ac_playerGame_convergence_relative_sc_guarded_of_isSteepRegularizerOn` and
   `ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn_of_isSteepRegularizerOn`.
3. **Unconditional coupled exponential rates & asymptotic convergence**:
   `ac_playerGame_convergence_coupled_exponential`,
   `ac_playerGame_tendsto_coupled_exponential`, subdomain-smooth steep finite-dimensional
   corollaries, and joint non-vacuity witnesses (`ac_playerGame_steep_negEntropy_coupled_witness`,
   `ac_playerGame_exactPotentialOn_steep_coupled_witness`).

## Main declarations

- `Papers.arxiv_2011_10682.inner_gradient_le_zero_of_isExactPotentialOn_of_isNashEquilibriumOn`,
  `Papers.arxiv_2011_10682.isSmoothGradientOn_productRegularizer`.
- `Papers.arxiv_2011_10682.ac_playerGame_convergence_relative_sc_guarded`,
  `Papers.arxiv_2011_10682.ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn`,
  and steep counterparts in `namespace Papers.arxiv_2011_10682`:
  - `ac_playerGame_convergence_relative_sc_guarded_of_isSteepRegularizerOn`,
  - `ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn_of_isSteepRegularizerOn`.
- `Papers.arxiv_2011_10682.ac_playerGame_convergence_coupled_exponential`,
  `Papers.arxiv_2011_10682.ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn`,
  `Papers.arxiv_2011_10682.ac_playerGame_tendsto_coupled_exponential`,
  `Papers.arxiv_2011_10682.ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn`.
- Steep subdomain-smooth declarations and witnesses in `namespace Papers.arxiv_2011_10682`:
  - `ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn`,
  - `ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn`,
  - `ac_playerGame_tendsto_coupled_exponential_of_isSteepRegularizerOn`,
  - `ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn`,
  - `ac_playerGame_steep_negEntropy_coupled_witness`,
  - `ac_playerGame_exactPotentialOn_steep_coupled_witness`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Theorem 5.5 and Equations (5.2)–(5.4).

## Formalization notes

See `Papers.arxiv_2011_10682.ActorCriticRates` and
`Papers.arxiv_2011_10682.ActorCriticCounterexample` for Formalization Note 3 on the
dual-to-primal Bregman comparison along Actor-Critic trajectories.
-/

public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Set
open scoped NNReal Topology

private lemma tendsto_nhds_of_norm_sub_sq_le_mul_exp {F : Type*} [NormedAddCommGroup F]
    {x : ℝ → F} {xStar : F} {β C : ℝ} (hβ : 0 < β)
    (hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤ C * Real.exp (-(β * t))) :
    Tendsto x atTop (𝓝 xStar) := by
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-(β * t))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -(β * t)) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hβ)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  have hsq : Tendsto (fun t : ℝ ↦ ‖xStar - x t‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbd t ht)
  have hnorm : Tendsto (fun t : ℝ ↦ dist (x t) xStar) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
      norm_sub_rev, dist_eq_norm] using hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr hnorm

section PlayerGameCorollaries

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]

/-- At a pure Nash equilibrium `xStar` of an exact potential game with convex strategy sets `Ω p`,
any differentiable exact potential `P` satisfies `⟪gradient P xStar, y - xStar⟫ ≤ 0` for all
`y ∈ piLpStrategySet Ω`. -/
theorem inner_gradient_le_zero_of_isExactPotentialOn_of_isNashEquilibriumOn [DecidableEq ι]
    {Ω : ∀ p, Set (E p)} (hconv : ∀ p, Convex ℝ (Ω p))
    {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ}
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    {xStar : PiLp 2 E} (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar))
    (hP_diff : DifferentiableAt ℝ P xStar) :
    ∀ y ∈ piLpStrategySet Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0 := by
  intro y hy
  have hcoord : ∀ p : ι,
      inner ℝ (gradient P xStar) (WithLp.toLp 2 (Pi.single p (y p - xStar p))) ≤ 0 := by
    intro p
    let v : PiLp 2 E := WithLp.toLp 2 (Pi.single p (y p - xStar p))
    let φ : ℝ → ℝ := fun t ↦ P (xStar + t • v)
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
    have hP0 : HasFDerivAt P (InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient P xStar))
        (xStar + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hP_diff.hasGradientAt.hasFDerivAt
    have hφ : HasDerivAt φ (inner ℝ (gradient P xStar) v) 0 := by
      simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hP0.comp_hasDerivAt (0 : ℝ) hpath
    have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (inner ℝ (gradient P xStar) v)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ.hasDerivWithinAt
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    let zp : E p := (1 - t) • xStar p + t • y p
    have hzp : zp ∈ Ω p := hconv p (hxStar_ne.mem p) (mem_piLpStrategySet_iff.mp hy p)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hupd_eq : Function.update (WithLp.ofLp xStar) p zp = WithLp.ofLp (xStar + t • v) := by
      ext q
      rcases eq_or_ne q p with rfl | hne
      · simp only [Function.update_self, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, v, Pi.single_eq_same, zp]; module
      · simp [Function.update_of_ne hne, v, Pi.single_eq_of_ne hne]
    have hxStar_pi : WithLp.ofLp xStar ∈ Set.pi Set.univ Ω := fun j _ ↦ hxStar_ne.mem j
    have hinc := hpot (WithLp.ofLp xStar) hxStar_pi p zp hzp
    dsimp only at hinc
    rw [hupd_eq, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hinc
    have hle : u p (WithLp.ofLp (xStar + t • v)) - u p (WithLp.ofLp xStar) ≤ 0 := by
      rw [← hupd_eq]; exact sub_nonpos.mpr (hxStar_ne.le hzp)
    have hφ_le : φ t - φ 0 ≤ 0 := by dsimp only [φ]; rw [zero_smul, add_zero]; linarith
    simp only [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg hφ_le (sub_nonneg.mpr ht.1.le)
  have hdecomp : y - xStar = ∑ p : ι, WithLp.toLp 2 (Pi.single p (y p - xStar p)) := by
    ext q
    simp only [PiLp.sub_apply, Finset.sum_apply, WithLp.ofLp_sum]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq; simp [Pi.single_eq_of_ne hpq.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hdecomp, inner_sum]; exact Finset.sum_nonpos fun p _ ↦ hcoord p

/-- Product gradient smoothness: if each `ϑ p` is Fréchet differentiable and has `ℓ`-Lipschitz
gradient on `D p` (`0 ≤ ℓ`), then `productRegularizer ϑ` satisfies
`IsSmoothGradientOn (piLpStrategySet D) ℓ (productRegularizer ϑ)`. -/
theorem isSmoothGradientOn_productRegularizer {D : ∀ p, Set (E p)} {ℓ : ℝ} {ϑ : ∀ p, E p → ℝ}
    (hℓ : 0 ≤ ℓ) (hh_diff : ∀ p, ∀ w ∈ D p, DifferentiableAt ℝ (ϑ p) w)
    (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p)) :
    IsSmoothGradientOn (piLpStrategySet D) ℓ (productRegularizer ϑ) := by
  intro x hx y hy
  rw [gradient_productRegularizer (fun p ↦ hh_diff p (x p) (mem_piLpStrategySet_iff.mp hx p)),
    gradient_productRegularizer (fun p ↦ hh_diff p (y p) (mem_piLpStrategySet_iff.mp hy p))]
  have hsq : ‖WithLp.toLp 2 (fun p ↦ gradient (ϑ p) (x p)) -
      WithLp.toLp 2 (fun p ↦ gradient (ϑ p) (y p))‖ ^ 2 ≤ (ℓ * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp := hsmooth p (x p) (mem_piLpStrategySet_iff.mp hx p)
      (y p) (mem_piLpStrategySet_iff.mp hy p)
    simpa only [PiLp.sub_apply, PiLp.toLp_apply, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hp 2
  exact le_of_sq_le_sq hsq (mul_nonneg hℓ (norm_nonneg _))

section PlayerGameRates

variable [DecidableEq ι] {Ω : ∀ p, Set (E p)} {D : Set (PiLp 2 E)} {ρ ℓ η ε γ r : ℝ}
  {ϑ : ∀ p, E p → ℝ} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ} {z x : ℝ → PiLp 2 E}
  {xStar zStar : PiLp 2 E}

private lemma ac_playerGame_convergence_relative_sc_guarded_aux
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p))
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t) (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (γ • gradient P (x s)) s)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧
        ∀ p, DifferentiableAt ℝ (ϑ p) (x s p))
    (hcomp : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) ≤
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
          (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hopt := inner_gradient_le_zero_of_isExactPotentialOn_of_isNashEquilibriumOn
    (fun p ↦ (hϑ p).convex) hpot hxStar_ne hP_star
  have hres := ac_convergence_relative_sc_guarded_Icc hreg hP hz_deriv
    (fun s _ ↦ hac.hasDerivAt_x s) hr hγ hε hstep ⟨mem_piLpStrategySet_iff.mpr hxStar_ne.mem,
      hxStar_D⟩ (hxStar_eq.trans (productMirrorMap_eq_mirrorMap hϑ hρ hε zStar))
    (differentiableAt_productRegularizer hxStar_hdiff) hopt ht
    (fun s hs ↦ ⟨(htraj s hs).1, (htraj s hs).2.1⟩)
    (fun s hs ↦ by
      rw [bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ hρ hε,
        bregmanDivergence_productRegularizer_eq_sum (htraj s hs).2.2]
      exact hcomp s hs)
  rw [bregmanDivergence_productRegularizer_eq_sum (htraj 0 ⟨le_rfl, ht⟩).2.2,
    bregmanDivergence_productRegularizer_eq_sum hxStar_hdiff] at hres
  exact hres

/-- Multi-player `PiLp 2 E` corollary of `ac_convergence_relative_sc_guarded` for an ambient exact
potential `P`. -/
theorem ac_playerGame_convergence_relative_sc_guarded
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p))
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧
        ∀ p, DifferentiableAt ℝ (ϑ p) (x s p))
    (hcomp : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) ≤
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
          (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) :=
  ac_playerGame_convergence_relative_sc_guarded_aux hϑ hρ (hpot.isExactPotentialOn Ω) hP hac hr
    hγ hε hstep hxStar_D hxStar_eq hxStar_hdiff hxStar_ne hP_star ht
    (fun s hs ↦ (gamePseudogradient_eq_gradient_of_isExactPotential hpot
      (htraj s hs).2.1) ▸ hac.hasDerivAt_z s) htraj hcomp

/-- Multi-player `PiLp 2 E` corollary of `ac_convergence_relative_sc_guarded` for an on-domain
exact potential `P` starting from `x 0 ∈ interior (piLpStrategySet Ω)`. -/
theorem ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    (hx0_int : x 0 ∈ interior (piLpStrategySet Ω)) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p))
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧
        ∀ p, DifferentiableAt ℝ (ϑ p) (x s p))
    (hcomp : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) ≤
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
          (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) :=
  ac_playerGame_convergence_relative_sc_guarded_aux hϑ hρ hpot hP hac hr hγ hε hstep hxStar_D
    hxStar_eq hxStar_hdiff hxStar_ne hP_star ht (fun s hs ↦
      (gamePseudogradient_eq_gradient_of_isExactPotentialOn hpot
        (hac.mem_interior_of_mem_zero (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε hr.le
          hx0_int hs.1) (htraj s hs).2.1) ▸ hac.hasDerivAt_z s) htraj hcomp

private lemma ac_playerGame_convergence_coupled_exponential_aux
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hD : Convex ℝ D) (hh_diff : ∀ w ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p))
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ (productRegularizer ϑ))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t) (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (γ • gradient P (x s)) s)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧
        productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hopt := inner_gradient_le_zero_of_isExactPotentialOn_of_isNashEquilibriumOn
    (fun p ↦ (hϑ p).convex) hpot hxStar_ne hP_star
  have hres := ac_convergence_coupled_exponential_Icc hreg hD
    (fun w hw ↦ differentiableAt_productRegularizer (hh_diff w hw)) hℓ hsmooth hP
    hz_deriv (fun s _ ↦ hac.hasDerivAt_x s) hr hγ hε
    ⟨mem_piLpStrategySet_iff.mpr hxStar_ne.mem, hxStar_D⟩
    (hxStar_eq.trans (productMirrorMap_eq_mirrorMap hϑ hρ hε zStar)) hopt ht
    (fun s hs ↦ ⟨(htraj s hs).1,
      (productMirrorMap_eq_mirrorMap hϑ hρ hε (z s)) ▸ (htraj s hs).2.1, (htraj s hs).2.2⟩)
  rw [bregmanDivergence_productRegularizer_eq_sum (hh_diff xStar hxStar_D)] at hres
  exact hres

/-- Multi-player `PiLp 2 E` corollary of `ac_convergence_coupled_exponential` for an ambient exact
potential `P`. -/
theorem ac_playerGame_convergence_coupled_exponential
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hD : Convex ℝ D) (hh_diff : ∀ w ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p))
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ (productRegularizer ϑ))
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧
        productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  ac_playerGame_convergence_coupled_exponential_aux hϑ hρ hD hh_diff hℓ hsmooth
    (hpot.isExactPotentialOn Ω) hP hac hr hγ hε hxStar_D hxStar_eq hxStar_ne hP_star ht
    (fun s hs ↦ (gamePseudogradient_eq_gradient_of_isExactPotential hpot
      (htraj s hs).2.2) ▸ hac.hasDerivAt_z s) htraj

/-- Multi-player `PiLp 2 E` corollary of `ac_convergence_coupled_exponential` for an on-domain
exact potential `P` starting from `x 0 ∈ interior (piLpStrategySet Ω)`. -/
theorem ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hD : Convex ℝ D) (hh_diff : ∀ w ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p))
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ (productRegularizer ϑ))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hx0_int : x 0 ∈ interior (piLpStrategySet Ω))
    (hxStar_D : xStar ∈ D) (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧
        productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  ac_playerGame_convergence_coupled_exponential_aux hϑ hρ hD hh_diff hℓ hsmooth hpot hP
    hac hr hγ hε hxStar_D hxStar_eq hxStar_ne hP_star ht (fun s hs ↦
      (gamePseudogradient_eq_gradient_of_isExactPotentialOn hpot
        (hac.mem_interior_of_mem_zero (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε hr.le
          hx0_int hs.1) (htraj s hs).2.2) ▸ hac.hasDerivAt_z s) htraj

/-- Asymptotic convergence `x t → xStar` for multi-player potential games on `PiLp 2 E` under an
ambient exact potential. -/
theorem ac_playerGame_tendsto_coupled_exponential
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hD : Convex ℝ D) (hh_diff : ∀ w ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p))
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ (productRegularizer ϑ))
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    (htraj : ∀ s ≥ 0,
      x s ∈ piLpStrategySet Ω ∩ D ∧
        productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
        DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 := ac_playerGame_convergence_coupled_exponential hϑ hρ hD hh_diff hℓ hsmooth hpot hP
    hac hr hγ hε hxStar_D hxStar_eq hxStar_ne hP_star le_rfl (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P
        xStar zStar z x 0) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h := (ac_playerGame_convergence_coupled_exponential hϑ hρ hD hh_diff hℓ hsmooth hpot hP
        hac hr hγ hε hxStar_D hxStar_eq hxStar_ne hP_star ht (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

/-- Asymptotic convergence `x t → xStar` for multi-player potential games on `PiLp 2 E` under an
on-domain exact potential starting from `x 0 ∈ interior (piLpStrategySet Ω)`. -/
theorem ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hD : Convex ℝ D) (hh_diff : ∀ w ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p))
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ (productRegularizer ϑ))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hx0_int : x 0 ∈ interior (piLpStrategySet Ω))
    (hxStar_D : xStar ∈ D) (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    (htraj : ∀ s ≥ 0,
      x s ∈ piLpStrategySet Ω ∩ D ∧
        productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
        DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 := ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn hϑ hρ hD hh_diff
    hℓ hsmooth hpot hP hac hr hγ hε hx0_int hxStar_D hxStar_eq hxStar_ne hP_star le_rfl
    (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P
        xStar zStar z x 0) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h := (ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn hϑ hρ hD
        hh_diff hℓ hsmooth hpot hP hac hr hγ hε hx0_int hxStar_D hxStar_eq hxStar_ne hP_star ht
        (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

end PlayerGameRates

end PlayerGameCorollaries

section SteepPlayerGameRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  [∀ p, FiniteDimensional ℝ (E p)]

/-- Multi-player `PiLp 2 E` steep finite-dimensional corollary of
`ac_convergence_relative_sc_guarded` for an ambient exact potential `P`, requiring no smoothness
assumption on the regularizers `ϑ p`. -/
theorem ac_playerGame_convergence_relative_sc_guarded_of_isSteepRegularizerOn
    {Ω : ∀ p, Set (E p)} {D : Set (PiLp 2 E)} {ρ η ε γ r : ℝ}
    {ϑ : ∀ p, E p → ℝ} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ}
    {z x : ℝ → PiLp 2 E} {xStar zStar : PiLp 2 E}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    (hx0 : x 0 ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hxStar : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω)) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t, x s ∈ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (ϑ p) (xStar p) (mirrorMap (Ω p) ε (ϑ p) (z s p)) ≤
        ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
          (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hxStar_p : ∀ p, xStar p ∈ intrinsicInterior ℝ (Ω p) := fun p ↦ by
    rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hxStar; exact hxStar p
  have htraj' : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧
        ∀ p, DifferentiableAt ℝ (ϑ p) (x s p) := fun s hs ↦ by
    have hs_int := hac.mem_intrinsicInterior_of_mem_zero hreg hε hr.le hx0 hs.1
    have hs_p : ∀ p, x s p ∈ intrinsicInterior ℝ (Ω p) := fun p ↦ by
      rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hs_int; exact hs_int p
    exact ⟨⟨intrinsicInterior_subset hs_int, (htraj s hs).1⟩, (htraj s hs).2,
      fun p ↦ (hsteep p).1 _ (hs_p p)⟩
  have hcomp' : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) ≤
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p) := fun s hs ↦ by
    have hz_int : ∀ p, mirrorMap (Ω p) ε (ϑ p) (z s p) ∈ intrinsicInterior ℝ (Ω p) := fun p ↦
      (range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn (hϑ p) hε (hsteep p)) ▸
        mem_range_self (z s p)
    have hsum : ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) =
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (mirrorMap (Ω p) ε (ϑ p) (z s p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hx_p : xStar p = mirrorMap (Ω p) ε (ϑ p) (zStar p) :=
        congrArg (fun q : PiLp 2 E ↦ q p) hxStar_eq
      rw [hx_p, bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence (hϑ p) hε (hz_int p)
        ((hsteep p).1 _ (hz_int p)) (zStar p)]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hcomp s hs) hε.le
  exact ac_playerGame_convergence_relative_sc_guarded hϑ hρ hpot hP hac hr hγ hε hstep hxStar_D
    hxStar_eq (fun p ↦ (hsteep p).1 _ (hxStar_p p)) hxStar_ne hP_star ht htraj' hcomp'

/-- Multi-player `PiLp 2 E` steep finite-dimensional corollary of
`ac_convergence_relative_sc_guarded` for an on-domain exact potential `P` starting from
`x 0 ∈ interior (piLpStrategySet Ω)`, requiring no smoothness assumption on `ϑ p`. -/
theorem ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn_of_isSteepRegularizerOn
    {Ω : ∀ p, Set (E p)} {D : Set (PiLp 2 E)} {ρ η ε γ r : ℝ}
    {ϑ : ∀ p, E p → ℝ} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ}
    {z x : ℝ → PiLp 2 E} {xStar zStar : PiLp 2 E}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn D η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    (hx0_int : x 0 ∈ interior (piLpStrategySet Ω))
    (hxStar : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω)) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t, x s ∈ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (ϑ p) (xStar p) (mirrorMap (Ω p) ε (ϑ p) (z s p)) ≤
        ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
          (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x 0 p)) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hx0_intr : x 0 ∈ intrinsicInterior ℝ (piLpStrategySet Ω) := by
    rw [(intrinsicInterior_of_interior_nonempty ⟨x 0, hx0_int⟩).1]; exact hx0_int
  have hxStar_p : ∀ p, xStar p ∈ intrinsicInterior ℝ (Ω p) := fun p ↦ by
    rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hxStar; exact hxStar p
  have htraj' : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧
        ∀ p, DifferentiableAt ℝ (ϑ p) (x s p) := fun s hs ↦ by
    have hs_int := hac.mem_intrinsicInterior_of_mem_zero hreg hε hr.le hx0_intr hs.1
    have hs_p : ∀ p, x s p ∈ intrinsicInterior ℝ (Ω p) := fun p ↦ by
      rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hs_int; exact hs_int p
    exact ⟨⟨intrinsicInterior_subset hs_int, (htraj s hs).1⟩, (htraj s hs).2,
      fun p ↦ (hsteep p).1 _ (hs_p p)⟩
  have hcomp' : ∀ s ∈ Icc 0 t,
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) ≤
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (x s p) := fun s hs ↦ by
    have hz_int : ∀ p, mirrorMap (Ω p) ε (ϑ p) (z s p) ∈ intrinsicInterior ℝ (Ω p) := fun p ↦
      (range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn (hϑ p) hε (hsteep p)) ▸
        mem_range_self (z s p)
    have hsum : ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p) =
        ε * ∑ p, bregmanDivergence (ϑ p) (xStar p) (mirrorMap (Ω p) ε (ϑ p) (z s p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hx_p : xStar p = mirrorMap (Ω p) ε (ϑ p) (zStar p) :=
        congrArg (fun q : PiLp 2 E ↦ q p) hxStar_eq
      rw [hx_p, bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence (hϑ p) hε (hz_int p)
        ((hsteep p).1 _ (hz_int p)) (zStar p)]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hcomp s hs) hε.le
  exact ac_playerGame_convergence_relative_sc_guarded_of_isExactPotentialOn hϑ hρ hpot hP hac hr
    hγ hε hstep hx0_int hxStar_D hxStar_eq (fun p ↦ (hsteep p).1 _ (hxStar_p p)) hxStar_ne
    hP_star ht htraj' hcomp'

section SteepCoupledRates

variable {Ω D : ∀ p, Set (E p)} {ρ ℓ η ε γ r : ℝ}
  {ϑ : ∀ p, E p → ℝ} {u : ι → (∀ j, E j) → ℝ} {P : PiLp 2 E → ℝ}
  {z x : ℝ → PiLp 2 E} {xStar zStar : PiLp 2 E}

private lemma ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn_aux
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : ∀ p, Convex ℝ (D p)) (hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p))
    (hℓ : 0 < ℓ) (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn (piLpStrategySet D) η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar : xStar ∈ piLpStrategySet D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t) (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (γ • gradient P (x s)) s)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet D ∧ productMirrorMap Ω ε ϑ (z s) ∈ piLpStrategySet D ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  by
  have hD_conv : Convex ℝ (piLpStrategySet D) := convex_piLpStrategySet hD
  have hh_diff : ∀ w ∈ piLpStrategySet D, ∀ p, DifferentiableAt ℝ (ϑ p) (w p) := fun w hw p ↦
    (hsteep p).1 (w p) (hD_sub p (mem_piLpStrategySet_iff.mp hw p))
  have hsmooth_prod : IsSmoothGradientOn (piLpStrategySet D) ℓ (productRegularizer ϑ) :=
    isSmoothGradientOn_productRegularizer hℓ.le (fun p w hw ↦ (hsteep p).1 w (hD_sub p hw))
      hsmooth
  refine ac_playerGame_convergence_coupled_exponential_aux hϑ hρ hD_conv hh_diff hℓ hsmooth_prod
    hpot hP hac hr hγ hε hxStar hxStar_eq hxStar_ne hP_star ht hz_deriv fun s hs ↦ ?_
  have hx_Ω : x s ∈ piLpStrategySet Ω := mem_piLpStrategySet_iff.mpr fun p ↦
    intrinsicInterior_subset (hD_sub p (mem_piLpStrategySet_iff.mp (htraj s hs).1 p))
  have hz_int := productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (z s)
  exact ⟨⟨hx_Ω, (htraj s hs).1⟩, ⟨(htraj s hs).2.1, hz_int⟩, (htraj s hs).2.2⟩

/-- Multi-player `PiLp 2 E` steep finite-dimensional corollary of
`ac_convergence_coupled_exponential` for an ambient exact potential `P` when each `ϑ p` is
`ℓ`-smooth on a convex interior subdomain `D p ⊆ intrinsicInterior ℝ (Ω p)`. -/
theorem ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : ∀ p, Convex ℝ (D p)) (hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p))
    (hℓ : 0 < ℓ) (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p))
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn (piLpStrategySet D) η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar : xStar ∈ piLpStrategySet D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet D ∧ productMirrorMap Ω ε ϑ (z s) ∈ piLpStrategySet D ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn_aux hϑ hρ hsteep hD hD_sub
    hℓ hsmooth (hpot.isExactPotentialOn Ω) hP hac hr hγ hε hxStar hxStar_eq hxStar_ne hP_star ht
    (fun s hs ↦ (gamePseudogradient_eq_gradient_of_isExactPotential hpot (htraj s hs).2.2) ▸
      hac.hasDerivAt_z s) htraj

/-- Multi-player `PiLp 2 E` steep finite-dimensional corollary of
`ac_convergence_coupled_exponential` for an on-domain exact potential `P` starting from
`x 0 ∈ interior (piLpStrategySet Ω)` when each `ϑ p` is `ℓ`-smooth on a convex interior subdomain
`D p ⊆ intrinsicInterior ℝ (Ω p)`. -/
theorem ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : ∀ p, Convex ℝ (D p)) (hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p))
    (hℓ : 0 < ℓ) (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn (piLpStrategySet D) η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hx0_int : x 0 ∈ interior (piLpStrategySet Ω))
    (hxStar : xStar ∈ piLpStrategySet D) (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ piLpStrategySet D ∧ productMirrorMap Ω ε ϑ (z s) ∈ piLpStrategySet D ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ∑ p, bregmanDivergence (ϑ p) (x t p) (xStar p) ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P xStar zStar z x 0 :=
  ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn_aux hϑ hρ hsteep hD hD_sub
    hℓ hsmooth hpot hP hac hr hγ hε hxStar hxStar_eq hxStar_ne hP_star ht (fun s hs ↦
      (gamePseudogradient_eq_gradient_of_isExactPotentialOn hpot
        (hac.mem_interior_of_mem_zero (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε hr.le
          hx0_int hs.1) (htraj s hs).2.2) ▸ hac.hasDerivAt_z s) htraj

/-- Asymptotic convergence `x t → xStar` for multi-player potential games on `PiLp 2 E` with steep
finite-dimensional regularizers under an ambient exact potential when each `ϑ p` is `ℓ`-smooth on
a convex interior subdomain `D p ⊆ intrinsicInterior ℝ (Ω p)` containing the trajectory. -/
theorem ac_playerGame_tendsto_coupled_exponential_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : ∀ p, Convex ℝ (D p)) (hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p))
    (hℓ : 0 < ℓ) (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p))
    (hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn (piLpStrategySet D) η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hxStar : xStar ∈ piLpStrategySet D)
    (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    (htraj : ∀ s ≥ 0,
      x s ∈ piLpStrategySet D ∧ productMirrorMap Ω ε ϑ (z s) ∈ piLpStrategySet D ∧
        DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 := ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn hϑ hρ hsteep hD
    hD_sub hℓ hsmooth hpot hP hac hr hγ hε hxStar hxStar_eq hxStar_ne hP_star le_rfl
    (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P
        xStar zStar z x 0) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h := (ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn hϑ hρ hsteep
        hD hD_sub hℓ hsmooth hpot hP hac hr hγ hε hxStar hxStar_eq hxStar_ne hP_star ht
        (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

/-- Asymptotic convergence `x t → xStar` for multi-player potential games on `PiLp 2 E` with steep
finite-dimensional regularizers under an on-domain exact potential starting from
`x 0 ∈ interior (piLpStrategySet Ω)` when each `ϑ p` is `ℓ`-smooth on a convex interior subdomain
`D p ⊆ intrinsicInterior ℝ (Ω p)`. -/
theorem ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : ∀ p, Convex ℝ (D p)) (hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p))
    (hℓ : 0 < ℓ) (hsmooth : ∀ p, IsSmoothGradientOn (D p) ℓ (ϑ p))
    (hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)))
    (hP : IsRelStronglyConcavePotentialOn (piLpStrategySet D) η (productRegularizer ϑ) P)
    (hac : IsACSolution (piLpStrategySet Ω) ε γ r (productRegularizer ϑ)
      (gamePseudogradient u) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hx0_int : x 0 ∈ interior (piLpStrategySet Ω))
    (hxStar : xStar ∈ piLpStrategySet D) (hxStar_eq : xStar = productMirrorMap Ω ε ϑ zStar)
    (hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) (hP_star : DifferentiableAt ℝ P xStar)
    (htraj : ∀ s ≥ 0,
      x s ∈ piLpStrategySet D ∧ productMirrorMap Ω ε ϑ (z s) ∈ piLpStrategySet D ∧
        DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 :=
    ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn
      hϑ hρ hsteep hD hD_sub hℓ hsmooth hpot hP hac hr hγ hε hx0_int hxStar hxStar_eq hxStar_ne
      hP_star le_rfl (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov (piLpStrategySet Ω) ε γ r (productRegularizer ϑ) P
        xStar zStar z x 0) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h :=
        (ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn
          hϑ hρ hsteep hD hD_sub hℓ hsmooth hpot hP hac hr hγ hε hx0_int hxStar hxStar_eq
          hxStar_ne hP_star ht (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

end SteepCoupledRates

end SteepPlayerGameRates

section SteepPlayerGameWitnesses

private lemma abs_log_sub_log_le_four_mul {u v : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v) :
    |Real.log u - Real.log v| ≤ 4 * |u - v| := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu_pos huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub, ← Real.log_div hv_pos.ne' hu_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hdiv : v / u - 1 ≤ 4 * (v - u) := by
      rw [div_sub_one hu_pos.ne', div_le_iff₀ hu_pos]; nlinarith
    exact hlog.trans hdiv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hu_pos.ne' hv_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have hdiv : u / v - 1 ≤ 4 * (u - v) := by
      rw [div_sub_one hv_pos.ne', div_le_iff₀ hv_pos]; nlinarith
    exact hlog.trans hdiv

/-- Joint non-vacuity witness for multi-player steep Actor-Critic theorems under an ambient exact
potential (`ac_playerGame_convergence_coupled_exponential_of_isSteepRegularizerOn` and
`ac_playerGame_tendsto_coupled_exponential_of_isSteepRegularizerOn`) on a one-player `Fin 2`
simplex game with `negEntropyRegularizer`. -/
theorem ac_playerGame_steep_negEntropy_coupled_witness :
    let Ω : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ euclideanSimplex (Fin 2)
    let D : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ {y ∈ euclideanSimplex (Fin 2) | (1 / 4 : ℝ) ≤ y 0 ∧ (1 / 4 : ℝ) ≤ y 1}
    let ϑ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ negEntropyRegularizer
    let xStar : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2])
    let P : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun y ↦ -(1 / 2 : ℝ) * ‖y - xStar‖ ^ 2
    let u : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ z ↦ P (WithLp.toLp 2 z)
    let x₀ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![9 / 20, 11 / 20])
    ∃ sol : ℝ →
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ×
          PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)),
      let z := fun t ↦ (sol t).1
      let x := fun t ↦ (sol t).2
      x 0 = x₀ ∧ x 0 ≠ xStar ∧
      (∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p)) ∧
      (∀ p, IsSteepRegularizerOn (Ω p) (ϑ p)) ∧
      (∀ p, Convex ℝ (D p)) ∧ (∀ p, D p ⊆ intrinsicInterior ℝ (Ω p)) ∧
      (∀ p, IsSmoothGradientOn (D p) 4 (ϑ p)) ∧
      IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)) ∧
      IsRelStronglyConcavePotentialOn (piLpStrategySet D) (1 / 4) (productRegularizer ϑ) P ∧
      IsACSolution (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) (gamePseudogradient u) z x ∧
      xStar ∈ piLpStrategySet D ∧ xStar = productMirrorMap Ω 1 ϑ 0 ∧
      IsNashEquilibriumOn Ω u (WithLp.ofLp xStar) ∧ DifferentiableAt ℝ P xStar ∧
      (∀ s ≥ 0, x s ∈ piLpStrategySet D ∧
        productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D ∧ DifferentiableAt ℝ P (x s)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  intro Ω D ϑ xStar P u x₀
  let E₀ := EuclideanSpace ℝ (Fin 2)
  let xStar0 : E₀ := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let x0_0 : E₀ := WithLp.toLp 2 ![9 / 20, 11 / 20]
  let z0_0 : E₀ := WithLp.toLp 2 ![Real.log (9 / 20) + 1, Real.log (11 / 20) + 1]
  let z₀ : PiLp 2 (fun _ : Fin 1 ↦ E₀) := WithLp.toLp 2 (fun _ ↦ z0_0)
  have hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p) := fun _ ↦
    isMirrorRegularizerOn_negEntropyRegularizer (A := Fin 2)
  have hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p) := fun _ ↦
    isSteepRegularizerOn_negEntropyRegularizer (A := Fin 2)
  have hD : ∀ p, Convex ℝ (D p) := fun p u hu v hv a b ha hb hab ↦ by
    refine ⟨(hϑ p).convex hu.1 hv.1 ha hb hab, ?_, ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  have hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p) := fun _ y hy ↦ by
    rw [mem_intrinsicInterior_euclideanSimplex_iff]
    refine ⟨fun i ↦ ?_, (mem_euclideanSimplex_iff.mp hy.1).2⟩
    fin_cases i
    · exact lt_of_lt_of_le (by norm_num) hy.2.1
    · exact lt_of_lt_of_le (by norm_num) hy.2.2
  have hsmooth : ∀ p, IsSmoothGradientOn (D p) 4 (ϑ p) := fun _ u hu v hv ↦ by
    have hu_pos := (mem_intrinsicInterior_euclideanSimplex_iff.mp (hD_sub 0 hu)).1
    have hv_pos := (mem_intrinsicInterior_euclideanSimplex_iff.mp (hD_sub 0 hv)).1
    rw [(hasGradientAt_negEntropyRegularizer fun a ↦ (hu_pos a).ne').gradient,
      (hasGradientAt_negEntropyRegularizer fun a ↦ (hv_pos a).ne').gradient]
    have hsq : ‖WithLp.toLp 2 (fun a ↦ Real.log (u a) + 1) -
        WithLp.toLp 2 (fun a ↦ Real.log (v a) + 1)‖ ^ 2 ≤ (4 * ‖u - v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hbd : |Real.log (u a) - Real.log (v a)| ≤ 4 * |u a - v a| := by
        fin_cases a
        · exact abs_log_sub_log_le_four_mul hu.2.1 hv.2.1
        · exact abs_log_sub_log_le_four_mul hu.2.2 hv.2.2
      have hsq' : (Real.log (u a) - Real.log (v a)) ^ 2 ≤ (4 : ℝ) ^ 2 * (u a - v a) ^ 2 := by
        have hp := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        rw [mul_pow, sq_abs, sq_abs] at hp; exact hp
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hdiff_eq :
          (WithLp.toLp 2 (fun a ↦ Real.log (u a) + 1)).ofLp a -
            (WithLp.toLp 2 (fun a ↦ Real.log (v a) + 1)).ofLp a =
            Real.log (u a) - Real.log (v a) := by simp
      rw [hdiff_eq]; nlinarith [hsq']
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  have hP_diff : ∀ y : PiLp 2 (fun _ : Fin 1 ↦ E₀), HasGradientAt P (-(y - xStar)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const xStar
    refine ((hasFDerivAt_half_norm_sq (y - xStar)).comp y hsub).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply, id_eq, P]; ring
  have hP_grad : ∀ y, gradient P y = -(y - xStar) := fun y ↦ (hP_diff y).gradient
  have hpot : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)) := fun _ _ _ ↦ rfl
  have hU_eq : gamePseudogradient u = gradient P := by
    ext1 y
    exact gamePseudogradient_eq_gradient_of_isExactPotential hpot (hP_diff y).differentiableAt
  have hP_fo : IsFirstOrderStronglyConcavePotentialOn (piLpStrategySet D) (piLpStrategySet D) 1 P :=
    ⟨one_pos, fun a _ b _ ↦ by
      dsimp only [P]; rw [hP_grad b]
      have hn : ‖a - xStar‖ ^ 2 = ‖b - xStar‖ ^ 2 + 2 * inner ℝ (b - xStar) (a - b) +
          ‖a - b‖ ^ 2 := by
        have h := norm_add_sq_real (b - xStar) (a - b)
        simpa only [show b - xStar + (a - b) = a - xStar by abel] using h
      rw [inner_neg_left]; linarith⟩
  have hP_rel : IsRelStronglyConcavePotentialOn (piLpStrategySet D) (1 / 4)
      (productRegularizer ϑ) P := by
    simpa only [show (1 : ℝ) / 4 = 1 / 4 by rfl] using
      hP_fo.isRelStronglyConcavePotentialOn (convex_piLpStrategySet hD)
        (fun w hw ↦ differentiableAt_productRegularizer fun p ↦
          (hsteep p).1 _ (hD_sub p (mem_piLpStrategySet_iff.mp hw p)))
        (by norm_num : (0 : ℝ) < 4)
        (isSmoothGradientOn_productRegularizer (by norm_num)
          (fun p w hw ↦ (hsteep p).1 _ (hD_sub p hw)) hsmooth)
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ one_pos
  have hLipU : LipschitzWith 1 (gamePseudogradient u) := by
    rw [hU_eq]
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hP_grad a, hP_grad b,
      show -(a - xStar) - -(b - xStar) = -(a - b) by abel, norm_neg, NNReal.coe_one, one_mul]
  let sol := acSolution hreg one_pos 1 1 hLipU z₀ x₀
  let z := fun t ↦ (sol t).1
  let x := fun t ↦ (sol t).2
  have hac_U := isACSolution_acSolution hreg one_pos 1 1 hLipU z₀ x₀
  have hac_P : IsACSolution (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) (gradient P) z x := by
    rwa [← hU_eq]
  have hx0_eq : x 0 = x₀ := by simp [x, sol]
  have hz0_eq : z 0 = z₀ := by simp [z, sol]
  have hxStar0_D : xStar0 ∈ D 0 := ⟨⟨fun i ↦ by fin_cases i <;> norm_num [xStar0],
    by simp [Fin.sum_univ_two, xStar0]; norm_num⟩, by norm_num [xStar0], by norm_num [xStar0]⟩
  have hxStar_D : xStar ∈ piLpStrategySet D := mem_piLpStrategySet_iff.mpr fun _ ↦ hxStar0_D
  have hxStar_mir0 : xStar0 = mirrorMap (Ω 0) 1 negEntropyRegularizer 0 := by
    have hsm : softmaxMap (1 : ℝ) (0 : E₀) = xStar0 := by
      ext i; simp only [softmaxMap_apply, PiLp.zero_apply, mul_zero, Real.exp_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, one_mul, Nat.cast_ofNat]
      fin_cases i <;> norm_num [xStar0]
    exact hsm.symm.trans (mirrorMap_negEntropyRegularizer_eq_softmaxMap one_pos 0).symm
  have hxStar_prod : xStar = productMirrorMap Ω 1 ϑ 0 := by
    ext p i; exact congrArg (fun q : E₀ ↦ q i) hxStar_mir0
  have hxStar_mir : xStar = mirrorMap (piLpStrategySet Ω) 1 (productRegularizer ϑ) 0 :=
    hxStar_prod.trans (productMirrorMap_eq_mirrorMap hϑ one_pos one_pos 0)
  have hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar) :=
    isNashEquilibriumOn_of_isExactPotentialOn_isMaxOn (hpot.isExactPotentialOn Ω)
      (mem_piLpStrategySet_iff.mpr fun p ↦ intrinsicInterior_subset
        (hD_sub p (mem_piLpStrategySet_iff.mp hxStar_D p)))
      (isMaxOn_iff.mpr fun y _ ↦ by
        dsimp only [P]; rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        nlinarith [sq_nonneg ‖y - xStar‖])
  have hx0_int0 : x0_0 ∈ intrinsicInterior ℝ (Ω 0) := by
    rw [mem_intrinsicInterior_euclideanSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, x0_0]; norm_num⟩
    fin_cases i <;> norm_num [x0_0]
  have hz0_mir0 : x0_0 = mirrorMap (Ω 0) 1 negEntropyRegularizer z0_0 := by
    have hga := hasGradientAt_negEntropyRegularizer (x := x0_0) fun i ↦
      (mem_intrinsicInterior_euclideanSimplex_iff.mp hx0_int0).1 i |>.ne'
    have hg_eq : gradient negEntropyRegularizer x0_0 = z0_0 := by
      rw [hga.gradient]; ext i; fin_cases i <;> norm_num [x0_0, z0_0]
    simpa only [one_smul, hg_eq] using
      (mirrorMap_smul_gradient (isMirrorRegularizerOn_negEntropyRegularizer (A := Fin 2))
        one_pos (intrinsicInterior_subset hx0_int0) hga.differentiableAt).symm
  have hx0_ne : x 0 ≠ xStar := by
    intro heq
    have h0 := congrArg (fun w : PiLp 2 (fun _ : Fin 1 ↦ E₀) ↦ w 0 0) (hx0_eq.symm.trans heq)
    norm_num [x₀, xStar] at h0
  let W : ℝ → ℝ := acLyapunov (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) P xStar 0 z x
  have hW_ant : ∀ s ≥ 0, W s ≤ W 0 := fun s hs ↦ antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 s)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac_P hxStar_mir
      (hP_diff (x u)).differentiableAt).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac_P hxStar_mir
      (hP_diff (x u)).differentiableAt).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [hP_grad (x u), inner_neg_left, neg_nonpos]; exact real_inner_self_nonneg)
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hW0_lt : W 0 < 1 / 100 := by
    have hp : P xStar - P x₀ = 1 / 400 := by
      dsimp only [P]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_mul, neg_neg,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      norm_num [x₀, xStar]
    have hb0 : bregmanDivergence (mirrorConj (Ω 0) 1 negEntropyRegularizer) z0_0 0 =
        bregmanDivergence negEntropyRegularizer xStar0 x0_0 := by
      have h0 : bregmanDivergence (mirrorConj (Ω 0) 1 negEntropyRegularizer) z0_0 0 =
          1 * bregmanDivergence negEntropyRegularizer
            (mirrorMap (Ω 0) 1 negEntropyRegularizer 0)
            (mirrorMap (Ω 0) 1 negEntropyRegularizer z0_0) :=
        bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence (hϑ 0) one_pos
          (hz0_mir0 ▸ hx0_int0) ((hsteep 0).1 _ (hz0_mir0 ▸ hx0_int0)) 0
      simpa only [one_mul, ← hxStar_mir0, ← hz0_mir0] using h0
    have hkl : bregmanDivergence negEntropyRegularizer xStar0 x0_0 =
        (1 / 2 : ℝ) * Real.log (100 / 99) := by
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl
        (intrinsicInterior_subset (hD_sub 0 hxStar0_D)) hx0_int0, Fin.sum_univ_two]
      have ha : xStar0 0 = 1 / 2 := by norm_num [xStar0]
      have hb' : xStar0 1 = 1 / 2 := by norm_num [xStar0]
      have hc : x0_0 0 = 9 / 20 := by norm_num [x0_0]
      have hd : x0_0 1 = 11 / 20 := by norm_num [x0_0]
      rw [ha, hb', hc, hd]; norm_num
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog_le : Real.log (100 / 99 : ℝ) ≤ 1 / 99 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)).trans_eq (by norm_num)
    have hconj : bregmanDivergence (mirrorConj (piLpStrategySet Ω) 1 (productRegularizer ϑ)) z₀ 0 =
        bregmanDivergence negEntropyRegularizer xStar0 x0_0 := by
      rw [bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ one_pos one_pos,
        Fin.sum_univ_one]
      exact hb0
    simp only [W, acLyapunov_apply, inv_one, one_mul, hx0_eq, hz0_eq, hp, hconj, hkl]
    linarith
  have hlog_lb : (2 / 100 : ℝ) < Real.log (4 / 3) := by
    have h1 := Real.add_one_le_exp (-(1 / 50 : ℝ))
    have hexp_le : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
      rw [Real.exp_neg] at h1
      have hpos : (0 : ℝ) < Real.exp (1 / 50) := Real.exp_pos _
      have h49 : (49 / 50 : ℝ) ≤ (Real.exp (1 / 50))⁻¹ := by linarith
      have hmul : (49 / 50 : ℝ) * Real.exp (1 / 50) ≤ 1 := by
        simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h49 hpos.le
      linarith
    have hlt : Real.exp (2 / 100 : ℝ) < 4 / 3 := by
      rw [show (2 / 100 : ℝ) = 1 / 50 by norm_num]; exact hexp_le.trans_lt (by norm_num)
    exact (Real.log_lt_log (Real.exp_pos _) hlt).trans_eq' (Real.log_exp _)
  have htraj : ∀ s ≥ 0, x s ∈ piLpStrategySet D ∧
      productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D ∧ DifferentiableAt ℝ P (x s) := fun s hs ↦ by
    have hWs := (hW_ant s hs).trans_lt hW0_lt
    have hx0_mem : x 0 ∈ piLpStrategySet Ω := by
      rw [hx0_eq, mem_piLpStrategySet_iff]; intro _; exact intrinsicInterior_subset hx0_int0
    have hx_Ω : x s ∈ piLpStrategySet Ω := hac_U.mem_of_mem_zero hreg one_pos zero_le_one hx0_mem hs
    have hdual_nn := bregmanDivergence_mirrorConj_nonneg hreg one_pos (z s) 0
    have hP_sub : P xStar - P (x s) = (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 := by
      dsimp only [P]; rw [sub_self, norm_zero]; ring
    have hP_nn : 0 ≤ P xStar - P (x s) := hP_sub ▸ by positivity
    have hnorm_lt : ‖x s 0 - xStar0‖ ^ 2 < 1 / 50 := by
      have h1 : (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 ≤ W s := by
        simp only [W, acLyapunov_apply, inv_one, one_mul, hP_sub]; linarith
      have h2 : ‖x s 0 - xStar0‖ ^ 2 = ‖x s - xStar‖ ^ 2 := by
        nth_rw 2 [PiLp.norm_sq_eq_of_L2]; rw [Fin.sum_univ_one]; rfl
      linarith
    have hx_D : x s ∈ piLpStrategySet D := mem_piLpStrategySet_iff.mpr fun p ↦ by
      obtain rfl : p = 0 := Fin.eq_zero p
      have hs0 : (x s 0 0 - xStar0 0) ^ 2 ≤ ‖x s 0 - xStar0‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
          sq_abs, PiLp.sub_apply, PiLp.sub_apply]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hs1 : (x s 0 1 - xStar0 1) ^ 2 ≤ ‖x s 0 - xStar0‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
          sq_abs, PiLp.sub_apply, PiLp.sub_apply]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have hxStar00 : xStar0 0 = 1 / 2 := by norm_num [xStar0]
      have hxStar01 : xStar0 1 = 1 / 2 := by norm_num [xStar0]
      rw [hxStar00] at hs0; rw [hxStar01] at hs1
      exact ⟨mem_piLpStrategySet_iff.mp hx_Ω 0, by nlinarith, by nlinarith⟩
    set y0 := mirrorMap (Ω 0) 1 negEntropyRegularizer (z s 0)
    have hy_int : y0 ∈ intrinsicInterior ℝ (Ω 0) :=
      (range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn (hϑ 0) one_pos (hsteep 0)) ▸
        mem_range_self (z s 0)
    obtain ⟨hy_pos, hy_sum⟩ := mem_intrinsicInterior_euclideanSimplex_iff.mp hy_int
    have hy_breg_eq : bregmanDivergence (mirrorConj (Ω 0) 1 negEntropyRegularizer) (z s 0) 0 =
        bregmanDivergence negEntropyRegularizer xStar0 y0 := by
      have h0 : bregmanDivergence (mirrorConj (Ω 0) 1 negEntropyRegularizer) (z s 0) 0 =
          1 * bregmanDivergence negEntropyRegularizer
            (mirrorMap (Ω 0) 1 negEntropyRegularizer 0) y0 :=
        bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence (hϑ 0) one_pos hy_int
          ((hsteep 0).1 y0 hy_int) 0
      simpa only [one_mul, ← hxStar_mir0] using h0
    have hy_breg_lt : bregmanDivergence negEntropyRegularizer xStar0 y0 < 1 / 100 := by
      have hle : bregmanDivergence (mirrorConj (piLpStrategySet Ω) 1 (productRegularizer ϑ))
          (z s) 0 ≤ W s := by
        simp only [W, acLyapunov_apply, inv_one, one_mul]; linarith
      rw [bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ one_pos one_pos,
        Fin.sum_univ_one, PiLp.zero_apply] at hle
      dsimp only [ϑ] at hle
      linarith
    have hy_prod_eq : bregmanDivergence negEntropyRegularizer xStar0 y0 =
        -(1 / 2 : ℝ) * Real.log (4 * y0 0 * y0 1) := by
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl
        (intrinsicInterior_subset (hD_sub 0 hxStar0_D)) hy_int, Fin.sum_univ_two]
      have ha : xStar0 0 = 1 / 2 := by norm_num [xStar0]
      have hb' : xStar0 1 = 1 / 2 := by norm_num [xStar0]
      rw [ha, hb']
      have hy0p : 0 < y0 0 := hy_pos 0
      have hy1p : 0 < y0 1 := hy_pos 1
      have hlog0 : Real.log ((1 / 2 : ℝ) / y0 0) = -Real.log (2 * y0 0) := by
        rw [show (1 / 2 : ℝ) / y0 0 = (2 * y0 0)⁻¹ by field_simp, Real.log_inv]
      have hlog1 : Real.log ((1 / 2 : ℝ) / y0 1) = -Real.log (2 * y0 1) := by
        rw [show (1 / 2 : ℝ) / y0 1 = (2 * y0 1)⁻¹ by field_simp, Real.log_inv]
      have hlog_prod : Real.log (4 * y0 0 * y0 1) = Real.log (2 * y0 0) + Real.log (2 * y0 1) := by
        rw [show 4 * y0 0 * y0 1 = (2 * y0 0) * (2 * y0 1) by ring,
          Real.log_mul (by positivity) (by positivity)]
      rw [hlog0, hlog1, hlog_prod]; ring
    have hprod_gt : (3 / 4 : ℝ) < 4 * y0 0 * y0 1 := by
      have hlog_neg : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
      have hlog_lt : Real.log (3 / 4 : ℝ) < Real.log (4 * y0 0 * y0 1) := by
        rw [hy_prod_eq] at hy_breg_lt; linarith
      exact (Real.log_lt_log_iff (by norm_num) (mul_pos (mul_pos (by norm_num) (hy_pos 0))
        (hy_pos 1))).mp hlog_lt
    have hy_sum2 : y0 0 + y0 1 = 1 := by simpa [Fin.sum_univ_two] using hy_sum
    have hy0_sq : (y0 0 - 1 / 2) ^ 2 < 1 / 16 := by
      have h1 : y0 1 = 1 - y0 0 := by linarith
      rw [h1] at hprod_gt
      linarith [show (y0 0 - 1 / 2) ^ 2 = 1 / 4 - y0 0 * (1 - y0 0) by ring]
    have hy0_lb : (1 / 4 : ℝ) ≤ y0 0 := by
      by_contra! hlt
      have hmul : (0 : ℝ) < (1 / 4 - y0 0) * (3 / 4 - y0 0) := mul_pos (by linarith) (by linarith)
      linarith [show (y0 0 - 1 / 2) ^ 2 = (1 / 4 - y0 0) * (3 / 4 - y0 0) + 1 / 16 by ring]
    have hy0_ub : y0 0 ≤ (3 / 4 : ℝ) := by
      by_contra! hgt
      have hmul : (0 : ℝ) < (y0 0 - 1 / 4) * (y0 0 - 3 / 4) := mul_pos (by linarith) (by linarith)
      linarith [show (y0 0 - 1 / 2) ^ 2 = (y0 0 - 1 / 4) * (y0 0 - 3 / 4) + 1 / 16 by ring]
    have hy1_lb : (1 / 4 : ℝ) ≤ y0 1 := by linarith
    have hy_D : productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D :=
      mem_piLpStrategySet_iff.mpr fun p ↦ by
        obtain rfl : p = 0 := Fin.eq_zero p
        have hy_eq : productMirrorMap Ω 1 ϑ (z s) 0 = y0 := rfl
        rw [hy_eq]
        exact ⟨intrinsicInterior_subset hy_int, hy0_lb, hy1_lb⟩
    exact ⟨hx_D, hy_D, (hP_diff (x s)).differentiableAt⟩
  refine ⟨sol, hx0_eq, hx0_ne, hϑ, hsteep, hD, hD_sub, hsmooth, hpot, hP_rel, hac_U, hxStar_D,
    hxStar_prod, hxStar_ne, (hP_diff xStar).differentiableAt, htraj, ?_⟩
  exact ac_playerGame_tendsto_coupled_exponential_of_isSteepRegularizerOn hϑ one_pos hsteep hD
    hD_sub (by norm_num) hsmooth hpot hP_rel hac_U one_pos one_pos one_pos hxStar_D hxStar_prod
    hxStar_ne (hP_diff xStar).differentiableAt htraj

private noncomputable def unitIntervalEntropyQuad (t : ℝ) : ℝ :=
  t * Real.log t + (1 - t) * Real.log (1 - t) + (1 / 2 : ℝ) * t ^ 2

private lemma hasDerivAt_unitIntervalEntropyQuad {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    HasDerivAt unitIntervalEntropyQuad (Real.log t - Real.log (1 - t) + t) t := by
  have h1 := Real.hasDerivAt_mul_log ht0
  have h2 := (Real.hasDerivAt_mul_log (sub_ne_zero.mpr ht1.symm)).comp t
    ((hasDerivAt_id t).const_sub 1)
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
    convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
  have hfn : ((fun s ↦ s * Real.log s) + (fun s ↦ s * Real.log s) ∘ fun s ↦ 1 - s) +
      (fun s ↦ (1 / 2 : ℝ) * s ^ 2) = unitIntervalEntropyQuad := by
    ext s; simp [unitIntervalEntropyQuad]
  rw [← hfn]
  convert (h1.add h2).add h3 using 1; ring

private lemma isMirrorRegularizerOn_unitIntervalEntropyQuad :
    IsMirrorRegularizerOn (Set.Icc (0 : ℝ) 1) 1 unitIntervalEntropyQuad := by
  have hcont : Continuous unitIntervalEntropyQuad :=
    ((Real.continuous_mul_log).add (Real.continuous_mul_log.comp (continuous_const.sub
      continuous_id))).add (by fun_prop)
  have hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t : ℝ ↦ t * Real.log t + (1 - t) * Real.log (1 - t)) := by
    have hc1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t * Real.log t) :=
      Real.convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc 0 1)
    let aff : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1 : ℝ) 0
    have haff : ∀ t : ℝ, aff t = 1 - t := fun t ↦ by
      simp [aff, AffineMap.lineMap_apply_module, sub_eq_neg_add, add_comm]
    have hc2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) := by
      have hcomp := (Real.convexOn_mul_log.comp_affineMap aff).subset
        (fun t ht ↦ by simp only [mem_preimage, mem_Ici, haff]; linarith [ht.2]) (convex_Icc 0 1)
      have hfn : (fun x : ℝ ↦ x * Real.log x) ∘ ⇑aff = fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
        funext fun t ↦ by simp [haff t]
      exact hfn ▸ hcomp
    exact hc1.add hc2
  have hsc : StrongConvexOn (Set.Icc (0 : ℝ) 1) 1 unitIntervalEntropyQuad := by
    rw [strongConvexOn_iff_convex]
    have hfn : (fun x : ℝ ↦ unitIntervalEntropyQuad x - 1 / 2 * ‖x‖ ^ 2) =
        fun t : ℝ ↦ t * Real.log t + (1 - t) * Real.log (1 - t) := by
      ext x; simp [unitIntervalEntropyQuad, sq_abs]
    rw [hfn]; exact hf_conv
  exact IsMirrorRegularizerOn.of_continuousOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc (convex_Icc 0 1) one_pos hcont.continuousOn hsc

private lemma isSteepRegularizerOn_unitIntervalEntropyQuad :
    IsSteepRegularizerOn (Set.Icc (0 : ℝ) 1) unitIntervalEntropyQuad := by
  have hint := intrinsicInterior_of_interior_nonempty
    (show (interior (Set.Icc (0 : ℝ) 1)).Nonempty by
      rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
  have hspan : (vectorSpan ℝ (Set.Icc (0 : ℝ) 1)).topologicalClosure = ⊤ := by
    have hvs : vectorSpan ℝ (Set.Icc (0 : ℝ) 1) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have h1 : (1 : ℝ) ∈ vectorSpan ℝ (Set.Icc (0 : ℝ) 1) := by
        simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ
          (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
          (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1
    exact top_unique fun x _ ↦ Submodule.le_topologicalClosure _ (hvs ▸ trivial)
  rw [isSteepRegularizerOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ u hu_int hu_lim ↦ ?_⟩
  · rw [hint.1, interior_Icc] at hx
    exact (hasDerivAt_unitIntervalEntropyQuad hx.1.ne' hx.2.ne).differentiableAt
  · rw [hint.1, interior_Icc] at hu_int
    rw [hint.2, frontier_Icc zero_le_one] at hx₀
    have hnorm_eq : ∀ k : ℕ,
        ‖(vectorSpan ℝ (Set.Icc (0 : ℝ) 1)).topologicalClosure.starProjection
          (gradient unitIntervalEntropyQuad (u k))‖ =
          |Real.log (u k) - Real.log (1 - u k) + u k| := fun k ↦ by
      have hproj : (vectorSpan ℝ (Set.Icc (0 : ℝ) 1)).topologicalClosure.starProjection
          (gradient unitIntervalEntropyQuad (u k)) =
          gradient unitIntervalEntropyQuad (u k) :=
        Submodule.starProjection_eq_self_iff.mpr (by rw [hspan]; trivial)
      rw [hproj, (hasDerivAt_unitIntervalEntropyQuad (hu_int k).1.ne'
        (hu_int k).2.ne).hasGradientAt'.gradient, Real.norm_eq_abs]
    simp_rw [hnorm_eq]
    rcases mem_insert_iff.mp hx₀ with rfl | hx1
    · have ht_gt : Tendsto u atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ (hu_int k).1⟩
      have hlog0 : Tendsto (fun k ↦ -Real.log (u k)) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht_gt)
      have hrem : Tendsto (fun k ↦ Real.log (1 - u k) - u k) atTop (𝓝 (Real.log 1 - 0)) := by
        have h1 : Tendsto (fun k ↦ 1 - u k) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hu_lim
        rw [sub_zero] at h1
        exact ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).sub hu_lim
      exact tendsto_atTop_mono (fun k ↦ neg_le_abs _)
        ((hlog0.atTop_add hrem).congr fun k ↦ by ring)
    · rw [mem_singleton_iff.mp hx1] at hu_lim
      have h1_lim : Tendsto (fun k ↦ 1 - u k) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hu_lim
      rw [sub_self] at h1_lim
      have h1_gt : Tendsto (fun k ↦ 1 - u k) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1_lim,
          Eventually.of_forall fun k ↦ sub_pos.mpr (hu_int k).2⟩
      have hlog1 : Tendsto (fun k ↦ -Real.log (1 - u k)) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_gt)
      have hrem : Tendsto (fun k ↦ Real.log (u k) + u k) atTop (𝓝 (Real.log 1 + 1)) :=
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hu_lim).add hu_lim
      exact tendsto_atTop_mono (fun k ↦ le_abs_self _)
        ((hlog1.atTop_add hrem).congr fun k ↦ by ring)

private lemma isSmoothGradientOn_unitIntervalEntropyQuad :
    IsSmoothGradientOn (Set.Icc (1 / 4 : ℝ) (3 / 4)) 9 unitIntervalEntropyQuad := by
  intro a ha b hb
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have ha1 : a ≠ 1 := by linarith [ha.2]
  have hb0 : b ≠ 0 := by linarith [hb.1]
  have hb1 : b ≠ 1 := by linarith [hb.2]
  rw [(hasDerivAt_unitIntervalEntropyQuad ha0 ha1).hasGradientAt'.gradient,
    (hasDerivAt_unitIntervalEntropyQuad hb0 hb1).hasGradientAt'.gradient, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := abs_log_sub_log_le_four_mul ha.1 hb.1
  have h2 : |Real.log (1 - a) - Real.log (1 - b)| ≤ 4 * |a - b| := by
    simpa only [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg] using
      abs_log_sub_log_le_four_mul (show (1 / 4 : ℝ) ≤ 1 - a by linarith [ha.2])
        (show (1 / 4 : ℝ) ≤ 1 - b by linarith [hb.2])
  calc |(Real.log a - Real.log (1 - a) + a) - (Real.log b - Real.log (1 - b) + b)|
      = |(Real.log a - Real.log b) - (Real.log (1 - a) - Real.log (1 - b)) + (a - b)| := by
          ring_nf
    _ ≤ |(Real.log a - Real.log b) - (Real.log (1 - a) - Real.log (1 - b))| + |a - b| :=
          abs_add_le _ _
    _ ≤ |Real.log a - Real.log b| + |Real.log (1 - a) - Real.log (1 - b)| + |a - b| := by
          gcongr; exact abs_sub _ _
    _ ≤ 4 * |a - b| + 4 * |a - b| + |a - b| := by gcongr
    _ = 9 * |a - b| := by ring

/-- Joint non-vacuity witness for multi-player steep Actor-Critic theorems under an on-domain exact
potential initialized in `interior (piLpStrategySet Ω)`
(`ac_playerGame_convergence_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn` and
`ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn`) on a
one-player `[0, 1]` game. -/
theorem ac_playerGame_exactPotentialOn_steep_coupled_witness :
    let Ω : Fin 1 → Set ℝ := fun _ ↦ Set.Icc 0 1
    let D : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (1 / 4) (3 / 4)
    let ϑ : Fin 1 → ℝ → ℝ :=
      fun _ t ↦ t * Real.log t + (1 - t) * Real.log (1 - t) + (1 / 2 : ℝ) * t ^ 2
    let xStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    let zStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    let P : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y - xStar‖ ^ 2
    let u : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ z ↦ P (WithLp.toLp 2 z)
    let x₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 9 / 20)
    ∃ sol : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) × PiLp 2 (fun _ : Fin 1 ↦ ℝ),
      let z := fun t ↦ (sol t).1
      let x := fun t ↦ (sol t).2
      x 0 = x₀ ∧ x 0 ≠ xStar ∧
      x 0 ∈ interior (piLpStrategySet Ω) ∧
      (∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p)) ∧
      (∀ p, IsSteepRegularizerOn (Ω p) (ϑ p)) ∧
      (∀ p, Convex ℝ (D p)) ∧ (∀ p, D p ⊆ intrinsicInterior ℝ (Ω p)) ∧
      (∀ p, IsSmoothGradientOn (D p) 9 (ϑ p)) ∧
      IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)) ∧
      IsRelStronglyConcavePotentialOn (piLpStrategySet D) (1 / 9) (productRegularizer ϑ) P ∧
      IsACSolution (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) (gamePseudogradient u) z x ∧
      xStar ∈ piLpStrategySet D ∧ xStar = productMirrorMap Ω 1 ϑ zStar ∧
      IsNashEquilibriumOn Ω u (WithLp.ofLp xStar) ∧ DifferentiableAt ℝ P xStar ∧
      (∀ s ≥ 0, x s ∈ piLpStrategySet D ∧
        productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D ∧ DifferentiableAt ℝ P (x s)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  intro Ω D ϑ xStar zStar P u x₀
  let z₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
    WithLp.toLp 2 (fun _ ↦ Real.log (9 / 20) - Real.log (11 / 20) + 9 / 20)
  have hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p) :=
    fun _ ↦ isMirrorRegularizerOn_unitIntervalEntropyQuad
  have hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p) :=
    fun _ ↦ isSteepRegularizerOn_unitIntervalEntropyQuad
  have hD : ∀ p, Convex ℝ (D p) := fun _ ↦ convex_Icc _ _
  have hint_eq : intrinsicInterior ℝ (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := by
    rw [(intrinsicInterior_of_interior_nonempty
      (show (interior (Set.Icc (0 : ℝ) 1)).Nonempty by
        rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)).1, interior_Icc]
  have hD_sub : ∀ p, D p ⊆ intrinsicInterior ℝ (Ω p) := fun _ _ hy ↦ by
    rw [hint_eq]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsmooth : ∀ p, IsSmoothGradientOn (D p) 9 (ϑ p) :=
    fun _ ↦ isSmoothGradientOn_unitIntervalEntropyQuad
  have hP_diff : ∀ y : PiLp 2 (fun _ : Fin 1 ↦ ℝ), HasGradientAt P (-(y - xStar)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const xStar
    refine ((hasFDerivAt_half_norm_sq (y - xStar)).comp y hsub).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply, id_eq, P]; ring
  have hP_grad : ∀ y, gradient P y = -(y - xStar) := fun y ↦ (hP_diff y).gradient
  have hpot_amb : IsExactPotential u (fun z ↦ P (WithLp.toLp 2 z)) := fun _ _ _ ↦ rfl
  have hpot : IsExactPotentialOn Ω u (fun z ↦ P (WithLp.toLp 2 z)) := hpot_amb.isExactPotentialOn Ω
  have hU_eq : gamePseudogradient u = gradient P := by
    ext1 y
    exact gamePseudogradient_eq_gradient_of_isExactPotential hpot_amb (hP_diff y).differentiableAt
  have hP_fo : IsFirstOrderStronglyConcavePotentialOn (piLpStrategySet D) (piLpStrategySet D) 1 P :=
    ⟨one_pos, fun a _ b _ ↦ by
      dsimp only [P]; rw [hP_grad b]
      have hn : ‖a - xStar‖ ^ 2 = ‖b - xStar‖ ^ 2 + 2 * inner ℝ (b - xStar) (a - b) +
          ‖a - b‖ ^ 2 := by
        have h := norm_add_sq_real (b - xStar) (a - b)
        simpa only [show b - xStar + (a - b) = a - xStar by abel] using h
      rw [inner_neg_left]; linarith⟩
  have hP_rel : IsRelStronglyConcavePotentialOn (piLpStrategySet D) (1 / 9)
      (productRegularizer ϑ) P := by
    simpa only [show (1 : ℝ) / 9 = 1 / 9 by rfl] using
      hP_fo.isRelStronglyConcavePotentialOn (convex_piLpStrategySet hD)
        (fun w hw ↦ differentiableAt_productRegularizer fun p ↦
          (hsteep p).1 _ (hD_sub p (mem_piLpStrategySet_iff.mp hw p)))
        (by norm_num : (0 : ℝ) < 9)
        (isSmoothGradientOn_productRegularizer (by norm_num)
          (fun p w hw ↦ (hsteep p).1 _ (hD_sub p hw)) hsmooth)
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ one_pos
  have hLipU : LipschitzWith 1 (gamePseudogradient u) := by
    rw [hU_eq]
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hP_grad a, hP_grad b,
      show -(a - xStar) - -(b - xStar) = -(a - b) by abel, norm_neg, NNReal.coe_one, one_mul]
  let sol := acSolution hreg one_pos 1 1 hLipU z₀ x₀
  let z := fun t ↦ (sol t).1
  let x := fun t ↦ (sol t).2
  have hac_U := isACSolution_acSolution hreg one_pos 1 1 hLipU z₀ x₀
  have hac_P : IsACSolution (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) (gradient P) z x := by
    rwa [← hU_eq]
  have hx0_eq : x 0 = x₀ := by simp [x, sol]
  have hz0_eq : z 0 = z₀ := by simp [z, sol]
  have hx0_int : x 0 ∈ interior (piLpStrategySet Ω) := by
    rw [hx0_eq]
    let S : Set (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) := {y | y 0 ∈ Set.Ioo (0 : ℝ) 1}
    have hS_open : IsOpen S := (isOpen_Ioo).preimage (PiLp.continuous_apply 2 _ 0)
    have hS_sub : S ⊆ piLpStrategySet Ω := fun y hy ↦ mem_piLpStrategySet_iff.mpr fun p ↦ by
      fin_cases p; exact Ioo_subset_Icc_self hy
    exact interior_maximal hS_sub hS_open (by change (9 / 20 : ℝ) ∈ Set.Ioo 0 1; norm_num)
  have hxStar_D : xStar ∈ piLpStrategySet D :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ ⟨by norm_num [xStar], by norm_num [xStar]⟩
  have hxStar_mir0 : (1 / 2 : ℝ) = mirrorMap (Ω 0) 1 unitIntervalEntropyQuad (1 / 2) := by
    have hd := hasDerivAt_unitIntervalEntropyQuad (t := 1 / 2) (by norm_num) (by norm_num)
    have hg : gradient unitIntervalEntropyQuad (1 / 2 : ℝ) = 1 / 2 := by
      rw [hd.hasGradientAt'.gradient, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_add]
    simpa only [one_smul, hg] using
      (mirrorMap_smul_gradient isMirrorRegularizerOn_unitIntervalEntropyQuad one_pos
        (show (1 / 2 : ℝ) ∈ Ω 0 by norm_num [Ω]) hd.differentiableAt).symm
  have hxStar_prod : xStar = productMirrorMap Ω 1 ϑ zStar := by
    ext p; exact hxStar_mir0
  have hxStar_mir : xStar = mirrorMap (piLpStrategySet Ω) 1 (productRegularizer ϑ) zStar :=
    hxStar_prod.trans (productMirrorMap_eq_mirrorMap hϑ one_pos one_pos zStar)
  have hxStar_ne : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar) :=
    isNashEquilibriumOn_of_isExactPotentialOn_isMaxOn hpot
      (mem_piLpStrategySet_iff.mpr fun p ↦ intrinsicInterior_subset
        (hD_sub p (mem_piLpStrategySet_iff.mp hxStar_D p)))
      (isMaxOn_iff.mpr fun y _ ↦ by
        dsimp only [P]; rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        nlinarith [sq_nonneg ‖y - xStar‖])
  have hz0_mir0 : (9 / 20 : ℝ) =
      mirrorMap (Ω 0) 1 unitIntervalEntropyQuad (z₀ 0) := by
    have hd := hasDerivAt_unitIntervalEntropyQuad (t := 9 / 20) (by norm_num) (by norm_num)
    have hg : gradient unitIntervalEntropyQuad (9 / 20 : ℝ) = z₀ 0 := by
      rw [hd.hasGradientAt'.gradient]; dsimp only [z₀]; norm_num [sub_eq_add_neg]
    simpa only [one_smul, hg] using
      (mirrorMap_smul_gradient isMirrorRegularizerOn_unitIntervalEntropyQuad one_pos
        (show (9 / 20 : ℝ) ∈ Ω 0 by norm_num [Ω]) hd.differentiableAt).symm
  have hx0_ne : x 0 ≠ xStar := by
    intro heq
    have h0 := congrArg (fun w : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ w 0) (hx0_eq.symm.trans heq)
    norm_num [x₀, xStar] at h0
  let W : ℝ → ℝ := acLyapunov (piLpStrategySet Ω) 1 1 1 (productRegularizer ϑ) P xStar zStar z x
  have hW_ant : ∀ s ≥ 0, W s ≤ W 0 := fun s hs ↦ antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 s)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac_P hxStar_mir
      (hP_diff (x u)).differentiableAt).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac_P hxStar_mir
      (hP_diff (x u)).differentiableAt).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [hP_grad (x u), inner_neg_left, neg_nonpos]; exact real_inner_self_nonneg)
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hW0_le : W 0 ≤ 1 / 80 := by
    have hp : P xStar - P x₀ = 1 / 800 := by
      dsimp only [P]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_mul, neg_neg,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      dsimp only [x₀, xStar]; norm_num [Real.norm_eq_abs, sq_abs]
    have hx0_int0 : (9 / 20 : ℝ) ∈ intrinsicInterior ℝ (Ω 0) := by
      rw [hint_eq]; norm_num
    have hb0 : bregmanDivergence (mirrorConj (Ω 0) 1 unitIntervalEntropyQuad) (z₀ 0) (zStar 0) =
        bregmanDivergence unitIntervalEntropyQuad (1 / 2) (9 / 20) := by
      have h0 : bregmanDivergence (mirrorConj (Ω 0) 1 unitIntervalEntropyQuad) (z₀ 0) (zStar 0) =
          1 * bregmanDivergence unitIntervalEntropyQuad
            (mirrorMap (Ω 0) 1 unitIntervalEntropyQuad (zStar 0))
            (mirrorMap (Ω 0) 1 unitIntervalEntropyQuad (z₀ 0)) :=
        bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence
          isMirrorRegularizerOn_unitIntervalEntropyQuad one_pos (hz0_mir0 ▸ hx0_int0)
          (isSteepRegularizerOn_unitIntervalEntropyQuad.1 _ (hz0_mir0 ▸ hx0_int0)) (zStar 0)
      simpa only [one_mul, zStar, PiLp.toLp_apply, ← hxStar_mir0, ← hz0_mir0] using h0
    have hsm_ub : bregmanDivergence unitIntervalEntropyQuad (1 / 2) (9 / 20) ≤ 9 / 800 := by
      have hub := isSmoothGradientOn_unitIntervalEntropyQuad.bregmanDivergence_le
        (convex_Icc (1 / 4 : ℝ) (3 / 4)) (by norm_num)
        (fun w hw ↦ isSteepRegularizerOn_unitIntervalEntropyQuad.1 w (hD_sub 0 hw))
        (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) by norm_num)
        (show (9 / 20 : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) by norm_num)
      refine hub.trans_eq ?_
      norm_num [Real.norm_eq_abs, sq_abs]
    have hconj : bregmanDivergence (mirrorConj (piLpStrategySet Ω) 1 (productRegularizer ϑ)) z₀
        zStar = bregmanDivergence unitIntervalEntropyQuad (1 / 2) (9 / 20) := by
      rw [bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ one_pos one_pos,
        Fin.sum_univ_one]
      exact hb0
    simp only [W, acLyapunov_apply, inv_one, one_mul, hx0_eq, hz0_eq, hp, hconj]
    linarith
  have htraj : ∀ s ≥ 0, x s ∈ piLpStrategySet D ∧
      productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D ∧ DifferentiableAt ℝ P (x s) := fun s hs ↦ by
    have hWs := (hW_ant s hs).trans hW0_le
    have hdual_nn := bregmanDivergence_mirrorConj_nonneg hreg one_pos (z s) zStar
    have hP_sub : P xStar - P (x s) = (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 := by
      dsimp only [P]; rw [sub_self, norm_zero]; ring
    have hP_nn : 0 ≤ P xStar - P (x s) := hP_sub ▸ by positivity
    have hx_sq : (x s 0 - 1 / 2) ^ 2 ≤ 1 / 40 := by
      have h1 : (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 ≤ W s := by
        simp only [W, acLyapunov_apply, inv_one, one_mul, hP_sub]; linarith
      have h2 : (x s 0 - 1 / 2) ^ 2 = ‖x s - xStar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith
    have hx_D : x s ∈ piLpStrategySet D := mem_piLpStrategySet_iff.mpr fun p ↦ by
      obtain rfl : p = 0 := Fin.eq_zero p
      exact ⟨by nlinarith, by nlinarith⟩
    have hy_sq : (productMirrorMap Ω 1 ϑ (z s) 0 - 1 / 2) ^ 2 ≤ 1 / 40 := by
      have hdual_ub : bregmanDivergence (mirrorConj (piLpStrategySet Ω) 1 (productRegularizer ϑ))
          (z s) zStar ≤ 1 / 80 := by
        have h1 : bregmanDivergence (mirrorConj (piLpStrategySet Ω) 1 (productRegularizer ϑ))
            (z s) zStar ≤ W s := by
          simp only [W, acLyapunov_apply, inv_one, one_mul]; linarith
        exact h1.trans hWs
      have hbd := half_mul_norm_mirrorMap_sub_sq_le_bregmanDivergence_mirrorConj hreg one_pos
        (z s) zStar
      rw [one_mul, ← hxStar_mir, ← productMirrorMap_eq_mirrorMap hϑ one_pos one_pos (z s)] at hbd
      have h2 : (productMirrorMap Ω 1 ϑ (z s) 0 - 1 / 2) ^ 2 =
          ‖productMirrorMap Ω 1 ϑ (z s) - xStar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith
    have hy_D : productMirrorMap Ω 1 ϑ (z s) ∈ piLpStrategySet D :=
      mem_piLpStrategySet_iff.mpr fun p ↦ by
        obtain rfl : p = 0 := Fin.eq_zero p
        exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hx_D, hy_D, (hP_diff (x s)).differentiableAt⟩
  refine ⟨sol, hx0_eq, hx0_ne, hx0_int, hϑ, hsteep, hD, hD_sub, hsmooth, hpot, hP_rel, hac_U,
    hxStar_D, hxStar_prod, hxStar_ne, (hP_diff xStar).differentiableAt, htraj, ?_⟩
  exact ac_playerGame_tendsto_coupled_exponential_of_isExactPotentialOn_of_isSteepRegularizerOn hϑ
    one_pos hsteep hD hD_sub (by norm_num) hsmooth hpot hP_rel hac_U one_pos one_pos one_pos
    hx0_int hxStar_D hxStar_prod hxStar_ne (hP_diff xStar).differentiableAt htraj

end SteepPlayerGameWitnesses

end Papers.arxiv_2011_10682

end
