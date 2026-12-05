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

public import Papers.arxiv_2011_10682.ActorCriticDynamics
public import Papers.arxiv_2011_10682.MirrorBregmanAndSteepness
public import Papers.arxiv_2011_10682.MirrorRegularizerExamples
public import Papers.arxiv_2011_10682.RelativeConcavePotential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall

/-!
# Actor-Critic Convergence Rates and Asymptotic Convergence on Hilbert Spaces

Lyapunov stability, convergence rates, and asymptotic convergence for continuous-time Actor-Critic
(AC) dynamics on real inner product and Hilbert spaces with relatively strongly concave potentials,
under standard Lean axioms:

1. **Lyapunov functionals**: `acLyapunov`, `acFenchelLyapunov`, `acCoupledLyapunov`,
   `acCoupledRate`, and nonnegativity (`acCoupledLyapunov_nonneg`).
2. **Single-space rates and `Tendsto` convergence**: guarded exact rate
   (`ac_convergence_relative_sc_guarded`, `ac_tendsto_of_guarded`, and smoothness-free steep
   counterpart `ac_convergence_relative_sc_guarded_of_isSteepRegularizerOn`), unconditional
   Lyapunov monotonicity (`ac_lyapunov_nonincreasing` and steep variant), unconditional coupled
   exponential decay on smooth convex subdomains (`ac_convergence_coupled_exponential`,
   `ac_tendsto_coupled_exponential`, subdomain-smooth steep variants), and a non-singleton entropic
   simplex witness (`ac_steep_negEntropy_coupled_witness`).

Multi-player `PiLp 2 E` potential-game corollaries are in
`Papers.arxiv_2011_10682.ActorCriticPotentialGames`, and the Note 3 counterexample is in
`Papers.arxiv_2011_10682.ActorCriticCounterexample`.

## Main declarations

- `Papers.arxiv_2011_10682.acLyapunov`, `Papers.arxiv_2011_10682.acFenchelLyapunov`,
  `Papers.arxiv_2011_10682.acCoupledLyapunov`, `Papers.arxiv_2011_10682.acCoupledRate`,
  `Papers.arxiv_2011_10682.acCoupledLyapunov_nonneg`.
- `Papers.arxiv_2011_10682.ac_lyapunov_nonincreasing`,
  `Papers.arxiv_2011_10682.ac_lyapunov_nonincreasing_of_isSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.ac_convergence_relative_sc_guarded`,
  `Papers.arxiv_2011_10682.ac_convergence_relative_sc_guarded_of_isSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.ac_tendsto_of_guarded`,
  `Papers.arxiv_2011_10682.ac_convergence_coupled_exponential`,
  `Papers.arxiv_2011_10682.ac_tendsto_coupled_exponential`,
  `Papers.arxiv_2011_10682.ac_convergence_coupled_exponential_of_isSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.ac_tendsto_coupled_exponential_of_isSteepRegularizerOn`,
  `Papers.arxiv_2011_10682.ac_steep_negEntropy_coupled_witness`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Theorem 5.5 and Equations (5.2)–(5.4).

## Formalization notes

- **Formalization Note 3 (Theorem 5.5, lines 542–559 & 797–821)**: The source
  omits the comparison guard `D_{ψ_ε⋆}(z s, zStar) ≤ ε * D_h(xStar, x s)`. We formalize the
  guarded exact theorem (`ac_convergence_relative_sc_guarded`), unconditional monotonicity
  (`ac_lyapunov_nonincreasing`), and unconditional coupled exponential convergence on smooth convex
  subdomains (`ac_convergence_coupled_exponential`). See `ActorCriticCounterexample` for the
  refutation.
-/

public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Set
open scoped NNReal Topology

/-! ### Section 2: Lyapunov Functionals, Grönwall Adapter, and Single-Space Convergence Rates -/

section ACLyapunov

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Standard AC Lyapunov `W(s) = r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * D_{ψ_ε⋆}(z s, zStar)`. -/
@[expose] noncomputable def acLyapunov (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar zStar : F)
    (z x : ℝ → F) (s : ℝ) : ℝ :=
  r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar

/-- Definitional equality for `Papers.arxiv_2011_10682.acLyapunov`. -/
theorem acLyapunov_def (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar zStar : F)
    (z x : ℝ → F) (s : ℝ) : acLyapunov Ω ε γ r h P xStar zStar z x s =
      r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar := rfl

/-- Evaluation of `Papers.arxiv_2011_10682.acLyapunov`. -/
@[simp, grind =]
theorem acLyapunov_apply (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar zStar : F)
    (z x : ℝ → F) (s : ℝ) : acLyapunov Ω ε γ r h P xStar zStar z x s =
      r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar := rfl

/-- Fenchel–Young energy
`G(s) = r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * (ψ_ε⋆(z s) + ε * h (x s) - ⟪x s, z s⟫)`. -/
@[expose] noncomputable def acFenchelLyapunov (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar : F)
    (z x : ℝ → F) (s : ℝ) : ℝ :=
  r⁻¹ * (P xStar - P (x s)) +
    γ⁻¹ * (mirrorConj Ω ε h (z s) + ε * h (x s) - inner ℝ (x s) (z s))

/-- Definitional equality for `Papers.arxiv_2011_10682.acFenchelLyapunov`. -/
theorem acFenchelLyapunov_def (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar : F)
    (z x : ℝ → F) (s : ℝ) : acFenchelLyapunov Ω ε γ r h P xStar z x s = r⁻¹ * (P xStar - P (x s)) +
      γ⁻¹ * (mirrorConj Ω ε h (z s) + ε * h (x s) - inner ℝ (x s) (z s)) := rfl

/-- Evaluation of `Papers.arxiv_2011_10682.acFenchelLyapunov`. -/
@[simp, grind =]
theorem acFenchelLyapunov_apply (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar : F)
    (z x : ℝ → F) (s : ℝ) : acFenchelLyapunov Ω ε γ r h P xStar z x s = r⁻¹ * (P xStar - P (x s)) +
      γ⁻¹ * (mirrorConj Ω ε h (z s) + ε * h (x s) - inner ℝ (x s) (z s)) := rfl

/-- Coupled Fenchel–Young Actor-Critic Lyapunov functional `L(s) = W(s) + G(s)`. -/
@[expose] noncomputable def acCoupledLyapunov (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ)
    (xStar zStar : F) (z x : ℝ → F) (s : ℝ) : ℝ :=
  acLyapunov Ω ε γ r h P xStar zStar z x s + acFenchelLyapunov Ω ε γ r h P xStar z x s

/-- Definitional equality for `Papers.arxiv_2011_10682.acCoupledLyapunov`. -/
theorem acCoupledLyapunov_def (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar zStar : F)
    (z x : ℝ → F) (s : ℝ) : acCoupledLyapunov Ω ε γ r h P xStar zStar z x s =
      acLyapunov Ω ε γ r h P xStar zStar z x s + acFenchelLyapunov Ω ε γ r h P xStar z x s := rfl

/-- Evaluation of `Papers.arxiv_2011_10682.acCoupledLyapunov`. -/
@[simp, grind =]
theorem acCoupledLyapunov_apply (Ω : Set F) (ε γ r : ℝ) (h P : F → ℝ) (xStar zStar : F)
    (z x : ℝ → F) (s : ℝ) : acCoupledLyapunov Ω ε γ r h P xStar zStar z x s =
      acLyapunov Ω ε γ r h P xStar zStar z x s + acFenchelLyapunov Ω ε γ r h P xStar z x s := rfl

/-- Nonnegativity of `acCoupledLyapunov` when `x s ∈ Ω` and `P (x s) ≤ P xStar`. -/
theorem acCoupledLyapunov_nonneg [CompleteSpace F] {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) (hγ : 0 < γ)
    {xStar zStar : F} {z x : ℝ → F} {s : ℝ} (hx_mem : x s ∈ Ω) (hP_le : P (x s) ≤ P xStar) :
    0 ≤ acCoupledLyapunov Ω ε γ r h P xStar zStar z x s := by
  simp only [acCoupledLyapunov_apply, acLyapunov_apply, acFenchelLyapunov_apply]
  have h1 : 0 ≤ P xStar - P (x s) := sub_nonneg.mpr hP_le
  have h2 := bregmanDivergence_mirrorConj_nonneg hreg hε (z s) zStar
  have h3 : 0 ≤ mirrorConj Ω ε h (z s) + ε * h (x s) - inner ℝ (x s) (z s) := by
    linarith [le_mirrorConj hreg hε (z s) hx_mem]
  positivity

/-- Coupled exponential decay rate `min (r / 2) (min (γ * η * ρ / (2 * ε * ℓ)) (r * ρ / (ℓ + ρ)))`
for `acCoupledLyapunov`. -/
@[expose] noncomputable def acCoupledRate (ε γ r η ρ ℓ : ℝ) : ℝ :=
  min (r / 2) (min (γ * η * ρ / (2 * ε * ℓ)) (r * ρ / (ℓ + ρ)))

/-- Definitional equality for `Papers.arxiv_2011_10682.acCoupledRate`. -/
theorem acCoupledRate_def (ε γ r η ρ ℓ : ℝ) :
    acCoupledRate ε γ r η ρ ℓ =
      min (r / 2) (min (γ * η * ρ / (2 * ε * ℓ)) (r * ρ / (ℓ + ρ))) := rfl

private lemma le_mul_exp_of_hasDerivAt_le_neg_mul_Icc {g g' : ℝ → ℝ} {t lam : ℝ}
    (ht : 0 ≤ t) (hg : ∀ s ∈ Icc 0 t, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Icc 0 t, g' s ≤ -lam * g s) : g t ≤ g 0 * Real.exp (-(lam * t)) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := g) (f' := g') (δ := g 0) (K := -lam)
    (ε := 0) (a := 0) (b := t) (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs r hr ↦ (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun s hs ↦ by linarith [hle s (Ico_subset_Icc_self hs)]) t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero, neg_mul] using h

section ConvergenceRates

variable [CompleteSpace F]

private lemma hasDerivAt_pot_and_mirrorConj {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) {z x : ℝ → F} {s : ℝ}
    (hz : HasDerivAt z (γ • gradient P (x s)) s)
    (hx : HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    (xStar : F) (hP_diff : DifferentiableAt ℝ P (x s)) :
    HasDerivAt (fun u : ℝ ↦ r⁻¹ * (P xStar - P (x u)))
        (-inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s)) s ∧
      HasDerivAt (fun u : ℝ ↦ mirrorConj Ω ε h (z u))
        (γ * inner ℝ (mirrorMap Ω ε h (z s)) (gradient P (x s))) s := by
  have hPx : HasDerivAt (fun u : ℝ ↦ P (x u))
      (r * inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s)) s := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
      using hP_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hx
  refine ⟨?_, ?_⟩
  · convert ((hasDerivAt_const s (P xStar)).sub hPx).const_mul r⁻¹ using 1
    field_simp [hr.ne']; ring
  · simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
      using (hasFDerivAt_mirrorConj hreg hε (z s)).comp_hasDerivAt s hz

private lemma hasDerivAt_acLyapunov_at {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) (hγ : 0 < γ)
    {z x : ℝ → F} {s : ℝ} (hz : HasDerivAt z (γ • gradient P (x s)) s)
    (hx : HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    {xStar zStar : F} (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hP_diff : DifferentiableAt ℝ P (x s)) :
    HasDerivAt (acLyapunov Ω ε γ r h P xStar zStar z x)
      (inner ℝ (gradient P (x s)) (x s - xStar)) s := by
  obtain ⟨hterm1, hconj⟩ := hasDerivAt_pot_and_mirrorConj hreg hε hr hz hx xStar hP_diff
  have hlin : HasDerivAt (fun u : ℝ ↦ fderiv ℝ (mirrorConj Ω ε h) zStar (z u - zStar))
      (γ * inner ℝ xStar (gradient P (x s))) s := by
    have hcomp := (fderiv ℝ (mirrorConj Ω ε h) zStar).hasFDerivAt.comp_hasDerivAt s
      (hz.sub_const zStar)
    have heq : (fderiv ℝ (mirrorConj Ω ε h) zStar) (γ • gradient P (x s)) =
        γ * inner ℝ xStar (gradient P (x s)) := by
      rw [(hasFDerivAt_mirrorConj hreg hε zStar).fderiv, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_right, hxStar_eq]
    exact heq ▸ hcomp
  have hterm2 : HasDerivAt (fun u : ℝ ↦ γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z u) zStar)
      (inner ℝ (mirrorMap Ω ε h (z s) - xStar) (gradient P (x s))) s := by
    rw [show (fun u : ℝ ↦ γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z u) zStar) =
        fun u : ℝ ↦ γ⁻¹ * (mirrorConj Ω ε h (z u) - mirrorConj Ω ε h zStar -
          fderiv ℝ (mirrorConj Ω ε h) zStar (z u - zStar)) from
      funext fun u ↦ by rw [bregmanDivergence_def]]
    convert ((hconj.sub_const (mirrorConj Ω ε h zStar)).sub hlin).const_mul γ⁻¹ using 1
    rw [inner_sub_left]; field_simp [hγ.ne']
  refine (show HasDerivAt (acLyapunov Ω ε γ r h P xStar zStar z x)
      (-inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s) +
        inner ℝ (mirrorMap Ω ε h (z s) - xStar) (gradient P (x s))) s from
    hterm1.add hterm2).congr_deriv ?_
  rw [show -inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s) =
      inner ℝ (x s - mirrorMap Ω ε h (z s)) (gradient P (x s)) by
        rw [real_inner_comm, ← inner_neg_left, neg_sub],
    ← inner_add_left, real_inner_comm]
  congr 1; abel

/-- Time derivative of `acLyapunov` along any AC trajectory `(z, x)` of `gradient P` whenever
`xStar = mirrorMap Ω ε h zStar`: `(acLyapunov ...)' s = ⟪gradient P (x s), x s - xStar⟫`. -/
theorem hasDerivAt_acLyapunov {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) (hγ : 0 < γ)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    {xStar zStar : F} (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    {s : ℝ} (hP_diff : DifferentiableAt ℝ P (x s)) :
    HasDerivAt (acLyapunov Ω ε γ r h P xStar zStar z x)
      (inner ℝ (gradient P (x s)) (x s - xStar)) s :=
  hasDerivAt_acLyapunov_at hreg hε hr hγ (hac.hasDerivAt_z s) (hac.hasDerivAt_x s) hxStar_eq
    hP_diff

private lemma acLyapunov_deriv_le_at {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} {s : ℝ} (hz : HasDerivAt z (γ • gradient P (x s)) s)
    (hx : HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (hs_mem : x s ∈ Ω ∩ D) (hs_Pdiff : DifferentiableAt ℝ P (x s))
    (hs_hdiff : DifferentiableAt ℝ h (x s)) :
    HasDerivAt (acLyapunov Ω ε γ r h P xStar zStar z x)
        (inner ℝ (gradient P (x s)) (x s - xStar)) s ∧
      inner ℝ (gradient P (x s)) (x s - xStar) ≤
        -(P xStar - P (x s)) - η * bregmanDivergence h xStar (x s) ∧
      -(P xStar - P (x s)) - η * bregmanDivergence h xStar (x s) ≤ 0 := by
  refine ⟨hasDerivAt_acLyapunov_at hreg hε hr hγ hz hx hxStar_eq hs_Pdiff, ?_, ?_⟩
  · have := hP.2 xStar hxStar.2 (x s) hs_mem.2
    have : inner ℝ (gradient P (x s)) (x s - xStar) =
        -inner ℝ (gradient P (x s)) (xStar - x s) := by
      rw [show x s - xStar = -(xStar - x s) by abel, inner_neg_right]
    linarith
  · have := hP.mul_bregmanDivergence_le_sub hs_mem.2 hxStar.2 (hopt (x s) hs_mem.1)
    have := bregmanDivergence_nonneg_of_convexOn hreg.convexOn hs_mem.1 hxStar.1 hxStar_hdiff
    have := bregmanDivergence_nonneg_of_convexOn hreg.convexOn hxStar.1 hs_mem.1 hs_hdiff
    linarith [mul_nonneg hP.1.le ‹0 ≤ bregmanDivergence h xStar (x s)›,
      mul_nonneg hP.1.le ‹0 ≤ bregmanDivergence h (x s) xStar›]

/-- Pointwise derivative inequality `W'(s) ≤ -(P xStar - P (x s)) - η * D_h(xStar, x s) ≤ 0`. -/
theorem acLyapunov_deriv_le {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {s : ℝ} (hs_mem : x s ∈ Ω ∩ D) (hs_Pdiff : DifferentiableAt ℝ P (x s))
    (hs_hdiff : DifferentiableAt ℝ h (x s)) :
    HasDerivAt (acLyapunov Ω ε γ r h P xStar zStar z x)
        (inner ℝ (gradient P (x s)) (x s - xStar)) s ∧
      inner ℝ (gradient P (x s)) (x s - xStar) ≤
        -(P xStar - P (x s)) - η * bregmanDivergence h xStar (x s) ∧
      -(P xStar - P (x s)) - η * bregmanDivergence h xStar (x s) ≤ 0 :=
  acLyapunov_deriv_le_at hreg hP (hac.hasDerivAt_z s) (hac.hasDerivAt_x s) hr hγ hε hxStar
    hxStar_eq hxStar_hdiff hopt hs_mem hs_Pdiff hs_hdiff

private lemma bregman_and_norm_le_of_sub_le {Ω D : Set F} {ρ η : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {xt xStar : F} (hxt : xt ∈ Ω ∩ D) (hxStar : xStar ∈ Ω ∩ D)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : inner ℝ (gradient P xStar) (xt - xStar) ≤ 0) {B : ℝ} (hB : P xStar - P xt ≤ B) :
    bregmanDivergence h xt xStar ≤ η⁻¹ * B ∧ ‖xStar - xt‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * B := by
  have hb : bregmanDivergence h xt xStar ≤ η⁻¹ * B := by
    have hm := mul_le_mul_of_nonneg_left
      ((hP.mul_bregmanDivergence_le_sub hxt.2 hxStar.2 hopt).trans hB) (inv_nonneg.mpr hP.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hP.1.ne', one_mul] at hm
  have he : ‖xStar - xt‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * B := by
    have hsc := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
      hreg.strongConvexOn hxt.1 hxStar.1 hxStar_hdiff
    rw [norm_sub_rev xt xStar] at hsc
    convert mul_le_mul_of_nonneg_left (hsc.trans hb)
      (mul_nonneg two_pos.le (inv_nonneg.mpr hreg.rho_pos.le)) using 1
    · field_simp [hreg.rho_pos.ne']
    · rw [mul_inv]; ring
  exact ⟨hb, he⟩

/-- **Part B (Unconditional Lyapunov non-increasing bound)**: without `η * γ / r < ε` and without
any dual-to-primal comparison hypothesis, `acLyapunov` is non-increasing on `[0, t]`. -/
theorem ac_lyapunov_nonincreasing {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t, x s ∈ Ω ∩ D ∧ DifferentiableAt ℝ P (x s) ∧ DifferentiableAt ℝ h (x s)) :
    acLyapunov Ω ε γ r h P xStar zStar z x t ≤ acLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar ∧
      bregmanDivergence h (x t) xStar ≤
        η⁻¹ * (P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ *
        (P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar) := by
  let W : ℝ → ℝ := acLyapunov Ω ε γ r h P xStar zStar z x
  have hW_d : ∀ s ∈ Icc 0 t, HasDerivAt W (inner ℝ (gradient P (x s)) (x s - xStar)) s :=
    fun s hs ↦ (acLyapunov_deriv_le hreg hP hac hr hγ hε hxStar hxStar_eq hxStar_hdiff hopt
      (htraj s hs).1 (htraj s hs).2.1 (htraj s hs).2.2).1
  have hWt : W t ≤ W 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hW_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hW_d s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      have hbd := acLyapunov_deriv_le hreg hP hac hr hγ hε hxStar hxStar_eq hxStar_hdiff hopt
        (htraj s (interior_subset hs)).1 (htraj s (interior_subset hs)).2.1
        (htraj s (interior_subset hs)).2.2
      exact hbd.2.1.trans hbd.2.2) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hP_bd : P xStar - P (x t) ≤
      P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar := by
    have h1 : r⁻¹ * (P xStar - P (x t)) ≤ W t := by
      simp only [W, acLyapunov_apply]
      linarith [mul_nonneg (inv_nonneg.mpr hγ.le)
        (bregmanDivergence_mirrorConj_nonneg hreg hε (z t) zStar)]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hWt) hr.le
    have hmul : r * W 0 =
        P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar := by
      simp only [W, acLyapunov_apply]; field_simp [hr.ne']
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, hmul] at h2; exact h2
  have hxt_mem := (htraj t ⟨ht, le_rfl⟩).1
  obtain ⟨hb, he⟩ := bregman_and_norm_le_of_sub_le hreg hP hxt_mem hxStar hxStar_hdiff
    (hopt (x t) hxt_mem.1) hP_bd
  exact ⟨hWt, hP_bd, hb, he⟩

/-- Closed-interval `[0, t]` guarded Actor-Critic convergence rate from pointwise `HasDerivAt`
assumptions on `z` and `x`. -/
theorem ac_convergence_relative_sc_guarded_Icc {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} {t : ℝ}
    (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (γ • gradient P (x s)) s)
    (hx_deriv : ∀ s ∈ Icc 0 t, HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (ht : 0 ≤ t) (htraj : ∀ s ∈ Icc 0 t, x s ∈ Ω ∩ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ∈ Icc 0 t,
      bregmanDivergence (mirrorConj Ω ε h) (z s) zStar ≤ ε * bregmanDivergence h xStar (x s)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      bregmanDivergence h (x t) xStar ≤ η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) := by
  let W : ℝ → ℝ := acLyapunov Ω ε γ r h P xStar zStar z x
  let lam : ℝ := γ * η * ε⁻¹
  have hW_le : ∀ s ∈ Icc 0 t, inner ℝ (gradient P (x s)) (x s - xStar) ≤ -lam * W s := fun s hs ↦ by
    have hsc := hP.2 xStar hxStar.2 (x s) (htraj s hs).1.2
    have hneg : inner ℝ (gradient P (x s)) (x s - xStar) =
        -inner ℝ (gradient P (x s)) (xStar - x s) := by
      rw [show x s - xStar = -(xStar - x s) by abel, inner_neg_right]
    have hP_nn : 0 ≤ P xStar - P (x s) := (mul_nonneg hP.1.le
      (bregmanDivergence_nonneg_of_convexOn hreg.convexOn (htraj s hs).1.1 hxStar.1
        hxStar_hdiff)).trans (hP.mul_bregmanDivergence_le_sub (htraj s hs).1.2 hxStar.2
          (hopt (x s) (htraj s hs).1.1))
    have hterm1 := mul_le_mul_of_nonneg_right (show lam * r⁻¹ ≤ 1 by
      dsimp only [lam]; rw [show γ * η * ε⁻¹ * r⁻¹ = (η * γ / r) / ε by ring, div_le_one hε]
      exact hstep.le) hP_nn
    have hterm2 := mul_le_mul_of_nonneg_left (hcomp s hs) (div_nonneg hP.1.le hε.le)
    rw [show η / ε * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar =
        (lam * γ⁻¹) * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar by
        dsimp only [lam]; field_simp [hγ.ne', hε.ne'],
      show η / ε * (ε * bregmanDivergence h xStar (x s)) = η * bregmanDivergence h xStar (x s) by
        field_simp [hε.ne']] at hterm2
    have hW_eq : -lam * W s = -(lam * r⁻¹) * (P xStar - P (x s)) -
        (lam * γ⁻¹) * bregmanDivergence (mirrorConj Ω ε h) (z s) zStar := by
      simp only [W, acLyapunov_apply]; ring
    linarith
  have hgron := le_mul_exp_of_hasDerivAt_le_neg_mul_Icc ht
    (fun s hs ↦ hasDerivAt_acLyapunov_at hreg hε hr hγ (hz_deriv s hs) (hx_deriv s hs)
      hxStar_eq (htraj s hs).2) hW_le
  have hW0 : r * W 0 ≤ P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0) := by
    have := mul_le_mul_of_nonneg_left (hcomp 0 ⟨le_rfl, ht⟩)
      (mul_nonneg hr.le (inv_nonneg.mpr hγ.le))
    have hr_mul : r * W 0 =
        P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar := by
      simp only [W, acLyapunov_apply]; field_simp [hr.ne']
    linarith
  have hP_bd : P xStar - P (x t) ≤ Real.exp (-(lam * t)) *
      (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) := by
    have h1 : r⁻¹ * (P xStar - P (x t)) ≤ W t := by
      simp only [W, acLyapunov_apply]
      linarith [mul_nonneg (inv_nonneg.mpr hγ.le)
        (bregmanDivergence_mirrorConj_nonneg hreg hε (z t) zStar)]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hgron) hr.le
    have := mul_le_mul_of_nonneg_left hW0 (Real.exp_pos (-(lam * t))).le
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2; linarith
  have hxt_mem := (htraj t ⟨ht, le_rfl⟩).1
  obtain ⟨hb, he⟩ := bregman_and_norm_le_of_sub_le hreg hP hxt_mem hxStar hxStar_hdiff
    (hopt (x t) hxt_mem.1) hP_bd
  exact ⟨hP_bd, by convert hb using 1; ring, by convert he using 1; ring⟩

/-- Guarded exact Actor-Critic exponential convergence rate: under `η * γ / r < ε` and the
dual-primal Bregman comparison guard `D_{ψ_ε⋆}(z s, zStar) ≤ ε * D_h(xStar, x s)` along `[0, t]`,
the potential gap, primal Bregman divergence, and squared-norm error decay at rate
`γ * η * ε⁻¹`. -/
theorem ac_convergence_relative_sc_guarded {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (htraj : ∀ s ∈ Icc 0 t, x s ∈ Ω ∩ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ∈ Icc 0 t,
      bregmanDivergence (mirrorConj Ω ε h) (z s) zStar ≤ ε * bregmanDivergence h xStar (x s)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      bregmanDivergence h (x t) xStar ≤ η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) :=
  ac_convergence_relative_sc_guarded_Icc hreg hP (fun s _ ↦ hac.hasDerivAt_z s)
    (fun s _ ↦ hac.hasDerivAt_x s) hr hγ hε hstep hxStar hxStar_eq hxStar_hdiff hopt ht
    htraj hcomp

private lemma hasDerivAt_acFenchelLyapunov_at {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) (hγ : 0 < γ)
    {z x : ℝ → F} {s : ℝ} (hz : HasDerivAt z (γ • gradient P (x s)) s)
    (hx : HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    {xStar : F} (hx_mem : x s ∈ Ω)
    (hx_Pdiff : DifferentiableAt ℝ P (x s)) (hx_hdiff : DifferentiableAt ℝ h (x s))
    (hxhat_int : mirrorMap Ω ε h (z s) ∈ intrinsicInterior ℝ Ω)
    (hxhat_hdiff : DifferentiableAt ℝ h (mirrorMap Ω ε h (z s))) :
    HasDerivAt (acFenchelLyapunov Ω ε γ r h P xStar z x)
      (-γ⁻¹ * r * ε *
        (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
          bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s))) s := by
  obtain ⟨hterm1, hconj⟩ := hasDerivAt_pot_and_mirrorConj hreg hε hr hz hx xStar hx_Pdiff
  have hhx : HasDerivAt (fun u : ℝ ↦ ε * h (x u))
      (ε * r * inner ℝ (gradient h (x s)) (mirrorMap Ω ε h (z s) - x s)) s := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      mul_assoc] using (hx_hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hx).const_mul ε
  have hxz : HasDerivAt (fun u : ℝ ↦ inner ℝ (x u) (z u))
      (r * inner ℝ (mirrorMap Ω ε h (z s) - x s) (z s) +
        γ * inner ℝ (x s) (gradient P (x s))) s := by
    convert HasDerivAt.inner ℝ hx hz using 1
    rw [real_inner_smul_right, real_inner_smul_left]; ring
  have hsum : HasDerivAt (acFenchelLyapunov Ω ε γ r h P xStar z x)
      (-inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s) +
        γ⁻¹ * (γ * inner ℝ (mirrorMap Ω ε h (z s)) (gradient P (x s)) +
          ε * r * inner ℝ (gradient h (x s)) (mirrorMap Ω ε h (z s) - x s) -
          (r * inner ℝ (mirrorMap Ω ε h (z s) - x s) (z s) +
            γ * inner ℝ (x s) (gradient P (x s))))) s := by
    change HasDerivAt (fun u : ℝ ↦ r⁻¹ * (P xStar - P (x u)) +
      γ⁻¹ * (mirrorConj Ω ε h (z u) + ε * h (x u) - inner ℝ (x u) (z u))) _ s
    exact hterm1.add (((hconj.add hhx).sub hxz).const_mul γ⁻¹)
  refine hsum.congr_deriv ?_
  have h_orth := inner_sub_smul_gradient_mirrorMap_eq_zero_of_mem_intrinsicInterior
    hreg hε hxhat_int hxhat_hdiff hx_mem
  have hz_eq : inner ℝ (mirrorMap Ω ε h (z s) - x s) (z s) =
      ε * inner ℝ (gradient h (mirrorMap Ω ε h (z s))) (mirrorMap Ω ε h (z s) - x s) := by
    have h1 : inner ℝ (z s - ε • gradient h (mirrorMap Ω ε h (z s)))
        (mirrorMap Ω ε h (z s) - x s) = 0 := by
      rw [show mirrorMap Ω ε h (z s) - x s = -(x s - mirrorMap Ω ε h (z s)) by abel,
        inner_neg_right, h_orth, neg_zero]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm _ (z s)] at h1; linarith
  have hinner_eq : inner ℝ (gradient h (x s)) (mirrorMap Ω ε h (z s) - x s) -
      inner ℝ (gradient h (mirrorMap Ω ε h (z s))) (mirrorMap Ω ε h (z s) - x s) =
      -(bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
        bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s)) := by
    rw [real_inner_comm (mirrorMap Ω ε h (z s) - x s) (gradient h (x s)),
      real_inner_comm (mirrorMap Ω ε h (z s) - x s) (gradient h (mirrorMap Ω ε h (z s))),
      ← inner_sub_right, show mirrorMap Ω ε h (z s) - x s = -(x s - mirrorMap Ω ε h (z s)) by abel,
      inner_neg_left, bregmanDivergence_add_symm_eq_inner_gradient hx_hdiff hxhat_hdiff]
  have hcancel : -inner ℝ (gradient P (x s)) (mirrorMap Ω ε h (z s) - x s) +
      γ⁻¹ * (γ * inner ℝ (mirrorMap Ω ε h (z s)) (gradient P (x s)) -
        γ * inner ℝ (x s) (gradient P (x s))) = 0 := by
    rw [real_inner_comm (gradient P (x s)) _, inner_sub_right,
      real_inner_comm (x s) (gradient P (x s))]; field_simp [hγ.ne']; ring
  rw [hz_eq]
  calc _ = γ⁻¹ * (ε * r * (inner ℝ (gradient h (x s)) (mirrorMap Ω ε h (z s) - x s) -
          inner ℝ (gradient h (mirrorMap Ω ε h (z s))) (mirrorMap Ω ε h (z s) - x s))) := by
        linarith [hcancel]
    _ = -γ⁻¹ * r * ε * (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
          bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s)) := by rw [hinner_eq]; ring

/-- Time derivative of `acFenchelLyapunov` when `mirrorMap Ω ε h (z s) ∈ intrinsicInterior ℝ Ω`
and `h` is differentiable at `x s` and `mirrorMap Ω ε h (z s)`. -/
theorem hasDerivAt_acFenchelLyapunov {Ω : Set F} {ρ ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hε : 0 < ε) (hr : 0 < r) (hγ : 0 < γ)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    {xStar : F} {s : ℝ} (hx_mem : x s ∈ Ω)
    (hx_Pdiff : DifferentiableAt ℝ P (x s)) (hx_hdiff : DifferentiableAt ℝ h (x s))
    (hxhat_int : mirrorMap Ω ε h (z s) ∈ intrinsicInterior ℝ Ω)
    (hxhat_hdiff : DifferentiableAt ℝ h (mirrorMap Ω ε h (z s))) :
    HasDerivAt (acFenchelLyapunov Ω ε γ r h P xStar z x)
      (-γ⁻¹ * r * ε *
        (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
          bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s))) s :=
  hasDerivAt_acFenchelLyapunov_at hreg hε hr hγ (hac.hasDerivAt_z s) (hac.hasDerivAt_x s)
    hx_mem hx_Pdiff hx_hdiff hxhat_int hxhat_hdiff

private lemma acCoupledLyapunov_deriv_le_at {Ω D : Set F} {ρ ℓ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hD : Convex ℝ D)
    (hh_diff : ∀ w ∈ D, DifferentiableAt ℝ h w) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P) {z x : ℝ → F} {s : ℝ}
    (hz : HasDerivAt z (γ • gradient P (x s)) s)
    (hx : HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (hs_mem : x s ∈ Ω ∩ D) (hs_hat : mirrorMap Ω ε h (z s) ∈ D ∩ intrinsicInterior ℝ Ω)
    (hs_Pdiff : DifferentiableAt ℝ P (x s)) :
    let β := min (r / 2) (min (γ * η * ρ / (2 * ε * ℓ)) (r * ρ / (ℓ + ρ)))
    let L' := inner ℝ (gradient P (x s)) (x s - xStar) -
      γ⁻¹ * r * ε * (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
        bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s))
    0 < β ∧ HasDerivAt (acCoupledLyapunov Ω ε γ r h P xStar zStar z x) L' s ∧
      L' ≤ -β * acCoupledLyapunov Ω ε γ r h P xStar zStar z x s := by
  intro β L'
  have hη_pos : 0 < η := hP.1; have hρ_pos : 0 < ρ := hreg.rho_pos
  have hβ_pos : 0 < β := lt_min (half_pos hr)
    (lt_min (div_pos (mul_pos (mul_pos hγ hη_pos) hρ_pos) (mul_pos (mul_pos two_pos hε) hℓ))
      (div_pos (mul_pos hr hρ_pos) (add_pos hℓ hρ_pos)))
  have hx_hdiff := hh_diff (x s) hs_mem.2
  have hxStar_hdiff := hh_diff xStar hxStar.2
  have hxhat_hdiff := hh_diff (mirrorMap Ω ε h (z s)) hs_hat.1
  have hW := acLyapunov_deriv_le_at hreg hP hz hx hr hγ hε hxStar hxStar_eq hxStar_hdiff hopt
    hs_mem hs_Pdiff hx_hdiff
  have hG := hasDerivAt_acFenchelLyapunov_at (xStar := xStar) hreg hε hr hγ hz hx hs_mem.1
    hs_Pdiff hx_hdiff hs_hat.2 hxhat_hdiff
  have hL_deriv : HasDerivAt (acCoupledLyapunov Ω ε γ r h P xStar zStar z x) L' s :=
    (hW.1.add hG).congr_deriv (by dsimp only [L']; ring)
  set xhat := mirrorMap Ω ε h (z s); have hxhat_Ω : xhat ∈ Ω := mirrorMap_mem hreg hε (z s)
  have hdual_eq : bregmanDivergence (mirrorConj Ω ε h) (z s) zStar =
      ε * bregmanDivergence h xStar xhat :=
    hxStar_eq ▸
      bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence hreg hε hs_hat.2 hxhat_hdiff zStar
  have hgap_eq : mirrorConj Ω ε h (z s) + ε * h (x s) - inner ℝ (x s) (z s) =
      ε * bregmanDivergence h (x s) xhat := by
    rw [mirrorConj_eq hreg hε (z s), bregmanDivergence_eq_inner_gradient hxhat_hdiff (x s)]
    have h_orth := inner_sub_smul_gradient_mirrorMap_eq_zero_of_mem_intrinsicInterior
      hreg hε hs_hat.2 hxhat_hdiff hs_mem.1
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm _ (z s)] at h_orth
    have : inner ℝ xhat (z s) - inner ℝ (x s) (z s) = -inner ℝ (x s - xhat) (z s) := by
      rw [inner_sub_left]; ring
    linarith
  have hL_eq : acCoupledLyapunov Ω ε γ r h P xStar zStar z x s =
      2 * r⁻¹ * (P xStar - P (x s)) +
        γ⁻¹ * ε * (bregmanDivergence h xStar xhat + bregmanDivergence h (x s) xhat) := by
    simp only [acCoupledLyapunov_apply, acLyapunov_apply, acFenchelLyapunov_apply]
    rw [hdual_eq, hgap_eq]; ring
  have htri : ‖xStar - xhat‖ ^ 2 ≤ 2 * ‖xStar - x s‖ ^ 2 + 2 * ‖x s - xhat‖ ^ 2 := by
    have hn : ‖xStar - xhat‖ ≤ ‖xStar - x s‖ + ‖x s - xhat‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub xStar (x s) xhat
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖xStar - x s‖ - ‖x s - xhat‖)]
  have hsc1 := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
    hreg.strongConvexOn hxStar.1 hs_mem.1 hx_hdiff
  have hsc2 : ρ * ‖x s - xhat‖ ^ 2 ≤
      bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s) := by
    simpa only [norm_sub_rev] using mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn
      hreg.strongConvexOn hs_mem.1 hxhat_Ω hx_hdiff hxhat_hdiff
  have hnn_xhat_x := bregmanDivergence_nonneg_of_convexOn hreg.convexOn hxhat_Ω hs_mem.1 hx_hdiff
  have hnn_x_xhat := bregmanDivergence_nonneg_of_convexOn hreg.convexOn hs_mem.1 hxhat_Ω hxhat_hdiff
  have hnn_xStar_x := bregmanDivergence_nonneg_of_convexOn hreg.convexOn hxStar.1 hs_mem.1 hx_hdiff
  have hP_nn : 0 ≤ P xStar - P (x s) := (mul_nonneg hη_pos.le
    (bregmanDivergence_nonneg_of_convexOn hreg.convexOn hs_mem.1 hxStar.1 hxStar_hdiff)).trans
      (hP.mul_bregmanDivergence_le_sub hs_mem.2 hxStar.2 (hopt (x s) hs_mem.1))
  have hsum_bd : bregmanDivergence h xStar xhat + bregmanDivergence h (x s) xhat ≤
      (2 * ℓ / ρ) * bregmanDivergence h xStar (x s) +
        ((ℓ + ρ) / ρ) * (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)) := by
    have hsmooth_ub := hsmooth.bregmanDivergence_le hD hℓ.le hh_diff hxStar.2 hs_hat.1
    have h1 := mul_le_mul_of_nonneg_left htri (div_nonneg hℓ.le two_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hsc1 (div_nonneg (mul_nonneg two_pos.le hℓ.le) hρ_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hsc2 (div_nonneg hℓ.le hρ_pos.le)
    rw [show 2 * ℓ / ρ * (ρ / 2 * ‖xStar - x s‖ ^ 2) = ℓ * ‖xStar - x s‖ ^ 2 by
      field_simp [hρ_pos.ne']] at h2
    rw [show ℓ / ρ * (ρ * ‖x s - xhat‖ ^ 2) = ℓ * ‖x s - xhat‖ ^ 2 by
      field_simp [hρ_pos.ne']] at h3
    have := show (ℓ / ρ + 1) * (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)) =
      ((ℓ + ρ) / ρ) * (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)) by
      field_simp [hρ_pos.ne']
    linarith
  have hβ1 : β * (2 * r⁻¹ * (P xStar - P (x s))) ≤ P xStar - P (x s) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq (by field_simp [hr.ne'])
  have hβ2 : β * (γ⁻¹ * ε * ((2 * ℓ / ρ) * bregmanDivergence h xStar (x s))) ≤
      η * bregmanDivergence h xStar (x s) :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq (by field_simp [hγ.ne', hε.ne', hℓ.ne', hρ_pos.ne'])
  have hβ3 : β * (γ⁻¹ * ε * (((ℓ + ρ) / ρ) *
      (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)))) ≤
      γ⁻¹ * r * ε * (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)) :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (by have : 0 ≤ bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s) :=
            add_nonneg hnn_x_xhat hnn_xhat_x; positivity)).trans_eq
      (by field_simp [hγ.ne', hρ_pos.ne', (add_pos hℓ hρ_pos).ne'])
  have := mul_le_mul_of_nonneg_left hsum_bd (mul_nonneg (inv_nonneg.mpr hγ.le) hε.le)
  have := mul_le_mul_of_nonneg_left (show acCoupledLyapunov Ω ε γ r h P xStar zStar z x s ≤
      2 * r⁻¹ * (P xStar - P (x s)) + γ⁻¹ * ε * ((2 * ℓ / ρ) * bregmanDivergence h xStar (x s)) +
        γ⁻¹ * ε * (((ℓ + ρ) / ρ) *
          (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s))) by
      rw [hL_eq]; linarith) hβ_pos.le
  have hL'_le : P xStar - P (x s) + η * bregmanDivergence h xStar (x s) +
      γ⁻¹ * r * ε * (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)) ≤ -L' := by
    dsimp only [L']; linarith [hW.2.1]
  have := show β * (2 * r⁻¹ * (P xStar - P (x s)) +
      γ⁻¹ * ε * ((2 * ℓ / ρ) * bregmanDivergence h xStar (x s)) + γ⁻¹ * ε * (((ℓ + ρ) / ρ) *
        (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)))) =
      β * (2 * r⁻¹ * (P xStar - P (x s))) + β * (γ⁻¹ * ε * ((2 * ℓ / ρ) *
        bregmanDivergence h xStar (x s))) + β * (γ⁻¹ * ε * (((ℓ + ρ) / ρ) *
        (bregmanDivergence h (x s) xhat + bregmanDivergence h xhat (x s)))) by ring
  exact ⟨hβ_pos, hL_deriv, by linarith⟩

/-- Pointwise differential inequality `L'(s) ≤ -β * L(s)` for `acCoupledLyapunov`. -/
theorem acCoupledLyapunov_deriv_le {Ω D : Set F} {ρ ℓ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hD : Convex ℝ D)
    (hh_diff : ∀ w ∈ D, DifferentiableAt ℝ h w) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {s : ℝ} (hs_mem : x s ∈ Ω ∩ D) (hs_hat : mirrorMap Ω ε h (z s) ∈ D ∩ intrinsicInterior ℝ Ω)
    (hs_Pdiff : DifferentiableAt ℝ P (x s)) :
    let β := min (r / 2) (min (γ * η * ρ / (2 * ε * ℓ)) (r * ρ / (ℓ + ρ)))
    let L' := inner ℝ (gradient P (x s)) (x s - xStar) -
      γ⁻¹ * r * ε * (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
        bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s))
    0 < β ∧ HasDerivAt (acCoupledLyapunov Ω ε γ r h P xStar zStar z x) L' s ∧
      L' ≤ -β * acCoupledLyapunov Ω ε γ r h P xStar zStar z x s :=
  acCoupledLyapunov_deriv_le_at hreg hD hh_diff hℓ hsmooth hP (hac.hasDerivAt_z s)
    (hac.hasDerivAt_x s) hr hγ hε hxStar hxStar_eq hopt hs_mem hs_hat hs_Pdiff

/-- Closed-interval `[0, t]` coupled Fenchel–Young Actor-Critic exponential convergence bound from
pointwise `HasDerivAt` assumptions on `z` and `x`. -/
theorem ac_convergence_coupled_exponential_Icc {Ω D : Set F} {ρ ℓ η ε γ r : ℝ}
    {h P : F → ℝ} (hreg : IsMirrorRegularizerOn Ω ρ h) (hD : Convex ℝ D)
    (hh_diff : ∀ w ∈ D, DifferentiableAt ℝ h w) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P) {z x : ℝ → F} {t : ℝ}
    (hz_deriv : ∀ s ∈ Icc 0 t, HasDerivAt z (γ • gradient P (x s)) s)
    (hx_deriv : ∀ s ∈ Icc 0 t, HasDerivAt x (r • (mirrorMap Ω ε h (z s) - x s)) s)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0) (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ Ω ∩ D ∧ mirrorMap Ω ε h (z s) ∈ D ∩ intrinsicInterior ℝ Ω ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov Ω ε γ r h P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      bregmanDivergence h (x t) xStar ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 := by
  let β := acCoupledRate ε γ r η ρ ℓ
  let L₀ := acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0
  let L : ℝ → ℝ := acCoupledLyapunov Ω ε γ r h P xStar zStar z x
  let L' : ℝ → ℝ := fun s ↦ inner ℝ (gradient P (x s)) (x s - xStar) -
    γ⁻¹ * r * ε * (bregmanDivergence h (x s) (mirrorMap Ω ε h (z s)) +
      bregmanDivergence h (mirrorMap Ω ε h (z s)) (x s))
  have hstep : ∀ s ∈ Icc 0 t, 0 < β ∧ HasDerivAt L (L' s) s ∧ L' s ≤ -β * L s :=
    fun s hs ↦ acCoupledLyapunov_deriv_le_at hreg hD hh_diff hℓ hsmooth hP
      (hz_deriv s hs) (hx_deriv s hs) hr hγ hε hxStar hxStar_eq hopt
      (htraj s hs).1 (htraj s hs).2.1 (htraj s hs).2.2
  have hLt_exp : L t ≤ Real.exp (-(β * t)) * L₀ :=
    (le_mul_exp_of_hasDerivAt_le_neg_mul_Icc ht (fun s hs ↦ (hstep s hs).2.1)
      (fun s hs ↦ (hstep s hs).2.2)).trans_eq (mul_comm _ _)
  have hxt_mem := (htraj t ⟨ht, le_rfl⟩).1
  have hP_bd : P xStar - P (x t) ≤ (r / 2) * Real.exp (-(β * t)) * L₀ := by
    have hgap_nn : 0 ≤ mirrorConj Ω ε h (z t) + ε * h (x t) - inner ℝ (x t) (z t) := by
      linarith [le_mirrorConj hreg hε (z t) hxt_mem.1]
    have h1 : 2 * r⁻¹ * (P xStar - P (x t)) ≤ L t := by
      simp only [L, acCoupledLyapunov_apply, acLyapunov_apply, acFenchelLyapunov_apply]
      have hd := mul_nonneg (inv_nonneg.mpr hγ.le)
        (bregmanDivergence_mirrorConj_nonneg hreg hε (z t) zStar)
      have hg := mul_nonneg (inv_nonneg.mpr hγ.le) hgap_nn
      linarith
    have hm := mul_le_mul_of_nonneg_left (h1.trans hLt_exp) (div_nonneg hr.le two_pos.le)
    convert hm using 1
    · field_simp [hr.ne']
    · ring
  obtain ⟨hb, he⟩ := bregman_and_norm_le_of_sub_le hreg hP hxt_mem hxStar (hh_diff xStar hxStar.2)
    (hopt (x t) hxt_mem.1) hP_bd
  refine ⟨(hstep 0 ⟨le_rfl, ht⟩).1, hLt_exp, hP_bd,
    by convert hb using 1; dsimp only [β, L₀]; field_simp [hP.1.ne'],
    by convert he using 1; dsimp only [β, L₀]; field_simp [hreg.rho_pos.ne', hP.1.ne']⟩

/-- **Part C (Unconditional Fenchel–Young coupled exponential convergence)**: for ALL
`r, γ, η, ε > 0`, Actor-Critic converges exponentially with rate
`acCoupledRate ε γ r η ρ ℓ > 0`. -/
theorem ac_convergence_coupled_exponential {Ω D : Set F} {ρ ℓ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hD : Convex ℝ D)
    (hh_diff : ∀ w ∈ D, DifferentiableAt ℝ h w) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ Ω ∩ D ∧ mirrorMap Ω ε h (z s) ∈ D ∩ intrinsicInterior ℝ Ω ∧
        DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov Ω ε γ r h P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      bregmanDivergence h (x t) xStar ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 :=
  ac_convergence_coupled_exponential_Icc hreg hD hh_diff hℓ hsmooth hP
    (fun s _ ↦ hac.hasDerivAt_z s) (fun s _ ↦ hac.hasDerivAt_x s) hr hγ hε hxStar hxStar_eq
    hopt ht htraj

end ConvergenceRates

section SteepConvergenceRates

variable [FiniteDimensional ℝ F]

/-- Unconditional Lyapunov monotonicity for finite-dimensional steep regularizers starting from
`x 0 ∈ intrinsicInterior ℝ Ω`, with no gradient-smoothness or dual-primal comparison assumption.
-/
theorem ac_lyapunov_nonincreasing_of_isSteepRegularizerOn {Ω D : Set F} {ρ η ε γ r : ℝ}
    {h P : F → ℝ} (hreg : IsMirrorRegularizerOn Ω ρ h) (hsteep : IsSteepRegularizerOn Ω h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hx0 : x 0 ∈ intrinsicInterior ℝ Ω)
    {xStar zStar : F} (hxStar : xStar ∈ intrinsicInterior ℝ Ω) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (htraj : ∀ s ∈ Icc 0 t, x s ∈ D ∧ DifferentiableAt ℝ P (x s)) :
    acLyapunov Ω ε γ r h P xStar zStar z x t ≤ acLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar ∧
      bregmanDivergence h (x t) xStar ≤
        η⁻¹ * (P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ *
        (P xStar - P (x 0) + r * γ⁻¹ * bregmanDivergence (mirrorConj Ω ε h) (z 0) zStar) :=
  ac_lyapunov_nonincreasing hreg hP hac hr hγ hε ⟨intrinsicInterior_subset hxStar, hxStar_D⟩
    hxStar_eq (hsteep.1 xStar hxStar) hopt ht fun s hs ↦
      let hs_int := hac.mem_intrinsicInterior_of_mem_zero hreg hε hr.le hx0 hs.1
      ⟨⟨intrinsicInterior_subset hs_int, (htraj s hs).1⟩, (htraj s hs).2, hsteep.1 (x s) hs_int⟩

/-- Guarded exact Actor-Critic exponential convergence rate for finite-dimensional steep
regularizers starting from `x 0 ∈ intrinsicInterior ℝ Ω`: because `mirrorMap Ω ε h (z s)` lies
in `intrinsicInterior ℝ Ω`, the dual-primal comparison guard reduces to the purely primal Bregman
inequality `D_h(xStar, mirrorMap Ω ε h (z s)) ≤ D_h(xStar, x s)`, with no smoothness assumption on
`h`. -/
theorem ac_convergence_relative_sc_guarded_of_isSteepRegularizerOn {Ω D : Set F} {ρ η ε γ r : ℝ}
    {h P : F → ℝ} (hreg : IsMirrorRegularizerOn Ω ρ h) (hsteep : IsSteepRegularizerOn Ω h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    (hx0 : x 0 ∈ intrinsicInterior ℝ Ω)
    {xStar zStar : F} (hxStar : xStar ∈ intrinsicInterior ℝ Ω) (hxStar_D : xStar ∈ D)
    (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (htraj : ∀ s ∈ Icc 0 t, x s ∈ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ∈ Icc 0 t,
      bregmanDivergence h xStar (mirrorMap Ω ε h (z s)) ≤ bregmanDivergence h xStar (x s)) :
    P xStar - P (x t) ≤ Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      bregmanDivergence h (x t) xStar ≤ η⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) ∧
      ‖xStar - x t‖ ^ 2 ≤ 2 * (ρ * η)⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0)) := by
  have hrange := range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn hreg hε hsteep
  refine ac_convergence_relative_sc_guarded hreg hP hac hr hγ hε hstep
    ⟨intrinsicInterior_subset hxStar, hxStar_D⟩ hxStar_eq (hsteep.1 xStar hxStar) hopt ht
    (fun s hs ↦ ⟨⟨hac.mem_of_mem_zero hreg hε hr.le (intrinsicInterior_subset hx0) hs.1,
      (htraj s hs).1⟩, (htraj s hs).2⟩) fun s hs ↦ ?_
  have hz_int : mirrorMap Ω ε h (z s) ∈ intrinsicInterior ℝ Ω := hrange ▸ mem_range_self (z s)
  rw [hxStar_eq, bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence hreg hε hz_int
    (hsteep.1 _ hz_int) zStar, ← hxStar_eq]
  exact mul_le_mul_of_nonneg_left (hcomp s hs) hε.le

/-- Steep finite-dimensional corollary of `ac_convergence_coupled_exponential`: when `h` is steep
on `Ω` and `ℓ`-smooth on a convex interior subdomain `D ⊆ intrinsicInterior ℝ Ω` containing
`xStar`, `x s`, and `mirrorMap Ω ε h (z s)` on `[0, t]`, coupled exponential convergence holds
for all `r, γ, η, ε > 0`. -/
theorem ac_convergence_coupled_exponential_of_isSteepRegularizerOn
    {Ω D : Set F} {ρ ℓ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hsteep : IsSteepRegularizerOn Ω h)
    (hD : Convex ℝ D) (hD_sub : D ⊆ intrinsicInterior ℝ Ω)
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ D)
    (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t)
    (htraj : ∀ s ∈ Icc 0 t,
      x s ∈ D ∧ mirrorMap Ω ε h (z s) ∈ D ∧ DifferentiableAt ℝ P (x s)) :
    0 < acCoupledRate ε γ r η ρ ℓ ∧
      acCoupledLyapunov Ω ε γ r h P xStar zStar z x t ≤
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      P xStar - P (x t) ≤
        (r / 2) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      bregmanDivergence h (x t) xStar ≤
        (r / (2 * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 ∧
      ‖xStar - x t‖ ^ 2 ≤
        (r / (ρ * η)) * Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) *
          acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0 := by
  have hrange := range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn hreg hε hsteep
  exact ac_convergence_coupled_exponential hreg hD (fun w hw ↦ hsteep.1 w (hD_sub hw))
    hℓ hsmooth hP hac hr hγ hε ⟨intrinsicInterior_subset (hD_sub hxStar), hxStar⟩ hxStar_eq
    hopt ht fun s hs ↦
      ⟨⟨intrinsicInterior_subset (hD_sub (htraj s hs).1), (htraj s hs).1⟩,
      ⟨(htraj s hs).2.1, hrange ▸ mem_range_self (z s)⟩, (htraj s hs).2.2⟩

end SteepConvergenceRates

/-! ### Section 3: Explicit Asymptotic (`Tendsto`) Convergence Theorems -/

section AsymptoticConvergence

omit [InnerProductSpace ℝ F] in
private lemma tendsto_nhds_of_norm_sub_sq_le_mul_exp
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

/-- Asymptotic convergence `x t → xStar` under the guarded exact AC hypotheses for all `t ≥ 0`. -/
theorem ac_tendsto_of_guarded [CompleteSpace F] {Ω D : Set F} {ρ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hstep : η * γ / r < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hxStar_hdiff : DifferentiableAt ℝ h xStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (htraj : ∀ s ≥ 0, x s ∈ Ω ∩ D ∧ DifferentiableAt ℝ P (x s))
    (hcomp : ∀ s ≥ 0,
      bregmanDivergence (mirrorConj Ω ε h) (z s) zStar ≤ ε * bregmanDivergence h xStar (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      (2 * (ρ * η)⁻¹ * (P xStar - P (x 0) + r * ε * γ⁻¹ * bregmanDivergence h xStar (x 0))) *
        Real.exp (-(γ * η * ε⁻¹ * t)) := fun t ht ↦ by
    have h := (ac_convergence_relative_sc_guarded hreg hP hac hr hγ hε hstep hxStar hxStar_eq
      hxStar_hdiff hopt ht (fun s hs ↦ htraj s hs.1) (fun s hs ↦ hcomp s hs.1)).2.2
    convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp (div_pos (mul_pos hγ hP.1) hε) hbd

/-- Asymptotic convergence `x t → xStar` under the coupled exponential AC hypotheses for all
`t ≥ 0`. -/
theorem ac_tendsto_coupled_exponential [CompleteSpace F] {Ω D : Set F} {ρ ℓ η ε γ r : ℝ}
    {h P : F → ℝ} (hreg : IsMirrorRegularizerOn Ω ρ h) (hD : Convex ℝ D)
    (hh_diff : ∀ w ∈ D, DifferentiableAt ℝ h w) (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ Ω ∩ D) (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (htraj : ∀ s ≥ 0,
      x s ∈ Ω ∩ D ∧ mirrorMap Ω ε h (z s) ∈ D ∩ intrinsicInterior ℝ Ω ∧
        DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 := ac_convergence_coupled_exponential hreg hD hh_diff hℓ hsmooth hP hac hr hγ hε hxStar
    hxStar_eq hopt le_rfl (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0) *
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h := (ac_convergence_coupled_exponential hreg hD hh_diff hℓ hsmooth hP hac hr hγ hε
        hxStar hxStar_eq hopt ht (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

/-- Asymptotic convergence `x t → xStar` for finite-dimensional steep regularizers when `h` is
`ℓ`-smooth on a convex interior subdomain `D ⊆ intrinsicInterior ℝ Ω` containing `xStar`, `x s`,
and `mirrorMap Ω ε h (z s)` for all `s ≥ 0`. -/
theorem ac_tendsto_coupled_exponential_of_isSteepRegularizerOn [FiniteDimensional ℝ F]
    {Ω D : Set F} {ρ ℓ η ε γ r : ℝ} {h P : F → ℝ}
    (hreg : IsMirrorRegularizerOn Ω ρ h) (hsteep : IsSteepRegularizerOn Ω h)
    (hD : Convex ℝ D) (hD_sub : D ⊆ intrinsicInterior ℝ Ω)
    (hℓ : 0 < ℓ) (hsmooth : IsSmoothGradientOn D ℓ h)
    (hP : IsRelStronglyConcavePotentialOn D η h P)
    {z x : ℝ → F} (hac : IsACSolution Ω ε γ r h (gradient P) z x)
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε)
    {xStar zStar : F} (hxStar : xStar ∈ D)
    (hxStar_eq : xStar = mirrorMap Ω ε h zStar)
    (hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0)
    (htraj : ∀ s ≥ 0,
      x s ∈ D ∧ mirrorMap Ω ε h (z s) ∈ D ∧ DifferentiableAt ℝ P (x s)) :
    Tendsto x atTop (𝓝 xStar) := by
  have h0 := ac_convergence_coupled_exponential_of_isSteepRegularizerOn hreg hsteep hD hD_sub hℓ
    hsmooth hP hac hr hγ hε hxStar hxStar_eq hopt le_rfl (fun s hs ↦ htraj s hs.1)
  have hbd : ∀ t ≥ 0, ‖xStar - x t‖ ^ 2 ≤
      ((r / (ρ * η)) * acCoupledLyapunov Ω ε γ r h P xStar zStar z x 0) *
        Real.exp (-(acCoupledRate ε γ r η ρ ℓ * t)) :=
    fun t ht ↦ by
      have h := (ac_convergence_coupled_exponential_of_isSteepRegularizerOn hreg hsteep hD hD_sub hℓ
        hsmooth hP hac hr hγ hε hxStar hxStar_eq hopt ht (fun s hs ↦ htraj s hs.1)).2.2.2.2
      convert h using 1; ring
  exact tendsto_nhds_of_norm_sub_sq_le_mul_exp h0.1 hbd

end AsymptoticConvergence

section SteepNonVacuityWitness

private lemma abs_log_sub_log_le_four_mul {u v : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v) :
    |Real.log u - Real.log v| ≤ 4 * |u - v| := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu_pos huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub, ← Real.log_div hv_pos.ne' hu_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hdiv : v / u - 1 ≤ 4 * (v - u) := by
      rw [div_sub_one hu_pos.ne', div_le_iff₀ hu_pos]
      nlinarith
    exact hlog.trans hdiv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hu_pos.ne' hv_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have hdiv : u / v - 1 ≤ 4 * (u - v) := by
      rw [div_sub_one hv_pos.ne', div_le_iff₀ hv_pos]
      nlinarith
    exact hlog.trans hdiv

/-- Joint non-vacuity witness for the steep Actor-Critic theorems
(`ac_convergence_coupled_exponential_of_isSteepRegularizerOn` and
`ac_tendsto_coupled_exponential_of_isSteepRegularizerOn`) on `euclideanSimplex (Fin 2)` with
`negEntropyRegularizer` and a non-constant trajectory from `(9 / 20, 11 / 20)` to
`(1 / 2, 1 / 2)`. -/
theorem ac_steep_negEntropy_coupled_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := euclideanSimplex (Fin 2)
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ Ω | (1 / 4 : ℝ) ≤ y 0 ∧ (1 / 4 : ℝ) ≤ y 1}
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y - xStar‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 20, 11 / 20]
    ∃ sol : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      let z := fun t ↦ (sol t).1
      let x := fun t ↦ (sol t).2
      x 0 = x₀ ∧ x 0 ≠ xStar ∧
      IsMirrorRegularizerOn Ω 1 negEntropyRegularizer ∧
      IsSteepRegularizerOn Ω negEntropyRegularizer ∧
      Convex ℝ D ∧ D ⊆ intrinsicInterior ℝ Ω ∧
      IsSmoothGradientOn D 4 negEntropyRegularizer ∧
      IsRelStronglyConcavePotentialOn D (1 / 4) negEntropyRegularizer P ∧
      IsACSolution Ω 1 1 1 negEntropyRegularizer (gradient P) z x ∧
      xStar ∈ D ∧ xStar = mirrorMap Ω 1 negEntropyRegularizer 0 ∧
      (∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0) ∧
      (∀ s ≥ 0, x s ∈ D ∧ mirrorMap Ω 1 negEntropyRegularizer (z s) ∈ D ∧
        DifferentiableAt ℝ P (x s)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  intro Ω D xStar P x₀
  let z₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.log (9 / 20) + 1, Real.log (11 / 20) + 1]
  have hreg := isMirrorRegularizerOn_negEntropyRegularizer (A := Fin 2)
  have hsteep := isSteepRegularizerOn_negEntropyRegularizer (A := Fin 2)
  have hD_conv : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    refine ⟨hreg.convex hu.1 hv.1 ha hb hab, ?_, ?_⟩ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  have hD_sub : D ⊆ intrinsicInterior ℝ Ω := fun y hy ↦ by
    rw [mem_intrinsicInterior_euclideanSimplex_iff]
    refine ⟨fun i ↦ ?_, (mem_euclideanSimplex_iff.mp hy.1).2⟩
    fin_cases i
    · exact lt_of_lt_of_le (by norm_num) hy.2.1
    · exact lt_of_lt_of_le (by norm_num) hy.2.2
  have hsmooth : IsSmoothGradientOn D 4 negEntropyRegularizer := by
    intro u hu v hv
    have hu_pos := (mem_intrinsicInterior_euclideanSimplex_iff.mp (hD_sub hu)).1
    have hv_pos := (mem_intrinsicInterior_euclideanSimplex_iff.mp (hD_sub hv)).1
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
        rw [mul_pow, sq_abs, sq_abs] at hp
        exact hp
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hdiff_eq :
          (WithLp.toLp 2 (fun a ↦ Real.log (u a) + 1)).ofLp a -
            (WithLp.toLp 2 (fun a ↦ Real.log (v a) + 1)).ofLp a =
            Real.log (u a) - Real.log (v a) := by
        simp
      rw [hdiff_eq]
      nlinarith [hsq']
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  have hP_diff : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasGradientAt P (-(y - xStar)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const xStar
    refine ((hasFDerivAt_half_norm_sq (y - xStar)).comp y hsub).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply, id_eq, P]; ring
  have hP_grad : ∀ y, gradient P y = -(y - xStar) := fun y ↦ (hP_diff y).gradient
  have hP_fo : IsFirstOrderStronglyConcavePotentialOn D D 1 P := ⟨one_pos, fun u _ v _ ↦ by
    dsimp only [P]; rw [hP_grad v]
    have hn : ‖u - xStar‖ ^ 2 = ‖v - xStar‖ ^ 2 + 2 * inner ℝ (v - xStar) (u - v) +
        ‖u - v‖ ^ 2 := by
      have h := norm_add_sq_real (v - xStar) (u - v)
      simpa only [show v - xStar + (u - v) = u - xStar by abel] using h
    rw [inner_neg_left]; linarith⟩
  have hP_rel : IsRelStronglyConcavePotentialOn D (1 / 4) negEntropyRegularizer P := by
    simpa only [show (1 : ℝ) / 4 = 1 / 4 by rfl] using
      hP_fo.isRelStronglyConcavePotentialOn hD_conv
        (fun w hw ↦ hsteep.1 w (hD_sub hw)) (by norm_num : (0 : ℝ) < 4) hsmooth
  have hLipP : LipschitzWith 1 (gradient P) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hP_grad u, hP_grad v,
      show -(u - xStar) - -(v - xStar) = -(u - v) by abel, norm_neg, NNReal.coe_one, one_mul]
  let sol := acSolution hreg one_pos 1 1 hLipP z₀ x₀
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (sol t).1
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (sol t).2
  have hac := isACSolution_acSolution hreg one_pos 1 1 hLipP z₀ x₀
  have hx0_eq : x 0 = x₀ := by simp [x, sol]
  have hz0_eq : z 0 = z₀ := by simp [z, sol]
  have hxStar_D : xStar ∈ D := ⟨⟨fun i ↦ by fin_cases i <;> norm_num [xStar],
    by simp [Fin.sum_univ_two, xStar]; norm_num⟩, by norm_num [xStar], by norm_num [xStar]⟩
  have hxStar_mir : xStar = mirrorMap Ω 1 negEntropyRegularizer 0 := by
    have hsm : softmaxMap (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) = xStar := by
      ext i; simp only [softmaxMap_apply, PiLp.zero_apply, mul_zero, Real.exp_zero,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, one_mul, Nat.cast_ofNat]
      fin_cases i <;> norm_num [xStar]
    exact hsm.symm.trans (mirrorMap_negEntropyRegularizer_eq_softmaxMap one_pos 0).symm
  have hx0_int : x₀ ∈ intrinsicInterior ℝ Ω := by
    rw [mem_intrinsicInterior_euclideanSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, x₀]; norm_num⟩
    fin_cases i <;> norm_num [x₀]
  have hz0_mir : x₀ = mirrorMap Ω 1 negEntropyRegularizer z₀ := by
    have hga := hasGradientAt_negEntropyRegularizer (x := x₀) fun i ↦
      (mem_intrinsicInterior_euclideanSimplex_iff.mp hx0_int).1 i |>.ne'
    have hg_eq : gradient negEntropyRegularizer x₀ = z₀ := by
      rw [hga.gradient]; ext i; fin_cases i <;> norm_num [x₀, z₀]
    simpa only [one_smul, hg_eq] using
      (mirrorMap_smul_gradient hreg one_pos (intrinsicInterior_subset hx0_int)
        hga.differentiableAt).symm
  have hx0_ne : x 0 ≠ xStar := by
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hx0_eq.symm.trans heq)
    norm_num [x₀, xStar] at h0
  have hopt : ∀ y ∈ Ω, inner ℝ (gradient P xStar) (y - xStar) ≤ 0 := fun y _ ↦ by
    rw [hP_grad xStar, sub_self, neg_zero, inner_zero_left]
  let W : ℝ → ℝ := acLyapunov Ω 1 1 1 negEntropyRegularizer P xStar 0 z x
  have hW_ant : ∀ s ≥ 0, W s ≤ W 0 := fun s hs ↦ antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 s)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac hxStar_mir
      (hP_diff (x u)).differentiableAt).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_acLyapunov hreg one_pos one_pos one_pos hac hxStar_mir
      (hP_diff (x u)).differentiableAt).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [hP_grad (x u), inner_neg_left, neg_nonpos]
      exact real_inner_self_nonneg)
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hW0_lt : W 0 < 1 / 100 := by
    have hp : P xStar - P x₀ = 1 / 400 := by
      dsimp only [P]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_mul, neg_neg,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      norm_num [x₀, xStar]
    have hb : bregmanDivergence (mirrorConj Ω 1 negEntropyRegularizer) z₀ 0 =
        bregmanDivergence negEntropyRegularizer xStar x₀ := by
      have h0 : bregmanDivergence (mirrorConj Ω 1 negEntropyRegularizer) z₀ 0 =
          1 * bregmanDivergence negEntropyRegularizer
            (mirrorMap Ω 1 negEntropyRegularizer 0)
            (mirrorMap Ω 1 negEntropyRegularizer z₀) :=
        bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence hreg one_pos
          (hz0_mir ▸ hx0_int) (hsteep.1 _ (hz0_mir ▸ hx0_int)) 0
      simpa only [one_mul, ← hxStar_mir, ← hz0_mir] using h0
    have hkl : bregmanDivergence negEntropyRegularizer xStar x₀ =
        (1 / 2 : ℝ) * Real.log (100 / 99) := by
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl (intrinsicInterior_subset (hD_sub hxStar_D))
        hx0_int, Fin.sum_univ_two]
      have hxStar0 : xStar 0 = 1 / 2 := by norm_num [xStar]
      have hxStar1 : xStar 1 = 1 / 2 := by norm_num [xStar]
      have hx0_0 : x₀ 0 = 9 / 20 := by norm_num [x₀]
      have hx0_1 : x₀ 1 = 11 / 20 := by norm_num [x₀]
      rw [hxStar0, hxStar1, hx0_0, hx0_1]
      norm_num
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog_le : Real.log (100 / 99 : ℝ) ≤ 1 / 99 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)).trans_eq (by norm_num)
    simp only [W, acLyapunov_apply, inv_one, one_mul, hx0_eq, hz0_eq, hb, hp, hkl]
    linarith
  have hlog_lb : (2 / 100 : ℝ) < Real.log (4 / 3) := by
    have h1 := Real.add_one_le_exp (-(1 / 50 : ℝ))
    have hexp_le : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
      rw [Real.exp_neg] at h1
      have hpos : (0 : ℝ) < Real.exp (1 / 50) := Real.exp_pos _
      have h49 : (49 / 50 : ℝ) ≤ (Real.exp (1 / 50))⁻¹ := by linarith
      have hmul : (49 / 50 : ℝ) * Real.exp (1 / 50) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h49 hpos.le
        simpa [inv_mul_cancel₀ hpos.ne'] using this
      linarith
    have hlt : Real.exp (2 / 100 : ℝ) < 4 / 3 := by
      rw [show (2 / 100 : ℝ) = 1 / 50 by norm_num]
      exact hexp_le.trans_lt (by norm_num)
    exact (Real.log_lt_log (Real.exp_pos _) hlt).trans_eq' (Real.log_exp _)
  have htraj : ∀ s ≥ 0, x s ∈ D ∧ mirrorMap Ω 1 negEntropyRegularizer (z s) ∈ D ∧
      DifferentiableAt ℝ P (x s) := fun s hs ↦ by
    have hWs := (hW_ant s hs).trans_lt hW0_lt
    have hx0_mem : x 0 ∈ Ω := by rw [hx0_eq]; exact intrinsicInterior_subset hx0_int
    have hx_Ω : x s ∈ Ω := hac.mem_of_mem_zero hreg one_pos zero_le_one hx0_mem hs
    have hdual_nn := bregmanDivergence_mirrorConj_nonneg hreg one_pos (z s) 0
    have hP_sub : P xStar - P (x s) = (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 := by
      dsimp only [P]; rw [sub_self, norm_zero]; ring
    have hP_nn : 0 ≤ P xStar - P (x s) := hP_sub ▸ by positivity
    have hnorm_lt : ‖x s - xStar‖ ^ 2 < 1 / 50 := by
      have h1 : (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2 ≤ W s := by
        simp only [W, acLyapunov_apply, inv_one, one_mul, hP_sub]
        linarith
      linarith
    have hx_D : x s ∈ D := by
      refine ⟨hx_Ω, ?_, ?_⟩ <;>
      · have h0 : (x s 0 - 1 / 2) ^ 2 < 1 / 16 := by
          have hs0 : (x s 0 - xStar 0) ^ 2 ≤ ‖x s - xStar‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            have hsingle := Finset.single_le_sum
              (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ sq_nonneg ‖(x s - xStar) j‖)
              (Finset.mem_univ (0 : Fin 2))
            simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsingle
          have hxStar0 : xStar 0 = 1 / 2 := by norm_num [xStar]
          rw [hxStar0] at hs0; linarith
        have h1 : (x s 1 - 1 / 2) ^ 2 < 1 / 16 := by
          have hs1 : (x s 1 - xStar 1) ^ 2 ≤ ‖x s - xStar‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            have hsingle := Finset.single_le_sum
              (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ sq_nonneg ‖(x s - xStar) j‖)
              (Finset.mem_univ (1 : Fin 2))
            simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsingle
          have hxStar1 : xStar 1 = 1 / 2 := by norm_num [xStar]
          rw [hxStar1] at hs1; linarith
        nlinarith
    set y := mirrorMap Ω 1 negEntropyRegularizer (z s)
    have hy_int : y ∈ intrinsicInterior ℝ Ω :=
      (range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn hreg one_pos hsteep) ▸
        mem_range_self (z s)
    obtain ⟨hy_pos, hy_sum⟩ := mem_intrinsicInterior_euclideanSimplex_iff.mp hy_int
    have hy_Ω : y ∈ Ω := intrinsicInterior_subset hy_int
    have hy_breg_eq : bregmanDivergence (mirrorConj Ω 1 negEntropyRegularizer) (z s) 0 =
        bregmanDivergence negEntropyRegularizer xStar y := by
      have h0 : bregmanDivergence (mirrorConj Ω 1 negEntropyRegularizer) (z s) 0 =
          1 * bregmanDivergence negEntropyRegularizer
            (mirrorMap Ω 1 negEntropyRegularizer 0) y :=
        bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence
          hreg one_pos hy_int (hsteep.1 y hy_int) 0
      simpa only [one_mul, ← hxStar_mir] using h0
    have hy_breg_lt : bregmanDivergence negEntropyRegularizer xStar y < 1 / 100 := by
      have hle : bregmanDivergence (mirrorConj Ω 1 negEntropyRegularizer) (z s) 0 ≤ W s := by
        simp only [W, acLyapunov_apply, inv_one, one_mul]; linarith
      linarith
    have hy_prod_eq : bregmanDivergence negEntropyRegularizer xStar y =
        -(1 / 2 : ℝ) * Real.log (4 * y 0 * y 1) := by
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl (intrinsicInterior_subset (hD_sub hxStar_D))
        hy_int, Fin.sum_univ_two]
      have hx0_eq' : xStar 0 = 1 / 2 := by norm_num [xStar]
      have hx1_eq' : xStar 1 = 1 / 2 := by norm_num [xStar]
      rw [hx0_eq', hx1_eq']
      have hy0p : 0 < y 0 := hy_pos 0
      have hy1p : 0 < y 1 := hy_pos 1
      have hlog0 : Real.log ((1 / 2 : ℝ) / y 0) = -Real.log (2 * y 0) := by
        rw [show (1 / 2 : ℝ) / y 0 = (2 * y 0)⁻¹ by field_simp, Real.log_inv]
      have hlog1 : Real.log ((1 / 2 : ℝ) / y 1) = -Real.log (2 * y 1) := by
        rw [show (1 / 2 : ℝ) / y 1 = (2 * y 1)⁻¹ by field_simp, Real.log_inv]
      have hlog_prod : Real.log (4 * y 0 * y 1) = Real.log (2 * y 0) + Real.log (2 * y 1) := by
        rw [show 4 * y 0 * y 1 = (2 * y 0) * (2 * y 1) by ring,
          Real.log_mul (by positivity) (by positivity)]
      rw [hlog0, hlog1, hlog_prod]
      ring
    have hprod_gt : (3 / 4 : ℝ) < 4 * y 0 * y 1 := by
      have hlog_neg : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
      have hlog_lt : Real.log (3 / 4 : ℝ) < Real.log (4 * y 0 * y 1) := by
        rw [hy_prod_eq] at hy_breg_lt; linarith
      exact (Real.log_lt_log_iff (by norm_num) (mul_pos (mul_pos (by norm_num) (hy_pos 0))
        (hy_pos 1))).mp hlog_lt
    have hy_sum2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy_sum
    have hy_D : y ∈ D := ⟨hy_Ω, by nlinarith, by nlinarith⟩
    exact ⟨hx_D, hy_D, (hP_diff (x s)).differentiableAt⟩
  refine ⟨sol, hx0_eq, hx0_ne, hreg, hsteep, hD_conv, hD_sub, hsmooth, hP_rel, hac, hxStar_D,
    hxStar_mir, hopt, htraj, ?_⟩
  exact ac_tendsto_coupled_exponential_of_isSteepRegularizerOn hreg hsteep hD_conv hD_sub
    (by norm_num) hsmooth hP_rel hac one_pos one_pos one_pos hxStar_D hxStar_mir hopt htraj

end SteepNonVacuityWitness

end ACLyapunov

end Papers.arxiv_2011_10682

end
