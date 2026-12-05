module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esteban Jiménez-Rodríguez,
   Rodrigo Aldana-López, Juan D. Sánchez-Torres, David Gómez-Gutiérrez, and
   Alexander G. Loukianov, "Consistent Discretization of a Class of Predefined-Time Stable
   Systems", arXiv:2001.08318v1, https://arxiv.org/abs/2001.08318 (2020-01-22). Original paper
   copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2001_08318.ExactDiscretization

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Consistent Discretization of Predefined-Time Control of Perturbed Systems

This module formalizes Section 4 and Appendix B of `arXiv:2001.08318v1`:

1. **Discrete-time comparison lemma (Appendix B, Lemma 13)**:
   - `Papers.arxiv_2001_08318.discrete_comparison_le_of_monotone`: inductive comparison
     $v_k \le u_k$ between exact iterates $u_{k+1} = f(u_k)$ and subsolutions
     $v_{k+1} \le f(v_k)$ of a monotone scalar map $f \colon \mathbb{R} \to \mathbb{R}$.
2. **Continuous-time predefined-time stabilization of perturbed systems (Eqs. (9)–(10))**:
   - `Papers.arxiv_2001_08318.perturbedControlInput` and
     `Papers.arxiv_2001_08318.perturbedClosedLoopSetField`: discontinuous predefined-time
     feedback law $u(x) = -(1/\rho_1 + \rho_3 \kappa'(0))(\kappa'(|x|))^{-1}\mathrm{sgn}(x)$ and
     closed-loop Filippov differential inclusion $\dot{x} \in u(x) + \Delta(t, x)$ for
     $|\Delta(t, x)| \le \delta$ and $\rho_3 \ge \delta$.
   - `Papers.arxiv_2001_08318.kappa_abs_le_of_perturbedClosedLoopSol`,
     `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_settling_le`, and
     `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_ge`: decay bound
     $\kappa(|x(t)|) \le \max\{\kappa(|x^0|) - t / \rho_1, 0\}$ and exact convergence $x(t) = 0$
     for $t \ge \rho_1 \kappa(|x^0|)$ (and hence for all $t \ge \rho_1$).
3. **Consistent implicit-Euler discretization (Eqs. (11)–(13)) and Proposition 10**:
   - `Papers.arxiv_2001_08318.perturbedTransformedGain`,
     `Papers.arxiv_2001_08318.perturbedTransformedPerturb`,
     `Papers.arxiv_2001_08318.isImplicitEulerPerturbedStep`,
     `Papers.arxiv_2001_08318.perturbedDiscreteStep`, and
     `Papers.arxiv_2001_08318.perturbedDiscreteSeq`: transformed gain
     $\beta = 1/\rho_1 + \rho_3 \kappa'(0)$, perturbation $f(t, x) = \kappa'(|x|)\Delta(t, x)$,
     implicit Euler step (Eq. (12)), explicit update (Eq. (13)),
     and equivalence
     `Papers.arxiv_2001_08318.perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep`.
   - `Papers.arxiv_2001_08318.abs_perturbedDiscreteStep_le`,
     `Papers.arxiv_2001_08318.abs_perturbedDiscreteSeq_le_exactDiscreteSeq`, and
     `Papers.arxiv_2001_08318.perturbedDiscreteSeq_eq_zero_of_ceil_le` (Proposition 10):
     dominance $|x_k| \le u_k$ by the unperturbed $\rho_2 = 0$ exact discretization and uniform
     settling $x_k = 0$ for all $k \ge \lceil \rho_1 / h \rceil$.
4. **Sinusoidally perturbed arctangent benchmark (Example 11)**:
   - `Papers.arxiv_2001_08318.exampleThreePerturb` and
     `Papers.arxiv_2001_08318.exampleThreePerturbedSeq_eq_zero`: exact settling $x_k = 0$ for
     all $k \ge 20 = \lceil 1 / 0.05 \rceil$ under $\Delta(t, x) = \sin(10\pi t)$, $\rho_1 = 1$,
     $\rho_3 = 1.1$, $x^0 = 10$, and $h = 0.05$.

## Main declarations

- `Papers.arxiv_2001_08318.discrete_comparison_le_of_monotone`: discrete-time comparison
  principle.
- `Papers.arxiv_2001_08318.perturbedControlInput`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSetField`,
  `Papers.arxiv_2001_08318.kappa_abs_le_of_perturbedClosedLoopSol`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_settling_le`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_ge`: continuous-time closed-loop
  predefined-time stabilization.
- `Papers.arxiv_2001_08318.perturbedTransformedGain`,
  `Papers.arxiv_2001_08318.perturbedTransformedPerturb`,
  `Papers.arxiv_2001_08318.isImplicitEulerPerturbedStep`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep`,
  `Papers.arxiv_2001_08318.perturbedDiscreteSeq`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep_eq_signumResolvent`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep`: consistent
  discrete-time scheme and implicit-Euler characterization.
- `Papers.arxiv_2001_08318.abs_perturbedDiscreteStep_le`,
  `Papers.arxiv_2001_08318.abs_perturbedDiscreteSeq_le_exactDiscreteSeq`,
  `Papers.arxiv_2001_08318.perturbedDiscreteSeq_eq_zero_of_ceil_le`: Proposition 10 dominance and
  ceiling settling bound.
- `Papers.arxiv_2001_08318.exampleThreePerturb`,
  `Papers.arxiv_2001_08318.exampleThreePerturbedSeq_eq_zero`: Example 11 verification.

## Source correspondence

Formalized from `arXiv:2001.08318v1` (*Consistent Discretization of a Class of Predefined-Time
Stable Systems*):

- Section 4.1, Eqs. (9)–(10) and closed-loop predefined-time convergence:
  `Papers.arxiv_2001_08318.perturbedControlInput`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSetField`,
  `Papers.arxiv_2001_08318.kappa_abs_le_of_perturbedClosedLoopSol`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_settling_le`,
  `Papers.arxiv_2001_08318.perturbedClosedLoopSol_eq_zero_of_ge`.
- Section 4.2, Eqs. (11)–(13):
  `Papers.arxiv_2001_08318.perturbedTransformedGain`,
  `Papers.arxiv_2001_08318.perturbedTransformedPerturb`,
  `Papers.arxiv_2001_08318.abs_perturbedTransformedPerturb_le`,
  `Papers.arxiv_2001_08318.isImplicitEulerPerturbedStep`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep`,
  `Papers.arxiv_2001_08318.perturbedDiscreteSeq`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep_eq_signumResolvent`,
  `Papers.arxiv_2001_08318.perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep`.
- Section 4.2, Proposition 10:
  `Papers.arxiv_2001_08318.abs_perturbedDiscreteStep_le`,
  `Papers.arxiv_2001_08318.abs_perturbedDiscreteSeq_le_exactDiscreteSeq`,
  `Papers.arxiv_2001_08318.perturbedDiscreteSeq_eq_zero_of_ceil_le`.
- Section 4.2, Example 11:
  `Papers.arxiv_2001_08318.exampleThreePerturb`,
  `Papers.arxiv_2001_08318.abs_exampleThreePerturb_le_one`,
  `Papers.arxiv_2001_08318.exampleThreePerturbedSeq_eq_zero`.
- Appendix B, Lemma 13:
  `Papers.arxiv_2001_08318.discrete_comparison_le_of_monotone`.

## Formalization notes

None.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace
open ODE

namespace Papers.arxiv_2001_08318

/-! ## 1. Discrete-Time Comparison Principle (Appendix B, Lemma 13) -/

section DiscreteComparison

/-- **Appendix B, Lemma 13.** If `f : ℝ → ℝ` is monotone,
`u (k + 1) = f (u k)`, `v (k + 1) ≤ f (v k)`, and `v 0 ≤ u 0`, then `v k ≤ u k` for all
`k : ℕ`. -/
theorem discrete_comparison_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {u v : ℕ → ℝ}
    (hu : ∀ k, u (k + 1) = f (u k)) (hv : ∀ k, v (k + 1) ≤ f (v k)) (h0 : v 0 ≤ u 0)
    (k : ℕ) :
    v k ≤ u k :=
  ODE.discrete_comparison_le hf hu hv h0 k

end DiscreteComparison

/-! ## 2. Continuous-Time Predefined-Time Stabilization of Perturbed Systems (Section 4.1) -/

section ContinuousPerturbed

/-- Single-valued predefined-time feedback control law
`-(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * scalarSgn x` of Eq. (10). -/
noncomputable def perturbedControlInput (κ' : ℝ → ℝ) (ρ₁ ρ₃ x : ℝ) : ℝ :=
  -(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * scalarSgn x

/-- Definitional unfolding of `perturbedControlInput`. -/
theorem perturbedControlInput_def (κ' : ℝ → ℝ) (ρ₁ ρ₃ x : ℝ) :
    perturbedControlInput κ' ρ₁ ρ₃ x =
      -(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * scalarSgn x := rfl

/-- Closed-loop Filippov set-valued vector field
`(t, x) ↦ {-(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * η + Δ t x | η ∈ sgn(x)}` for
Eqs. (9)–(10). -/
noncomputable def perturbedClosedLoopSetField (κ' : ℝ → ℝ) (ρ₁ ρ₃ : ℝ) (Δ : ℝ → ℝ → ℝ)
    (t x : ℝ) : Set ℝ :=
  (fun η ↦ -(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * η + Δ t x) '' setValuedSgn x

/-- Definitional unfolding of `perturbedClosedLoopSetField`. -/
theorem perturbedClosedLoopSetField_def (κ' : ℝ → ℝ) (ρ₁ ρ₃ : ℝ) (Δ : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ t x =
      (fun η ↦ -(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' |x|) * η + Δ t x) '' setValuedSgn x := rfl

/-- On any subinterval `[a, b] ⊆ [0, ∞)` where a closed-loop Filippov trajectory `γ` stays
nonzero, `κ |γ b| - κ |γ a| ≤ -(b - a) / ρ₁`. -/
private lemma kappa_abs_sub_le_of_ne_zero_on_Icc {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ : ℝ}
    {Δ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ)
    (hγ : IsNonautDiffInclusionSolFrom (perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ) 0 γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hne : ∀ s ∈ Set.Icc a b, γ s ≠ 0) :
    κ |γ b| - κ |γ a| ≤ -((b - a) / ρ₁) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont_ab : ContinuousOn γ (Set.Icc a b) :=
      hγ.1.mono fun s hs ↦ ha.trans hs.1
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont_ab
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
      (hκ'_cont.mono fun r (hr : r ∈ Set.Icc (0 : ℝ) M) ↦ hr.1)
    let Lnn : ℝ≥0 := ⟨max L 0, le_max_right L 0⟩
    have hLip_κ : LipschitzOnWith Lnn κ (Set.Icc 0 M) :=
      (convex_Icc 0 M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hderiv r hr.1).mono Icc_subset_Ici_self)
        fun r hr ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hL r hr).trans (le_max_left L 0)
    have hLip_abs : LipschitzOnWith Lnn (fun x : ℝ ↦ κ |x|) (Set.Icc (-M) M) := by
      intro x hx y hy
      have hx_mem : |x| ∈ Set.Icc 0 M := ⟨abs_nonneg x, abs_le.mpr hx⟩
      have hy_mem : |y| ∈ Set.Icc 0 M := ⟨abs_nonneg y, abs_le.mpr hy⟩
      refine (hLip_κ hx_mem hy_mem).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le x y)
    have hsol_b := hγ.2 b (ha.trans_lt hlt)
    obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hsol_b.mono ha hab le_rfl)
    have hγ_ac := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hv)).mpr hrep
    have hmaps_M : MapsTo γ (Set.uIcc a b) (Set.Icc (-M) M) := fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      exact abs_le.mp (hM s hs)
    have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ κ |γ s|) a b :=
      hLip_abs.comp_absolutelyContinuousOnInterval hmaps_M hγ_ac.1
    have hderiv_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
        deriv (fun u ↦ κ |γ u|) s ≤ -(1 / ρ₁) := by
      filter_upwards [hγ_ac.2, hae, ae_restrict_mem measurableSet_Icc] with s hdt hv_mem hsIcc
      have hs0 : 0 ≤ s := ha.trans hsIcc.1
      have hs_ne : γ s ≠ 0 := hne s hsIcc
      obtain ⟨η, hη, hv_eq⟩ := hv_mem
      rcases lt_or_gt_of_ne hs_ne with hneg | hpos
      · rw [setValuedSgn_of_neg hneg, mem_singleton_iff] at hη; subst hη
        have hpos_neg : 0 < -γ s := neg_pos.mpr hneg
        have hd_abs : HasDerivAt (fun r : ℝ ↦ κ |r|) (-κ' (-γ s)) (γ s) := by
          have hd1 : HasDerivAt (fun r : ℝ ↦ κ (-r)) (-κ' (-γ s)) (γ s) := by
            have hdκ : HasDerivAt κ (κ' (-γ s)) (-γ s) :=
              (hderiv (-γ s) hpos_neg.le).hasDerivAt (Ici_mem_nhds hpos_neg)
            exact (hdκ.comp (γ s) (hasDerivAt_neg (γ s))).congr_deriv (by ring)
          refine hd1.congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds hneg] with r (hr : r < 0)
          simp [abs_of_neg hr]
        have hd_comp := hd_abs.comp s hdt
        change deriv ((fun r : ℝ ↦ κ |r|) ∘ γ) s ≤ -(1 / ρ₁)
        rw [hd_comp.deriv, ← hv_eq, abs_of_neg hneg]
        have hκ'_ne : κ' (-γ s) ≠ 0 := (hκ'_pos (-γ s) hpos_neg.le).ne'
        have hΔ_le : -κ' (-γ s) * Δ s (γ s) ≤ κ' 0 * δ := by
          have h1 : -κ' (-γ s) * Δ s (γ s) ≤ |-κ' (-γ s) * Δ s (γ s)| := le_abs_self _
          rw [abs_mul, abs_neg, abs_of_pos (hκ'_pos (-γ s) hpos_neg.le)] at h1
          exact h1.trans (mul_le_mul (hκ'_le (-γ s) hpos_neg.le) (hΔ s hs0 (γ s))
            (abs_nonneg _) (hκ'_pos 0 le_rfl).le)
        have halg : -κ' (-γ s) *
            (-(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' (-γ s)) * (-1) + Δ s (γ s)) =
            -(1 / ρ₁) - ρ₃ * κ' 0 + (-κ' (-γ s) * Δ s (γ s)) := by
          field_simp [hκ'_ne]; ring
        rw [halg]
        nlinarith [hκ'_pos 0 le_rfl]
      · rw [setValuedSgn_of_pos hpos, mem_singleton_iff] at hη; subst hη
        have hd_abs : HasDerivAt (fun r : ℝ ↦ κ |r|) (κ' (γ s)) (γ s) := by
          have hdκ : HasDerivAt κ (κ' (γ s)) (γ s) :=
            (hderiv (γ s) hpos.le).hasDerivAt (Ici_mem_nhds hpos)
          refine hdκ.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hpos] with r (hr : 0 < r)
          simp [abs_of_pos hr]
        have hd_comp := hd_abs.comp s hdt
        change deriv ((fun r : ℝ ↦ κ |r|) ∘ γ) s ≤ -(1 / ρ₁)
        rw [hd_comp.deriv, ← hv_eq, abs_of_pos hpos]
        have hκ'_ne : κ' (γ s) ≠ 0 := (hκ'_pos (γ s) hpos.le).ne'
        have hΔ_le : κ' (γ s) * Δ s (γ s) ≤ κ' 0 * δ := by
          have h1 : κ' (γ s) * Δ s (γ s) ≤ |κ' (γ s) * Δ s (γ s)| := le_abs_self _
          rw [abs_mul, abs_of_pos (hκ'_pos (γ s) hpos.le)] at h1
          exact h1.trans (mul_le_mul (hκ'_le (γ s) hpos.le) (hΔ s hs0 (γ s))
            (abs_nonneg _) (hκ'_pos 0 le_rfl).le)
        have halg : κ' (γ s) *
            (-(1 / ρ₁ + ρ₃ * κ' 0) * (1 / κ' (γ s)) * 1 + Δ s (γ s)) =
            -(1 / ρ₁) - ρ₃ * κ' 0 + κ' (γ s) * Δ s (γ s) := by
          field_simp [hκ'_ne]; ring
        rw [halg]
        nlinarith [hκ'_pos 0 le_rfl]
    have hftc := hψ_ac.integral_deriv_eq_sub
    have hint_le : ∫ s in a..b, deriv (fun u ↦ κ |γ u|) s ≤ -((b - a) / ρ₁) := by
      have hint_const : ∫ _ in a..b, -(1 / ρ₁) = -((b - a) / ρ₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hint_const]
      exact intervalIntegral.integral_mono_ae_restrict hab
        hψ_ac.intervalIntegrable_deriv intervalIntegrable_const hderiv_ae
    linarith

/-- Forward invariance of the origin for the closed-loop perturbed system: if `γ t₀ = 0` for
some `t₀ ≥ 0`, then `γ t = 0` for all `t ≥ t₀`. -/
private lemma eq_zero_of_ge_of_eq_zero_perturbedClosedLoopSol {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ : ℝ}
    {Δ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ)
    (hγ : IsNonautDiffInclusionSolFrom (perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ) 0 γ)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_zero : γ t₀ = 0) (ht : t₀ ≤ t) :
    γ t = 0 := by
  by_contra hne_t
  let S : Set ℝ := {w ∈ Set.Icc t₀ t | γ w = 0}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, ht₀_zero⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hw ↦ hw.1.2⟩
  have hS_closed : IsClosed S :=
    (hγ.1.mono fun _ (hw : _ ∈ Set.Icc t₀ t) ↦ ht₀.trans hw.1).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  set t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt : t₁ < t := ht₁_mem.1.2.lt_of_ne fun h_eq ↦ hne_t (h_eq ▸ ht₁_mem.2)
  have hne_Ioc : ∀ s ∈ Set.Ioc t₁ t, γ s ≠ 0 := fun s hs h0 ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, h0⟩) hs.1
  have hdec : ∀ u ∈ Set.Ioo t₁ t, κ |γ t| - κ |γ u| ≤ -((t - u) / ρ₁) := fun u hu ↦
    kappa_abs_sub_le_of_ne_zero_on_Icc hκ'_cont hderiv hκ'_pos hκ'_le hρ₁ hρ₃ hΔ hγ
      (ht₀.trans (ht₁_mem.1.1.trans hu.1.le)) hu.2.le
      fun s hs ↦ hne_Ioc s ⟨hu.1.trans_le hs.1, hs.2⟩
  have hlim_zero : Tendsto (fun u : ℝ ↦ κ |γ u|) (𝓝[>] t₁) (𝓝 0) := by
    have hcont_Ici : ContinuousOn (fun u : ℝ ↦ κ |γ u|) (Set.Ici 0) :=
      ((hκ.continuousOn.comp continuous_abs.continuousOn fun _ _ ↦ abs_nonneg _).mono
        (subset_univ _)).comp hγ.1 fun _ _ ↦ mem_univ _
    have hc : ContinuousWithinAt (fun u : ℝ ↦ κ |γ u|) (Set.Ici 0) t₁ :=
      hcont_Ici t₁ (ht₀.trans ht₁_mem.1.1)
    have hval : κ |γ t₁| = 0 := by rw [ht₁_mem.2, abs_zero, hκ.map_zero]
    rw [← hval]
    exact hc.mono_left
      (nhdsWithin_mono t₁ fun _ (hu : t₁ < _) ↦ ht₀.trans (ht₁_mem.1.1.trans hu.le))
  have hlim_rhs : Tendsto (fun u : ℝ ↦ κ |γ t| + (t - u) / ρ₁) (𝓝[>] t₁)
      (𝓝 (κ |γ t| + (t - t₁) / ρ₁)) := by
    have hc : Continuous (fun u : ℝ ↦ κ |γ t| + (t - u) / ρ₁) :=
      continuous_const.add ((continuous_const.sub continuous_id).div_const ρ₁)
    exact (hc.tendsto t₁).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[>] t₁, κ |γ t| + (t - u) / ρ₁ ≤ κ |γ u| := by
    filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with u hu
    linarith [hdec u hu]
  have hle_lim : κ |γ t| + (t - t₁) / ρ₁ ≤ 0 := le_of_tendsto_of_tendsto hlim_rhs hlim_zero hev
  have hpos_lhs : 0 < κ |γ t| + (t - t₁) / ρ₁ :=
    add_pos_of_nonneg_of_pos (hκ.apply_nonneg (abs_nonneg _)) (div_pos (sub_pos.mpr ht₁_lt) hρ₁)
  linarith

/-- **Section 4.1 Comparison Bound.** Along any global forward Filippov solution `γ` of the
closed-loop perturbed system (Eqs. (9)–(10)) starting from `x₀`,
`κ |γ t| ≤ max (κ |x₀| - t / ρ₁) 0` for all `t ≥ 0`. -/
theorem kappa_abs_le_of_perturbedClosedLoopSol {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ : ℝ}
    {Δ : ℝ → ℝ → ℝ} {x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ)
    (hγ : IsNonautDiffInclusionSolFrom (perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ) 0 γ)
    (hγ_init : γ 0 = x₀) {t : ℝ} (ht : 0 ≤ t) :
    κ |γ t| ≤ max (κ |x₀| - t / ρ₁) 0 := by
  by_cases hhit : ∃ t₀ ∈ Set.Icc 0 t, γ t₀ = 0
  · obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := hhit
    have hgt : γ t = 0 := eq_zero_of_ge_of_eq_zero_perturbedClosedLoopSol hκ hκ'_cont hderiv
      hκ'_pos hκ'_le hρ₁ hρ₃ hΔ hγ ht₀_mem.1 ht₀_zero ht₀_mem.2
    rw [hgt, abs_zero, hκ.map_zero]
    exact le_max_right _ _
  · push Not at hhit
    have hsub := kappa_abs_sub_le_of_ne_zero_on_Icc hκ'_cont hderiv hκ'_pos hκ'_le hρ₁ hρ₃
      hΔ hγ le_rfl ht hhit
    rw [hγ_init, sub_zero] at hsub
    exact (by linarith : κ |γ t| ≤ κ |x₀| - t / ρ₁).trans (le_max_left _ _)

/-- **Section 4.1 Settling Bound.** Every global forward Filippov solution `γ` of the closed-loop
perturbed system (Eqs. (9)–(10)) starting from `x₀` satisfies
`γ t = 0` for all `t ≥ ρ₁ * κ |x₀|`. -/
theorem perturbedClosedLoopSol_eq_zero_of_settling_le {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ : ℝ}
    {Δ : ℝ → ℝ → ℝ} {x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ)
    (hγ : IsNonautDiffInclusionSolFrom (perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ) 0 γ)
    (hγ_init : γ 0 = x₀) {t : ℝ} (ht : ρ₁ * κ |x₀| ≤ t) :
    γ t = 0 := by
  have ht0 : 0 ≤ t := (mul_nonneg hρ₁.le (hκ.apply_nonneg (abs_nonneg x₀))).trans ht
  have hbound := kappa_abs_le_of_perturbedClosedLoopSol hκ hκ'_cont hderiv hκ'_pos hκ'_le
    hρ₁ hρ₃ hΔ hγ hγ_init ht0
  have hnp : κ |x₀| - t / ρ₁ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hρ₁).mpr (by linarith))
  rw [max_eq_right hnp] at hbound
  have hle0 : |γ t| ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact not_lt_of_ge hbound ((hκ.apply_pos_iff (abs_nonneg _)).mpr hpos)
  exact abs_nonpos_iff.mp hle0

/-- **Section 4.1 Predefined-Time Convergence.** Every global forward Filippov solution `γ` of
the closed-loop perturbed system (Eqs. (9)–(10)) starting from
any `x₀ : ℝ` satisfies `γ t = 0` for all `t ≥ ρ₁`. -/
theorem perturbedClosedLoopSol_eq_zero_of_ge {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ : ℝ}
    {Δ : ℝ → ℝ → ℝ} {x₀ : ℝ} {γ : ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_cont : ContinuousOn κ' (Set.Ici 0))
    (hderiv : ∀ r ≥ 0, HasDerivWithinAt κ (κ' r) (Set.Ici 0) r)
    (hκ'_pos : ∀ r ≥ 0, 0 < κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ)
    (hγ : IsNonautDiffInclusionSolFrom (perturbedClosedLoopSetField κ' ρ₁ ρ₃ Δ) 0 γ)
    (hγ_init : γ 0 = x₀) {t : ℝ} (ht : ρ₁ ≤ t) :
    γ t = 0 :=
  perturbedClosedLoopSol_eq_zero_of_settling_le hκ hκ'_cont hderiv hκ'_pos hκ'_le hρ₁ hρ₃ hΔ hγ
    hγ_init ((mul_le_of_le_one_right hρ₁.le (hκ.apply_lt_one (abs_nonneg x₀)).le).trans ht)

end ContinuousPerturbed

/-! ## 3. Consistent Discretization of Perturbed Systems and Proposition 10 (Section 4.2) -/

section DiscretePerturbed

/-- Transformed signum gain `β = 1 / ρ₁ + ρ₃ * κ' 0` in Eq. (11). -/
noncomputable def perturbedTransformedGain (κ' : ℝ → ℝ) (ρ₁ ρ₃ : ℝ) : ℝ :=
  1 / ρ₁ + ρ₃ * κ' 0

/-- Definitional unfolding of `perturbedTransformedGain`. -/
theorem perturbedTransformedGain_def (κ' : ℝ → ℝ) (ρ₁ ρ₃ : ℝ) :
    perturbedTransformedGain κ' ρ₁ ρ₃ = 1 / ρ₁ + ρ₃ * κ' 0 := rfl

/-- Transformed perturbation `f(t, x) = κ' |x| * Δ t x` in Eq. (11). -/
noncomputable def perturbedTransformedPerturb (κ' : ℝ → ℝ) (Δ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  κ' |x| * Δ t x

/-- Definitional unfolding of `perturbedTransformedPerturb`. -/
theorem perturbedTransformedPerturb_def (κ' : ℝ → ℝ) (Δ : ℝ → ℝ → ℝ) (t x : ℝ) :
    perturbedTransformedPerturb κ' Δ t x = κ' |x| * Δ t x := rfl

/-- Uniform bound `|perturbedTransformedPerturb κ' Δ t x| ≤ κ' 0 * δ` when `0 ≤ κ' |x| ≤ κ' 0`
and `|Δ t x| ≤ δ`. -/
theorem abs_perturbedTransformedPerturb_le {κ' : ℝ → ℝ} {Δ : ℝ → ℝ → ℝ} {δ : ℝ}
    (hκ'_nn : ∀ r ≥ 0, 0 ≤ κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |perturbedTransformedPerturb κ' Δ t x| ≤ κ' 0 * δ := by
  rw [perturbedTransformedPerturb_def, abs_mul, abs_of_nonneg (hκ'_nn |x| (abs_nonneg x))]
  exact mul_le_mul (hκ'_le |x| (abs_nonneg x)) (hΔ t ht x) (abs_nonneg _) (hκ'_nn 0 le_rfl)

/-- Implicit Euler step `z' ∈ z - h * β * sgn(z') + h * f(t, x)` (Eq. (12))
expressed in original coordinates via `z = y_0(x)` and `z' = y_0(x')`. -/
def isImplicitEulerPerturbedStep (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ)
    (t x x' : ℝ) : Prop :=
  ∃ η ∈ setValuedSgn (signedClassKOnePow κ 0 x'),
    signedClassKOnePow κ 0 x' =
      signedClassKOnePow κ 0 x - h * perturbedTransformedGain κ' ρ₁ ρ₃ * η +
        h * perturbedTransformedPerturb κ' Δ t x

/-- Explicit consistent discrete-time update (Eq. (13)):
`x' = κ⁻¹ (max (|κ |x| * scalarSgn x + h * f(t, x)| - h * β) 0) *
scalarSgn (κ |x| * scalarSgn x + h * f(t, x))`. -/
noncomputable def perturbedDiscreteStep (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  let w := signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x
  classKOneInv κ (max (|w| - h * perturbedTransformedGain κ' ρ₁ ρ₃) 0) * scalarSgn w

/-- Definitional unfolding of `perturbedDiscreteStep`. -/
theorem perturbedDiscreteStep_def (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ) (t x : ℝ) :
    perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x =
      classKOneInv κ
          (max (|signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x| -
            h * perturbedTransformedGain κ' ρ₁ ρ₃) 0) *
        scalarSgn (signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x) := rfl

/-- Resolvent form of `perturbedDiscreteStep`:
`perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x = signumResolvent κ 0 (h * β) (y_0(x) + h * f(t, x))`. -/
theorem perturbedDiscreteStep_eq_signumResolvent (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ)
    (Δ : ℝ → ℝ → ℝ) (t x : ℝ) :
    perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x =
      signumResolvent κ 0 (h * perturbedTransformedGain κ' ρ₁ ρ₃)
        (signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x) := by
  rw [perturbedDiscreteStep_def, signumResolvent_def, sub_zero, div_one, Real.rpow_one]

/-- Exact equivalence between the explicit consistent update (Eq. (13)) and
the implicit Euler inclusion (Eq. (12)). -/
theorem perturbedDiscreteStep_iff_isImplicitEulerPerturbedStep {κ κ' : ℝ → ℝ}
    {ρ₁ ρ₃ δ h : ℝ} {Δ : ℝ → ℝ → ℝ} (hκ : IsClassKOne κ) (hκ'_nn : ∀ r ≥ 0, 0 ≤ κ' r)
    (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0) (hρ₁ : 0 < ρ₁) (hδ : 0 ≤ δ) (hρ₃ : δ ≤ ρ₃)
    (hh : 0 < h) (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x x' : ℝ) :
    x' = perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x ↔
      isImplicitEulerPerturbedStep κ κ' ρ₁ ρ₃ h Δ t x x' := by
  set β : ℝ := perturbedTransformedGain κ' ρ₁ ρ₃
  set w : ℝ := signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x
  have hβ_pos : 0 < β := by
    dsimp only [β, perturbedTransformedGain]
    have h1 : 0 < 1 / ρ₁ := one_div_pos.mpr hρ₁
    have h2 : 0 ≤ ρ₃ * κ' 0 := mul_nonneg (hδ.trans hρ₃) (hκ'_nn 0 le_rfl)
    linarith
  have hw_abs : |w| < h * β + 1 := by
    have h1 : |w| ≤ |signedClassKOnePow κ 0 x| + |h * perturbedTransformedPerturb κ' Δ t x| :=
      abs_add_le _ _
    have h2 : |signedClassKOnePow κ 0 x| < 1 := abs_signedClassKOnePow_lt_one hκ zero_lt_one x
    have h3 : |h * perturbedTransformedPerturb κ' Δ t x| ≤ h * (κ' 0 * δ) := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left
        (abs_perturbedTransformedPerturb_le hκ'_nn hκ'_le hΔ ht x) hh.le
    have h4 : κ' 0 * δ ≤ β := by
      dsimp only [β, perturbedTransformedGain]
      nlinarith [hκ'_nn 0 le_rfl, one_div_pos.mpr hρ₁]
    nlinarith
  have hw_mem : w ∈ Set.Ioo (-(h * β) - 1) (h * β + 1) := by
    have habs := abs_lt.mp hw_abs
    exact ⟨by linarith [habs.1], habs.2⟩
  rw [perturbedDiscreteStep_eq_signumResolvent,
    ← mem_shiftedSignumSet_iff_eq_signumResolvent hκ zero_lt_one (mul_pos hh hβ_pos) hw_mem,
    isImplicitEulerPerturbedStep, shiftedSignumSet_def]
  have hsgn : setValuedSgn (signedClassKOnePow κ 0 x') = setValuedSgn x' := by
    rcases lt_trichotomy x' 0 with hx | rfl | hx
    · have hneg : signedClassKOnePow κ 0 x' < 0 := by
        have h := scalarSgn_signedClassKOnePow hκ 0 x'
        rw [scalarSgn_of_neg hx] at h
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hpos
        · rw [← h0, scalarSgn_zero] at h; norm_num at h
        · rw [scalarSgn_of_pos hpos] at h; norm_num at h
      rw [setValuedSgn_of_neg hneg, setValuedSgn_of_neg hx]
    · rw [signedClassKOnePow_zero, setValuedSgn_zero]
    · have hpos : 0 < signedClassKOnePow κ 0 x' := by
        have h := scalarSgn_signedClassKOnePow hκ 0 x'
        rw [scalarSgn_of_pos hx] at h
        by_contra hnp; push Not at hnp
        rcases hnp.eq_or_lt with h0 | hneg
        · rw [h0, scalarSgn_zero] at h; norm_num at h
        · rw [scalarSgn_of_neg hneg] at h; norm_num at h
      rw [setValuedSgn_of_pos hpos, setValuedSgn_of_pos hx]
  rw [hsgn]
  have hmul_id : ∀ η ∈ setValuedSgn x',
      (κ |x'| ^ (1 - (0 : ℝ)) + h * β) * η = signedClassKOnePow κ 0 x' + h * β * η := by
    intro η hη
    rcases lt_trichotomy x' 0 with hx | rfl | hx
    · rw [setValuedSgn_of_neg hx, mem_singleton_iff] at hη; subst hη
      rw [signedClassKOnePow_def, scalarSgn_of_neg hx]; ring
    · simp [hκ.map_zero]
    · rw [setValuedSgn_of_pos hx, mem_singleton_iff] at hη; subst hη
      rw [signedClassKOnePow_def, scalarSgn_of_pos hx]; ring
  exact ⟨fun ⟨η, hη, heq⟩ ↦ ⟨η, hη, by linarith [hmul_id η hη]⟩,
    fun ⟨η, hη, heq⟩ ↦ ⟨η, hη, by linarith [hmul_id η hη]⟩⟩

/-- Discrete-time sequence generated by the consistent discretization (Eq. (13))
with sample times `t_k = k * h` starting from `x₀`. -/
noncomputable def perturbedDiscreteSeq (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ)
    (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ ((k : ℝ) * h)
      (perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k)

@[simp]
theorem perturbedDiscreteSeq_zero_step (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ 0 = x₀ := rfl

@[simp]
theorem perturbedDiscreteSeq_succ_step (κ κ' : ℝ → ℝ) (ρ₁ ρ₃ h : ℝ) (Δ : ℝ → ℝ → ℝ)
    (x₀ : ℝ) (k : ℕ) :
    perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ (k + 1) =
      perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ ((k : ℝ) * h)
        (perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k) := rfl

/-- One-step amplitude bound
`|perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x| ≤ exactDiscreteStep κ ρ₁ 0 h |x|` matching
lines 320–326 of `arXiv:2001.08318v1`. -/
theorem abs_perturbedDiscreteStep_le {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ h : ℝ} {Δ : ℝ → ℝ → ℝ}
    (hκ : IsClassKOne κ) (hκ'_nn : ∀ r ≥ 0, 0 ≤ κ' r) (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0)
    (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hh : 0 ≤ h)
    (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |perturbedDiscreteStep κ κ' ρ₁ ρ₃ h Δ t x| ≤ exactDiscreteStep κ ρ₁ 0 h |x| := by
  set w : ℝ := signedClassKOnePow κ 0 x + h * perturbedTransformedPerturb κ' Δ t x
  have hw_bound : |w| - h * perturbedTransformedGain κ' ρ₁ ρ₃ ≤ κ |x| - h / ρ₁ := by
    have htri : |w| ≤ |signedClassKOnePow κ 0 x| + |h * perturbedTransformedPerturb κ' Δ t x| :=
      abs_add_le _ _
    have h1 : |signedClassKOnePow κ 0 x| ≤ κ |x| := by
      rw [signedClassKOnePow_def, sub_zero, Real.rpow_one, abs_mul,
        abs_of_nonneg (hκ.apply_nonneg (abs_nonneg x))]
      exact mul_le_of_le_one_right (hκ.apply_nonneg (abs_nonneg x)) (abs_scalarSgn_le_one x)
    have h2 : |h * perturbedTransformedPerturb κ' Δ t x| ≤ h * (κ' 0 * δ) := by
      rw [abs_mul, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left
        (abs_perturbedTransformedPerturb_le hκ'_nn hκ'_le hΔ ht x) hh
    have h3 : 0 ≤ h * (κ' 0 * (ρ₃ - δ)) :=
      mul_nonneg hh (mul_nonneg (hκ'_nn 0 le_rfl) (sub_nonneg.mpr hρ₃))
    rw [perturbedTransformedGain_def]
    linarith [show h * (1 / ρ₁ + ρ₃ * κ' 0) = h / ρ₁ + h * (κ' 0 * δ) + h * (κ' 0 * (ρ₃ - δ))
      by ring]
  have harg_lt : max (|w| - h * perturbedTransformedGain κ' ρ₁ ρ₃) 0 < 1 :=
    max_lt (hw_bound.trans_lt (by linarith [div_nonneg hh hρ₁.le, hκ.apply_lt_one (abs_nonneg x)]))
      zero_lt_one
  have hrhs_lt : max (κ |x| - h / ρ₁) 0 < 1 :=
    max_lt (by linarith [div_nonneg hh hρ₁.le, hκ.apply_lt_one (abs_nonneg x)]) zero_lt_one
  rw [perturbedDiscreteStep_def, abs_mul, abs_of_nonneg (classKOneInv_nonneg κ _)]
  calc classKOneInv κ (max (|w| - h * perturbedTransformedGain κ' ρ₁ ρ₃) 0) * |scalarSgn w|
      ≤ classKOneInv κ (max (|w| - h * perturbedTransformedGain κ' ρ₁ ρ₃) 0) * 1 :=
        mul_le_mul_of_nonneg_left (abs_scalarSgn_le_one w) (classKOneInv_nonneg κ _)
    _ = classKOneInv κ (max (|w| - h * perturbedTransformedGain κ' ρ₁ ρ₃) 0) := mul_one _
    _ ≤ classKOneInv κ (max (κ |x| - h / ρ₁) 0) :=
        hκ.strictMonoOn_classKOneInv.monotoneOn ⟨le_max_right _ _, harg_lt⟩
          ⟨le_max_right _ _, hrhs_lt⟩ (max_le_max_right 0 hw_bound)
    _ = exactDiscreteStep κ ρ₁ 0 h |x| := by
        rw [exactDiscreteStep_of_nonneg hκ hρ₁ zero_lt_one hh (abs_nonneg x),
          sub_zero, div_one, Real.rpow_one, Real.rpow_one]

/-- Dominance bound `|perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k| ≤ exactDiscreteSeq κ ρ₁ 0 h |x₀| k`
for all `k : ℕ` proved via `discrete_comparison_le_of_monotone` (Appendix B, Lemma 13). -/
theorem abs_perturbedDiscreteSeq_le_exactDiscreteSeq {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ h : ℝ}
    {Δ : ℝ → ℝ → ℝ} (hκ : IsClassKOne κ) (hκ'_nn : ∀ r ≥ 0, 0 ≤ κ' r)
    (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0) (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hh : 0 ≤ h)
    (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ) (x₀ : ℝ) (k : ℕ) :
    |perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k| ≤ exactDiscreteSeq κ ρ₁ 0 h |x₀| k :=
  discrete_comparison_le_of_monotone
    (monotone_exactDiscreteStep hκ hρ₁ zero_lt_one hh)
    (u := exactDiscreteSeq κ ρ₁ 0 h |x₀|)
    (v := fun n ↦ |perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ n|)
    (fun _ ↦ rfl)
    (fun n ↦ abs_perturbedDiscreteStep_le hκ hκ'_nn hκ'_le hρ₁ hρ₃ hh hΔ
      (mul_nonneg (Nat.cast_nonneg n) hh) _)
    le_rfl k

/-- **Section 4.2, Proposition 10.** For every initial state `x₀ : ℝ` and every step
`k ≥ ⌈ρ₁ / h⌉`, the consistent discretization of the closed-loop perturbed system satisfies
`perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k = 0`. -/
theorem perturbedDiscreteSeq_eq_zero_of_ceil_le {κ κ' : ℝ → ℝ} {ρ₁ ρ₃ δ h : ℝ}
    {Δ : ℝ → ℝ → ℝ} (hκ : IsClassKOne κ) (hκ'_nn : ∀ r ≥ 0, 0 ≤ κ' r)
    (hκ'_le : ∀ r ≥ 0, κ' r ≤ κ' 0) (hρ₁ : 0 < ρ₁) (hρ₃ : δ ≤ ρ₃) (hh : 0 < h)
    (hΔ : ∀ t ≥ 0, ∀ x : ℝ, |Δ t x| ≤ δ) (x₀ : ℝ) {k : ℕ}
    (hk : Nat.ceil (ρ₁ / h) ≤ k) :
    perturbedDiscreteSeq κ κ' ρ₁ ρ₃ h Δ x₀ k = 0 := by
  have hle := abs_perturbedDiscreteSeq_le_exactDiscreteSeq hκ hκ'_nn hκ'_le hρ₁ hρ₃ hh.le hΔ x₀ k
  rw [exactDiscreteSeq_eq_zero_of_ceil_le hκ hρ₁ zero_lt_one hh |x₀| hk] at hle
  exact abs_nonpos_iff.mp hle

end DiscretePerturbed

/-! ## 4. Sinusoidally Perturbed Arctangent Benchmark (Example 11) -/

section ExampleThree

/-- Bounded sinusoidal perturbation `Δ(t, x) = sin(10 * π * t)` from Example 11 of
`arXiv:2001.08318v1`. -/
noncomputable def exampleThreePerturb (t _x : ℝ) : ℝ :=
  Real.sin (10 * Real.pi * t)

/-- Definitional unfolding of `exampleThreePerturb`. -/
theorem exampleThreePerturb_def (t x : ℝ) :
    exampleThreePerturb t x = Real.sin (10 * Real.pi * t) := rfl

/-- Uniform disturbance bound `|exampleThreePerturb t x| ≤ 1`. -/
theorem abs_exampleThreePerturb_le_one (t x : ℝ) :
    |exampleThreePerturb t x| ≤ 1 :=
  Real.abs_sin_le_one _

/-- **Example 11.** With `κ(r) = (2 / π) * arctan(r)`, `ρ₁ = 1`, `ρ₃ = 1.1`, `x₀ = 10`,
`Δ(t, x) = sin(10 * π * t)`, and `h = 0.05`, the consistent discretization satisfies `x_k = 0` for
all `k ≥ 20 = ⌈1 / 0.05⌉`. -/
theorem exampleThreePerturbedSeq_eq_zero {k : ℕ} (hk : 20 ≤ k) :
    perturbedDiscreteSeq (arctanClassKOne 1) (fun r ↦ 2 / (Real.pi * (1 + r ^ 2)))
      1 (11 / 10) (1 / 20) exampleThreePerturb 10 k = 0 := by
  refine perturbedDiscreteSeq_eq_zero_of_ceil_le (isClassKOne_arctanClassKOne one_pos)
    (fun r _ ↦ by positivity)
    (fun r _ ↦ ?_)
    one_pos (by norm_num : (1 : ℝ) ≤ 11 / 10) (by norm_num)
    (fun t _ x ↦ abs_exampleThreePerturb_le_one t x) 10 ?_
  · have h0 : deriv (arctanClassKOne 1) 0 = 2 / Real.pi := by
      simpa using (hasDerivAt_arctanClassKOne 1 0).deriv
    have hr : deriv (arctanClassKOne 1) r = 2 / (Real.pi * (1 + r ^ 2)) := by
      simpa using (hasDerivAt_arctanClassKOne 1 r).deriv
    have hle := deriv_arctanClassKOne_le_zero one_pos r
    rw [hr, h0] at hle
    simpa using hle
  · have hceil : Nat.ceil ((1 : ℝ) / (1 / 20)) ≤ 20 := by norm_num
    exact hceil.trans hk

end ExampleThree

end Papers.arxiv_2001_08318
