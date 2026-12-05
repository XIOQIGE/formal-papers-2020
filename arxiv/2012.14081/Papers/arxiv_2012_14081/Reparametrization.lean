module

/- Source paper attribution (adapted work):
   Adapted from Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and
   Francisco Louzada, "Objective Bayesian analysis for the differential entropy of the Gamma
   distribution", arXiv:2012.14081 (v1), https://arxiv.org/abs/2012.14081. Copyright © 2020 the
   authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5 disclaimer of warranties). This file is an AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.InformationTheory.Entropy.Gamma

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Entropy Reparametrization, Fisher Information, and Initial Estimators for the Gamma Model

This module formalizes the frequentist and differential-geometric foundations of objective Bayesian
inference for the differential entropy of the two-parameter Gamma distribution from Sections 1–4 of
Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and Francisco Louzada,
*Objective Bayesian analysis for the differential entropy of the Gamma distribution*
(`arXiv:2012.14081v1`).

## Main declarations

- `gammaBaseRate`, `gammaEntropyReparamHomeomorph`: base rate
  `δ₁(W)` and parameter-space homeomorphism `(α, β) ↦ (α, H(α, β))`.
- `gammaEntropyLikelihood`, `gammaReparamSigma`,
  `gammaEntropyLogLikelihood`,
  `prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood`,
  `hasDerivAt_gammaEntropyLogLikelihood_right`,
  `hasDerivAt_gammaEntropyLogLikelihood_left`: reparametrized likelihood kernel,
  log-likelihood, and exact score derivatives.
- `gammaReparamJacobian`, `gammaRateScore`,
  `gammaRateFisherMatrix`, `gammaWHToRateJacobian`,
  `gammaEntropyFisherMatrix`,
  `gammaWHToRateJacobian_transpose_mul_gammaRateFisherMatrix_mul`,
  `gammaEntropyFisherMatrix_inv_one_one`,
  `gammaEntropyConfInterval`: reparametrization Jacobians, Fisher information
  matrices in `(α, β)` and `(W, H)` coordinates, positive definiteness, inverse variance entry, and
  asymptotic entropy confidence interval.
- `mcBias`, `mcMSE`, `mcBias_sq_le_mcMSE`,
  `louzadaRamosLogCov`, `louzadaRamosAlpha`,
  `louzadaRamosBeta`, `louzadaRamosInitW`,
  `louzadaRamosInitH`, `louzadaRamosAlpha_pos`,
  `louzadaRamosBeta_pos`: Monte Carlo error metrics and Louzada–Ramos closed-form
  initial estimators.

## Source correspondence

- `arXiv:2012.14081v1`, Section 1 & Section 2:
  `gammaBaseRate`, `gammaEntropyReparamHomeomorph`.
- `arXiv:2012.14081v1`, Section 2:
  `gammaEntropyLikelihood`,
  `prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood`,
  `gammaReparamSigma`, `gammaEntropyLogLikelihood`,
  `gammaEntropyLogLikelihood_eq_log`,
  `hasDerivAt_gammaEntropyLogLikelihood_right`,
  `hasDerivAt_gammaEntropyLogLikelihood_left`.
- `arXiv:2012.14081v1`, Section 2 & Section 3:
  `gammaReparamJacobian`, `gammaReparamJacobian_det`,
  `gammaRateFisherMatrix`, `posDef_gammaRateFisherMatrix`,
  `gammaEntropyFisherMatrix`,
  `gammaWHToRateJacobian_transpose_mul_gammaRateFisherMatrix_mul`,
  `posDef_gammaEntropyFisherMatrix`,
  `gammaEntropyFisherMatrix_inv_one_one`,
  `gammaEntropyConfInterval`.
- `arXiv:2012.14081v1`, Section 4:
  `mcBias`, `mcMSE`, `mcBias_sq_le_mcMSE`,
  `louzadaRamosLogCov`, `louzadaRamosLogCov_eq_half_sum`,
  `louzadaRamosLogCov_pos`, `louzadaRamosAlpha`,
  `louzadaRamosBeta`, `louzadaRamosInitW`,
  `louzadaRamosInitH`, `louzadaRamosBeta_pos`,
  `louzadaRamosAlpha_pos`,
  `gammaRateOfEntropy_louzadaRamosInit`.

## Formalization Notes

- In Section 1, prose refers to `β > 0` as a scale parameter, whereas the
  displayed density `β^α / Γ(α) * x^(α - 1) * e^(-β x)` uses `β` as the rate parameter (matching
  `ProbabilityTheory.gammaPDFReal`).
- In Section 2, the reparametrized likelihood `L(W, H | x)` drops the
  parameter-free product factor `∏ i, x_i⁻¹` relative to `∏ i, f(x_i | W, δ(W, H))`;
  `prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood` records this exact factorization.
- In Section 2 (`\label{eq6}` and the score displays immediately following), the displayed
  log-likelihood omits the sample-size factor `n` on `W log δ(W, H) - log Γ(W)`, and the displayed
  score equations omit `n` on `log δ(W, H) - ψ(W)`, `σ W`, and `-W` while reversing the sign of
  `∑ i, log x_i`. `gammaEntropyLogLikelihood` formalizes `log L(W, H | x)` with exact `n`-factors
  (`gammaEntropyLogLikelihood_eq_log`), recovering the `n = 1` log-likelihood and zero-mean score
  derivatives with the repaired `+ log x` sign.
- In Section 2, the displayed asymptotic confidence interval uses the per-observation inverse
  Fisher variance `(I(W, H)⁻¹)₂₂ = (1 - W)² ψ'(W) + 2 - W` without dividing by `n`;
  `gammaEntropyConfInterval` records the displayed interval expression alongside
  `gammaEntropyFisherMatrix_inv_one_one`.
- In Section 4, the displayed Monte Carlo mean squared error omits `=` between `\mathrm{MSE}_H` and
  `∑_{i=1}^N (\hat{H}_i - H)² / N`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2012_14081

open Real MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Entropy Reparametrization Bijection and Base Rate -/

private lemma ne_neg_nat_of_pos {w : ℝ} (hw : 0 < w) (m : ℕ) : w ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_natCast_ne_zero_of_pos {w : ℝ} (hw : 0 < w) (k : ℕ) : w + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasDerivAt_log_Gamma_of_pos {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun w' : ℝ ↦ Real.log (Real.Gamma w')) (Real.digamma w) w :=
  Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hw)

private lemma hasDerivAt_digamma_of_pos {w : ℝ} (hw : 0 < w) :
    HasDerivAt Real.digamma (Real.polygamma 1 w) w := by
  have hd : DifferentiableAt ℝ Real.digamma w := by
    simpa only [funext Real.polygamma_zero] using
      Real.differentiableAt_polygamma 0 (add_natCast_ne_zero_of_pos hw)
  simpa only [← Real.polygamma_one] using hd.hasDerivAt

/-- Base rate factor `δ₁(w) = exp (w + log Γ(w) + (1 - w) ψ(w))` separating the shape-dependent
part of `InformationTheory.gammaRateOfEntropy` from `exp (-h)`. -/
noncomputable def gammaBaseRate (w : ℝ) : ℝ :=
  Real.exp (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w)

/-- Definitional unfolding of `gammaBaseRate`. -/
theorem gammaBaseRate_def (w : ℝ) :
    gammaBaseRate w = Real.exp (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w) := (rfl)

/-- For every `w : ℝ`, `gammaBaseRate w` is strictly positive. -/
theorem gammaBaseRate_pos (w : ℝ) : 0 < gammaBaseRate w := Real.exp_pos _

@[simp, grind =]
theorem log_gammaBaseRate (w : ℝ) :
    Real.log (gammaBaseRate w) = w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w := by
  rw [gammaBaseRate_def, Real.log_exp]

@[simp, grind =]
theorem log_gammaRateOfEntropy (w h : ℝ) :
    Real.log (InformationTheory.gammaRateOfEntropy w h) =
      w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w - h := by
  rw [InformationTheory.gammaRateOfEntropy_def, Real.log_exp]

/-- Multiplicative separation `δ(w, h) = δ₁(w) * exp (-h)` of the reparametrized Gamma rate. -/
theorem gammaRateOfEntropy_eq_gammaBaseRate_mul_exp_neg (w h : ℝ) :
    InformationTheory.gammaRateOfEntropy w h = gammaBaseRate w * Real.exp (-h) := by
  rw [InformationTheory.gammaRateOfEntropy_def, gammaBaseRate_def, sub_eq_add_neg, Real.exp_add]

/-- For `w > 0`, `gammaBaseRate w = Γ(w) * exp (w + (1 - w) * ψ(w))`. -/
theorem gammaBaseRate_eq_Gamma_mul_exp {w : ℝ} (hw : 0 < w) :
    gammaBaseRate w = Real.Gamma w * Real.exp (w + (1 - w) * Real.digamma w) := by
  rw [gammaBaseRate_def,
    show w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w =
      Real.log (Real.Gamma w) + (w + (1 - w) * Real.digamma w) by ring,
    Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hw)]

/-- Homeomorphism `(α, β) ↦ (α, H(α, β))` from the open positive quadrant
`{p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}` of Gamma shape-rate parameters onto the open right half-plane
`{q : ℝ × ℝ // 0 < q.1}` of shape-entropy parameters `(W, H)`. -/
noncomputable def gammaEntropyReparamHomeomorph :
    {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ≃ₜ {q : ℝ × ℝ // 0 < q.1} where
  toFun p := ⟨(p.1.1, InformationTheory.gammaDiffEntropyReal p.1.1 p.1.2), p.2.1⟩
  invFun q :=
    ⟨(q.1.1, InformationTheory.gammaRateOfEntropy q.1.1 q.1.2),
      ⟨q.2, InformationTheory.gammaRateOfEntropy_pos q.1.1 q.1.2⟩⟩
  left_inv p :=
    Subtype.ext
      (Prod.ext rfl (InformationTheory.gammaRateOfEntropy_gammaDiffEntropyReal p.2.1 p.2.2))
  right_inv q :=
    Subtype.ext
      (Prod.ext rfl (InformationTheory.gammaDiffEntropyReal_gammaRateOfEntropy q.2 q.1.2))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_)
      _
    rw [continuous_iff_continuousAt]
    intro p
    have hp1 : ContinuousAt (fun x : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ x.1.1) p :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hp2 : ContinuousAt (fun x : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ x.1.2) p :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have hlog2 := (Real.continuousAt_log p.2.2.ne').comp_of_eq hp2 rfl
    have hlogG := (hasDerivAt_log_Gamma_of_pos p.2.1).continuousAt.comp_of_eq hp1 rfl
    have hdig := (hasDerivAt_digamma_of_pos p.2.1).continuousAt.comp_of_eq hp1 rfl
    have hc1 : ContinuousAt (fun _ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ (1 : ℝ)) p :=
      continuousAt_const
    have hsum := ((hp1.sub hlog2).add hlogG).add ((hc1.sub hp1).mul hdig)
    refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
      InformationTheory.gammaDiffEntropyReal_def]
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_)
      _
    rw [continuous_iff_continuousAt]
    intro q
    have hq1 : ContinuousAt (fun y : {q : ℝ × ℝ // 0 < q.1} ↦ y.1.1) q :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hq2 : ContinuousAt (fun y : {q : ℝ × ℝ // 0 < q.1} ↦ y.1.2) q :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have hlogG := (hasDerivAt_log_Gamma_of_pos q.2).continuousAt.comp_of_eq hq1 rfl
    have hdig := (hasDerivAt_digamma_of_pos q.2).continuousAt.comp_of_eq hq1 rfl
    have hc1 : ContinuousAt (fun _ : {q : ℝ × ℝ // 0 < q.1} ↦ (1 : ℝ)) q := continuousAt_const
    have hlin : ContinuousAt
        (fun y : {q : ℝ × ℝ // 0 < q.1} ↦
          y.1.1 + Real.log (Real.Gamma y.1.1) + (1 - y.1.1) * Real.digamma y.1.1 - y.1.2) q := by
      refine (((hq1.add hlogG).add ((hc1.sub hq1).mul hdig)).sub hq2).congr
        (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    have hexp := Real.continuous_exp.continuousAt.comp_of_eq hlin rfl
    exact hexp.congr (Eventually.of_forall fun y ↦
      (InformationTheory.gammaRateOfEntropy_def y.1.1 y.1.2).symm)

@[simp, grind =]
theorem gammaEntropyReparamHomeomorph_apply (p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}) :
    gammaEntropyReparamHomeomorph p =
      ⟨(p.1.1, InformationTheory.gammaDiffEntropyReal p.1.1 p.1.2), p.2.1⟩ := (rfl)

@[simp, grind =]
theorem gammaEntropyReparamHomeomorph_symm_apply (q : {q : ℝ × ℝ // 0 < q.1}) :
    gammaEntropyReparamHomeomorph.symm q =
      ⟨(q.1.1, InformationTheory.gammaRateOfEntropy q.1.1 q.1.2),
        ⟨q.2, InformationTheory.gammaRateOfEntropy_pos q.1.1 q.1.2⟩⟩ := (rfl)

/-! ### 2. Reparametrized Likelihood, Log-Likelihood, and Score Derivatives -/

/-- Reparametrized Gamma likelihood kernel
`δ(w, h)^(n w) / Γ(w)^n * (∏ i, x_i^w) * exp (-δ(w, h) * ∑ i, x_i)` in `(W, H)` coordinates. -/
noncomputable def gammaEntropyLikelihood {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) : ℝ :=
  InformationTheory.gammaRateOfEntropy w h ^ ((n : ℝ) * w) / Real.Gamma w ^ n *
    (∏ i, x i ^ w) * Real.exp (-InformationTheory.gammaRateOfEntropy w h * ∑ i, x i)

/-- Definitional unfolding of `gammaEntropyLikelihood`. -/
theorem gammaEntropyLikelihood_def {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) :
    gammaEntropyLikelihood x w h =
      InformationTheory.gammaRateOfEntropy w h ^ ((n : ℝ) * w) / Real.Gamma w ^ n *
        (∏ i, x i ^ w) * Real.exp (-InformationTheory.gammaRateOfEntropy w h * ∑ i, x i) := (rfl)

/-- For `w > 0` and positive observations `∀ i, 0 < x i`, `gammaEntropyLikelihood x w h` is strictly
positive. -/
theorem gammaEntropyLikelihood_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) (h : ℝ) :
    0 < gammaEntropyLikelihood x w h := by
  rw [gammaEntropyLikelihood_def]
  have hrate := InformationTheory.gammaRateOfEntropy_pos w h
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hrate _)
    (pow_pos (Real.Gamma_pos_of_pos hw) n))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) w)) (Real.exp_pos _)

/-- Exact factorization relating the `n`-sample product Gamma density
`∏ i, gammaPDFReal w (gammaRateOfEntropy w h) (x i)` to `gammaEntropyLikelihood x w h` via the
parameter-free factor `∏ i, (x i)⁻¹`. -/
theorem prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) (h : ℝ) :
    (∏ i, gammaPDFReal w (InformationTheory.gammaRateOfEntropy w h) (x i)) =
      (∏ i, (x i)⁻¹) * gammaEntropyLikelihood x w h := by
  have hδ : 0 < InformationTheory.gammaRateOfEntropy w h :=
    InformationTheory.gammaRateOfEntropy_pos w h
  have hG : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
  have hterm : ∀ i : Fin n, gammaPDFReal w (InformationTheory.gammaRateOfEntropy w h) (x i) =
      (InformationTheory.gammaRateOfEntropy w h ^ w / Real.Gamma w) * ((x i)⁻¹ * x i ^ w) *
        Real.exp (-(InformationTheory.gammaRateOfEntropy w h * x i)) := fun i ↦ by
    have hxi : x i ^ (w - 1) = (x i)⁻¹ * x i ^ w := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hx i), show -1 + w = w - 1 by ring]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hx i).le, hxi]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hsum : (∑ i : Fin n, -(InformationTheory.gammaRateOfEntropy w h * x i)) =
      -InformationTheory.gammaRateOfEntropy w h * ∑ i, x i := by
    simp_rw [← neg_mul]; rw [← Finset.mul_sum]
  rw [div_pow, hsum, gammaEntropyLikelihood_def, mul_comm (n : ℝ) w, Real.rpow_mul hδ.le,
    Real.rpow_natCast]
  field_simp [hG]

/-- Auxiliary trigamma factor `σ(w) = 1 + (1 - w) ψ'(w)` governing the shape derivative of
`InformationTheory.gammaRateOfEntropy` and the reparametrized Fisher information matrix. -/
noncomputable def gammaReparamSigma (w : ℝ) : ℝ :=
  1 + (1 - w) * Real.polygamma 1 w

/-- Definitional unfolding of `gammaReparamSigma`. -/
theorem gammaReparamSigma_def (w : ℝ) :
    gammaReparamSigma w = 1 + (1 - w) * Real.polygamma 1 w := (rfl)

private lemma hasDerivAt_log_gammaRateOfEntropy_right (w h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ Real.log (InformationTheory.gammaRateOfEntropy w h')) (-1) h := by
  have hd := (hasDerivAt_id' h).const_sub (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun h' ↦ log_gammaRateOfEntropy w h')

private lemma hasDerivAt_log_gammaRateOfEntropy_left {w : ℝ} (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun w' : ℝ ↦ Real.log (InformationTheory.gammaRateOfEntropy w' h))
      (gammaReparamSigma w) w := by
  have hmul := ((hasDerivAt_id' w).const_sub (1 : ℝ)).fun_mul (hasDerivAt_digamma_of_pos hw)
  have hsum := ((hasDerivAt_id' w).fun_add (hasDerivAt_log_Gamma_of_pos hw)).fun_add hmul
  have hall := hsum.sub_const h
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)).congr_deriv ?_
  · exact log_gammaRateOfEntropy w' h
  · rw [gammaReparamSigma_def]; ring

/-- Partial derivative `∂/∂h δ(w, h) = -δ(w, h)` of `InformationTheory.gammaRateOfEntropy` with
respect to entropy `h`. -/
theorem hasDerivAt_gammaRateOfEntropy_right (w h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ InformationTheory.gammaRateOfEntropy w h')
      (-InformationTheory.gammaRateOfEntropy w h) h := by
  have hexp := (Real.hasDerivAt_exp (Real.log (InformationTheory.gammaRateOfEntropy w h))).comp h
    (hasDerivAt_log_gammaRateOfEntropy_right w h)
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun h' ↦ ?_)).congr_deriv ?_
  · rw [Function.comp_apply, log_gammaRateOfEntropy, ← InformationTheory.gammaRateOfEntropy_def]
  · rw [Real.exp_log (InformationTheory.gammaRateOfEntropy_pos w h)]; ring

/-- Partial derivative `∂/∂w δ(w, h) = σ(w) δ(w, h)` of `InformationTheory.gammaRateOfEntropy` with
respect to shape `w > 0`. -/
theorem hasDerivAt_gammaRateOfEntropy_left {w : ℝ} (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun w' : ℝ ↦ InformationTheory.gammaRateOfEntropy w' h)
      (gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h) w := by
  have hexp := (Real.hasDerivAt_exp (Real.log (InformationTheory.gammaRateOfEntropy w h))).comp w
    (hasDerivAt_log_gammaRateOfEntropy_left hw h)
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)).congr_deriv ?_
  · rw [Function.comp_apply, log_gammaRateOfEntropy, ← InformationTheory.gammaRateOfEntropy_def]
  · rw [Real.exp_log (InformationTheory.gammaRateOfEntropy_pos w h), mul_comm]

/-- Reparametrized `n`-sample Gamma log-likelihood
`n w log δ(w, h) - n log Γ(w) + w ∑ i, log x_i - δ(w, h) ∑ i, x_i`. -/
noncomputable def gammaEntropyLogLikelihood {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) : ℝ :=
  (n : ℝ) * w * Real.log (InformationTheory.gammaRateOfEntropy w h) -
    (n : ℝ) * Real.log (Real.Gamma w) + w * (∑ i, Real.log (x i)) -
    InformationTheory.gammaRateOfEntropy w h * (∑ i, x i)

/-- Definitional unfolding of `gammaEntropyLogLikelihood`. -/
theorem gammaEntropyLogLikelihood_def {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) :
    gammaEntropyLogLikelihood x w h =
      (n : ℝ) * w * Real.log (InformationTheory.gammaRateOfEntropy w h) -
        (n : ℝ) * Real.log (Real.Gamma w) + w * (∑ i, Real.log (x i)) -
        InformationTheory.gammaRateOfEntropy w h * (∑ i, x i) := (rfl)

/-- For `w > 0` and positive observations `∀ i, 0 < x i`, `gammaEntropyLogLikelihood x w h` equals
`Real.log (gammaEntropyLikelihood x w h)`. -/
theorem gammaEntropyLogLikelihood_eq_log {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {w : ℝ} (hw : 0 < w) (h : ℝ) :
    gammaEntropyLogLikelihood x w h = Real.log (gammaEntropyLikelihood x w h) := by
  let δ := InformationTheory.gammaRateOfEntropy w h
  have hδ : 0 < δ := InformationTheory.gammaRateOfEntropy_pos w h
  have hG : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw
  have hdiv : 0 < δ ^ ((n : ℝ) * w) / Real.Gamma w ^ n :=
    div_pos (Real.rpow_pos_of_pos hδ _) (pow_pos hG n)
  have hprod : 0 < ∏ i, x i ^ w := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) w
  have hprod_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ^ w ≠ 0 :=
    fun i _ ↦ (Real.rpow_pos_of_pos (hx i) w).ne'
  rw [gammaEntropyLikelihood_def,
    Real.log_mul (mul_pos hdiv hprod).ne' (Real.exp_pos _).ne',
    Real.log_mul hdiv.ne' hprod.ne',
    Real.log_div (Real.rpow_pos_of_pos hδ _).ne' (pow_pos hG n).ne',
    Real.log_rpow hδ, Real.log_pow, Real.log_prod hprod_ne, Real.log_exp]
  have hsum : (∑ i : Fin n, Real.log (x i ^ w)) = w * ∑ i, Real.log (x i) := by
    simp_rw [Real.log_rpow (hx _)]
    rw [← Finset.mul_sum]
  rw [hsum, gammaEntropyLogLikelihood_def]
  ring

/-- Entropy score derivative `∂/∂h ℓ(w, h | x) = -n w + δ(w, h) ∑ i, x_i` of
`gammaEntropyLogLikelihood`. -/
theorem hasDerivAt_gammaEntropyLogLikelihood_right {n : ℕ} (x : Fin n → ℝ) (w h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ gammaEntropyLogLikelihood x w h')
      (-(n : ℝ) * w + InformationTheory.gammaRateOfEntropy w h * ∑ i, x i) h := by
  have h1 := (hasDerivAt_log_gammaRateOfEntropy_right w h).const_mul ((n : ℝ) * w)
  have h2 := hasDerivAt_const h (-(n : ℝ) * Real.log (Real.Gamma w) + w * ∑ i, Real.log (x i))
  have h3 := (hasDerivAt_gammaRateOfEntropy_right w h).mul_const (∑ i, x i)
  refine (((h1.fun_add h2).fun_sub h3).congr_of_eventuallyEq
    (Eventually.of_forall fun h' ↦ ?_)).congr_deriv ?_
  · rw [gammaEntropyLogLikelihood_def]; ring
  · ring

/-- Shape score derivative
`∂/∂w ℓ(w, h | x) = n log δ(w, h) - n ψ(w) + ∑ i, log x_i + σ(w) (n w - δ(w, h) ∑ i, x_i)`
of `gammaEntropyLogLikelihood` for `w > 0`. -/
theorem hasDerivAt_gammaEntropyLogLikelihood_left {n : ℕ} (x : Fin n → ℝ)
    {w : ℝ} (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun w' : ℝ ↦ gammaEntropyLogLikelihood x w' h)
      ((n : ℝ) * Real.log (InformationTheory.gammaRateOfEntropy w h) -
        (n : ℝ) * Real.digamma w + (∑ i, Real.log (x i)) +
        gammaReparamSigma w *
          ((n : ℝ) * w - InformationTheory.gammaRateOfEntropy w h * ∑ i, x i)) w := by
  have h1 :=
    ((hasDerivAt_id' w).fun_mul (hasDerivAt_log_gammaRateOfEntropy_left hw h)).const_mul (n : ℝ)
  have h2 := (hasDerivAt_log_Gamma_of_pos hw).const_mul (n : ℝ)
  have h3 := (hasDerivAt_id' w).mul_const (∑ i, Real.log (x i))
  have h4 := (hasDerivAt_gammaRateOfEntropy_left hw h).mul_const (∑ i, x i)
  refine ((((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_of_eventuallyEq
    (Eventually.of_forall fun w' ↦ ?_)).congr_deriv ?_
  · rw [gammaEntropyLogLikelihood_def]; ring
  · ring

/-- Single-observation (`n = 1`) specialization of `gammaEntropyLogLikelihood`. -/
@[simp, grind =]
theorem gammaEntropyLogLikelihood_fin_one (x : Fin 1 → ℝ) (w h : ℝ) :
    gammaEntropyLogLikelihood x w h =
      w * Real.log (InformationTheory.gammaRateOfEntropy w h) - Real.log (Real.Gamma w) +
        w * Real.log (x 0) - InformationTheory.gammaRateOfEntropy w h * x 0 := by
  simp only [gammaEntropyLogLikelihood_def, Nat.cast_one, one_mul, Fin.sum_univ_one]

/-- Single-observation (`n = 1`) specialization of `hasDerivAt_gammaEntropyLogLikelihood_right`. -/
theorem hasDerivAt_gammaEntropyLogLikelihood_right_fin_one (x : Fin 1 → ℝ) (w h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ gammaEntropyLogLikelihood x w h')
      (-w + InformationTheory.gammaRateOfEntropy w h * x 0) h := by
  simpa only [Nat.cast_one, neg_one_mul, Fin.sum_univ_one] using
    hasDerivAt_gammaEntropyLogLikelihood_right x w h

/-- Single-observation (`n = 1`) specialization of `hasDerivAt_gammaEntropyLogLikelihood_left` for
`w > 0`. -/
theorem hasDerivAt_gammaEntropyLogLikelihood_left_fin_one (x : Fin 1 → ℝ)
    {w : ℝ} (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun w' : ℝ ↦ gammaEntropyLogLikelihood x w' h)
      (Real.log (InformationTheory.gammaRateOfEntropy w h) - Real.digamma w + Real.log (x 0) +
        gammaReparamSigma w * (w - InformationTheory.gammaRateOfEntropy w h * x 0)) w := by
  simpa only [Nat.cast_one, one_mul, Fin.sum_univ_one] using
    hasDerivAt_gammaEntropyLogLikelihood_left x hw h

/-! ### 3. Jacobian Matrix, Fisher Information Matrices, and Asymptotic Confidence Interval -/

/-- Reparametrization Jacobian matrix `J(h, w) = ∂(α, β) / ∂(H, W)` with rows `(α, β)` and columns
`(H, W)`, equal to `[[0, 1], [-δ(w, h), σ(w) δ(w, h)]]`. -/
noncomputable def gammaReparamJacobian (h w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1],
    ![-InformationTheory.gammaRateOfEntropy w h,
      gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h]]

/-- Definitional unfolding of `gammaReparamJacobian`. -/
theorem gammaReparamJacobian_def (h w : ℝ) :
    gammaReparamJacobian h w =
      Matrix.of ![![0, 1],
        ![-InformationTheory.gammaRateOfEntropy w h,
          gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h]] := (rfl)

@[simp, grind =]
theorem gammaReparamJacobian_zero_zero (h w : ℝ) : gammaReparamJacobian h w 0 0 = 0 := (rfl)
@[simp, grind =]
theorem gammaReparamJacobian_zero_one (h w : ℝ) : gammaReparamJacobian h w 0 1 = 1 := (rfl)
@[simp, grind =]
theorem gammaReparamJacobian_one_zero (h w : ℝ) :
    gammaReparamJacobian h w 1 0 = -InformationTheory.gammaRateOfEntropy w h := (rfl)
@[simp, grind =]
theorem gammaReparamJacobian_one_one (h w : ℝ) :
    gammaReparamJacobian h w 1 1 =
      gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h := (rfl)

/-- Derivative identification `J(h, w)₀₀ = ∂α/∂H = 0` for `α(H, W) = W`. -/
theorem gammaReparamJacobian_zero_zero_eq_deriv (h w : ℝ) :
    gammaReparamJacobian h w 0 0 = deriv (fun _ : ℝ ↦ w) h := by simp

/-- Derivative identification `J(h, w)₀₁ = ∂α/∂W = 1` for `α(H, W) = W`. -/
theorem gammaReparamJacobian_zero_one_eq_deriv (h w : ℝ) :
    gammaReparamJacobian h w 0 1 = deriv (fun w' : ℝ ↦ w') w := by simp

/-- Derivative identification `J(h, w)₁₀ = ∂β/∂H` for `β(H, W) = gammaRateOfEntropy W H`. -/
theorem gammaReparamJacobian_one_zero_eq_deriv (h w : ℝ) :
    gammaReparamJacobian h w 1 0 =
      deriv (fun h' : ℝ ↦ InformationTheory.gammaRateOfEntropy w h') h :=
  (hasDerivAt_gammaRateOfEntropy_right w h).deriv.symm

/-- Derivative identification `J(h, w)₁₁ = ∂β/∂W` for `β(H, W) = gammaRateOfEntropy W H` when
`w > 0`. -/
theorem gammaReparamJacobian_one_one_eq_deriv (h : ℝ) {w : ℝ} (hw : 0 < w) :
    gammaReparamJacobian h w 1 1 =
      deriv (fun w' : ℝ ↦ InformationTheory.gammaRateOfEntropy w' h) w :=
  (hasDerivAt_gammaRateOfEntropy_left hw h).deriv.symm

/-- Determinant `det J(h, w) = δ(w, h)` of the `(H, W) ↦ (α, β)` reparametrization Jacobian. -/
theorem gammaReparamJacobian_det (h w : ℝ) :
    (gammaReparamJacobian h w).det = InformationTheory.gammaRateOfEntropy w h := by
  rw [Matrix.det_fin_two]; simp

/-- For all `h, w : ℝ`, `det J(h, w)` is strictly positive. -/
theorem gammaReparamJacobian_det_pos (h w : ℝ) : 0 < (gammaReparamJacobian h w).det := by
  rw [gammaReparamJacobian_det]; exact InformationTheory.gammaRateOfEntropy_pos w h

private lemma log_gammaPDFReal_eq_of_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    Real.log (gammaPDFReal a r x) =
      a * Real.log r - Real.log (Real.Gamma a) + (a - 1) * Real.log x - r * x := by
  have hdiv : 0 < r ^ a / Real.Gamma a :=
    div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha)
  have hmul : 0 < r ^ a / Real.Gamma a * x ^ (a - 1) :=
    mul_pos hdiv (Real.rpow_pos_of_pos hx (a - 1))
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    Real.log_mul hmul.ne' (Real.exp_pos _).ne',
    Real.log_mul hdiv.ne' (Real.rpow_pos_of_pos hx (a - 1)).ne',
    Real.log_div (Real.rpow_pos_of_pos hr a).ne' (Real.Gamma_pos_of_pos ha).ne',
    Real.log_rpow hr, Real.log_rpow hx, Real.log_exp]
  ring

/-- Single-observation score vector `(log r - ψ(a) + log x, a / r - x)` of the shape-rate Gamma
density on `(0, ∞)`. -/
noncomputable def gammaRateScore (a r x : ℝ) : Fin 2 → ℝ :=
  ![Real.log r - Real.digamma a + Real.log x, a / r - x]

/-- Definitional unfolding of `gammaRateScore`. -/
theorem gammaRateScore_def (a r x : ℝ) :
    gammaRateScore a r x = ![Real.log r - Real.digamma a + Real.log x, a / r - x] := (rfl)

@[simp, grind =]
theorem gammaRateScore_zero (a r x : ℝ) :
    gammaRateScore a r x 0 = Real.log r - Real.digamma a + Real.log x := (rfl)

@[simp, grind =]
theorem gammaRateScore_one (a r x : ℝ) :
    gammaRateScore a r x 1 = a / r - x := (rfl)

/-- Shape score `∂/∂a log gammaPDFReal a r x = log r - ψ(a) + log x` for `a > 0`, `r > 0`, and
`x > 0`. -/
theorem hasDerivAt_log_gammaPDFReal_left {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun a' : ℝ ↦ Real.log (gammaPDFReal a' r x))
      (Real.log r - Real.digamma a + Real.log x) a := by
  have h1 := (hasDerivAt_id' a).mul_const (Real.log r)
  have h2 := hasDerivAt_log_Gamma_of_pos ha
  have h3 := ((hasDerivAt_id' a).sub_const (1 : ℝ)).mul_const (Real.log x)
  refine ((((h1.fun_sub h2).fun_add h3).sub_const (r * x)).congr_of_eventuallyEq
    ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds ha] with a' ha'
  exact log_gammaPDFReal_eq_of_pos ha' hr hx

/-- Rate score `∂/∂r log gammaPDFReal a r x = a / r - x` for `a > 0`, `r > 0`, and `x > 0`. -/
theorem hasDerivAt_log_gammaPDFReal_right {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun r' : ℝ ↦ Real.log (gammaPDFReal a r' x)) (a / r - x) r := by
  have h1 := (Real.hasDerivAt_log hr.ne').const_mul a
  have h2 := hasDerivAt_const r (Real.log (Real.Gamma a) - (a - 1) * Real.log x)
  have h3 := (hasDerivAt_id' r).mul_const x
  refine (((h1.fun_sub h2).fun_sub h3).congr_of_eventuallyEq ?_).congr_deriv
    (by rw [div_eq_mul_inv]; ring)
  filter_upwards [Ioi_mem_nhds hr] with r' hr'
  rw [log_gammaPDFReal_eq_of_pos ha hr' hx]
  ring

/-- Per-observation Fisher information matrix `I(a, r) = [[ψ'(a), -1 / r], [-1 / r, a / r²]]` of the
Gamma distribution in shape-rate `(a, r)` coordinates. -/
noncomputable def gammaRateFisherMatrix (a r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.polygamma 1 a, -1 / r], ![-1 / r, a / r ^ 2]]

/-- Definitional unfolding of `gammaRateFisherMatrix`. -/
theorem gammaRateFisherMatrix_def (a r : ℝ) :
    gammaRateFisherMatrix a r =
      Matrix.of ![![Real.polygamma 1 a, -1 / r], ![-1 / r, a / r ^ 2]] := (rfl)

@[simp, grind =]
theorem gammaRateFisherMatrix_zero_zero (a r : ℝ) :
    gammaRateFisherMatrix a r 0 0 = Real.polygamma 1 a := (rfl)
@[simp, grind =]
theorem gammaRateFisherMatrix_zero_one (a r : ℝ) : gammaRateFisherMatrix a r 0 1 = -1 / r := (rfl)
@[simp, grind =]
theorem gammaRateFisherMatrix_one_zero (a r : ℝ) : gammaRateFisherMatrix a r 1 0 = -1 / r := (rfl)
@[simp, grind =]
theorem gammaRateFisherMatrix_one_one (a r : ℝ) :
    gammaRateFisherMatrix a r 1 1 = a / r ^ 2 := (rfl)

/-- Under `gammaMeasure a r` (`a > 0`, `r > 0`), the single-observation shape score
`log r - ψ(a) + log x` has zero expectation. -/
theorem integral_shape_score_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (Real.log r - Real.digamma a + Real.log x) ∂gammaMeasure a r) = 0 := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [integral_add (integrable_const _) (integrable_log_gammaMeasure ha hr),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_log_gammaMeasure ha hr]
  ring

/-- Under `gammaMeasure a r` (`a > 0`, `r > 0`), the single-observation rate score `a / r - x` has
zero expectation. -/
theorem integral_rate_score_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (a / r - x) ∂gammaMeasure a r) = 0 := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  rw [integral_sub (integrable_const _) hid, integral_const, probReal_univ, smul_eq_mul, one_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr, sub_self]

/-- Under `gammaMeasure w (gammaRateOfEntropy w h)` (`w > 0`), both single-observation
reparametrized score derivatives in `(W, H)` have zero expectation. -/
theorem integral_entropy_scores_gammaMeasure {w : ℝ} (hw : 0 < w) (h : ℝ) :
    (∫ x, (-w + InformationTheory.gammaRateOfEntropy w h * x)
        ∂gammaMeasure w (InformationTheory.gammaRateOfEntropy w h)) = 0 ∧
      (∫ x, (Real.log (InformationTheory.gammaRateOfEntropy w h) - Real.digamma w + Real.log x +
          gammaReparamSigma w * (w - InformationTheory.gammaRateOfEntropy w h * x))
        ∂gammaMeasure w (InformationTheory.gammaRateOfEntropy w h)) = 0 := by
  let δ := InformationTheory.gammaRateOfEntropy w h
  have hδ : 0 < δ := InformationTheory.gammaRateOfEntropy_pos w h
  have hprob : IsProbabilityMeasure (gammaMeasure w δ) := isProbabilityMeasure_gammaMeasure hw hδ
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure w δ) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hw hδ 1
  have hscore_h : (∫ x, (-w + δ * x) ∂gammaMeasure w δ) = 0 := by
    rw [integral_add (integrable_const _) (hid.const_mul δ), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul,
      TauCeti.Probability.integral_id_gammaMeasure hw hδ, mul_div_cancel₀ _ hδ.ne', neg_add_cancel]
  refine ⟨hscore_h, ?_⟩
  have h1 : Integrable (fun x : ℝ ↦ Real.log δ - Real.digamma w + Real.log x)
      (gammaMeasure w δ) := (integrable_const _).add (integrable_log_gammaMeasure hw hδ)
  have h2 : Integrable (fun x : ℝ ↦ gammaReparamSigma w * (w - δ * x)) (gammaMeasure w δ) :=
    ((integrable_const _).sub (hid.const_mul δ)).const_mul (gammaReparamSigma w)
  have hsub : (∫ x, (w - δ * x) ∂gammaMeasure w δ) = 0 := by
    have heq : (fun x : ℝ ↦ w - δ * x) = fun x : ℝ ↦ -(-w + δ * x) := funext fun _ ↦ by ring
    rw [heq, integral_neg, hscore_h, neg_zero]
  rw [integral_add h1 h2, integral_shape_score_gammaMeasure hw hδ, integral_const_mul, hsub,
    mul_zero, add_zero]

private lemma deriv_gammaRateScore_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) (i j : Fin 2) :
    deriv (fun t : ℝ ↦ gammaRateScore (Function.update ![a, r] j t 0)
      (Function.update ![a, r] j t 1) x i) (![a, r] j) = -gammaRateFisherMatrix a r i j := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have h0 := ((hasDerivAt_digamma_of_pos ha).const_sub (Real.log r)).add_const (Real.log x)
    simpa only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, gammaRateScore_zero,
      gammaRateFisherMatrix_zero_zero] using h0.deriv
  · have h0 : HasDerivAt (fun t : ℝ ↦ Real.log t - Real.digamma a + Real.log x)
        (-gammaRateFisherMatrix a r 0 1) r :=
      (((Real.hasDerivAt_log hr.ne').sub_const (Real.digamma a)).add_const
        (Real.log x)).congr_deriv (by rw [gammaRateFisherMatrix_zero_one]; ring)
    simpa only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, gammaRateScore_zero] using h0.deriv
  · have h0 : HasDerivAt (fun t : ℝ ↦ t / r - x) (-gammaRateFisherMatrix a r 1 0) a :=
      (((hasDerivAt_id' a).div_const r).sub_const x).congr_deriv
        (by rw [gammaRateFisherMatrix_one_zero, neg_div, neg_neg])
    simpa only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, gammaRateScore_one] using h0.deriv
  · have h0 : HasDerivAt (fun t : ℝ ↦ a / t - x) (-gammaRateFisherMatrix a r 1 1) r :=
      (((hasDerivAt_inv hr.ne').const_mul a).sub_const x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by rw [div_eq_mul_inv]) |>.congr_deriv
        (by rw [gammaRateFisherMatrix_one_one]; ring)
    simpa only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, gammaRateScore_one] using h0.deriv

/-- Observed-information grounding: for `a > 0`, `r > 0`, and all `(i, j) : Fin 2 × Fin 2`, the
negative expected `j`-th partial derivative of the `i`-th score component under `gammaMeasure a r`
equals `gammaRateFisherMatrix a r i j`. -/
theorem neg_integral_deriv_gammaRateScore_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (i j : Fin 2) :
    -(∫ x, deriv (fun t : ℝ ↦ gammaRateScore (Function.update ![a, r] j t 0)
        (Function.update ![a, r] j t 1) x i) (![a, r] j) ∂gammaMeasure a r) =
      gammaRateFisherMatrix a r i j := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  simp_rw [deriv_gammaRateScore_eq ha hr _ i j]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, neg_neg]

/-- Second-derivative log-density grounding: for `a > 0`, `r > 0`, and all `(i, j) : Fin 2 × Fin 2`,
the negative expected iterated partial derivative `-𝔼[∂_j ∂_i log gammaPDFReal a r X]` under
`gammaMeasure a r` equals `gammaRateFisherMatrix a r i j`. -/
theorem neg_integral_iterated_deriv_log_gammaPDFReal_gammaMeasure {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (i j : Fin 2) :
    -(∫ x, deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Real.log (gammaPDFReal
        (Function.update (Function.update ![a, r] j s) i t 0)
        (Function.update (Function.update ![a, r] j s) i t 1) x))
        (Function.update ![a, r] j s i)) (![a, r] j) ∂gammaMeasure a r) =
      gammaRateFisherMatrix a r i j := by
  rw [← neg_integral_deriv_gammaRateScore_gammaMeasure ha hr i j]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  have hj_pos : 0 < (![a, r] : Fin 2 → ℝ) j := by fin_cases j <;> assumption
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hj_pos] with s (hs : 0 < s)
  let θ' : Fin 2 → ℝ := Function.update ![a, r] j s
  have hθ'0 : 0 < θ' 0 := by fin_cases j <;> simpa [θ']
  have hθ'1 : 0 < θ' 1 := by fin_cases j <;> simpa [θ']
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have hd := (hasDerivAt_log_gammaPDFReal_left hθ'0 hθ'1 hx).deriv
    simpa only [θ', Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      gammaRateScore_zero] using hd
  · have hd := (hasDerivAt_log_gammaPDFReal_right hθ'0 hθ'1 hx).deriv
    simpa only [θ', Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      gammaRateScore_one] using hd

/-- Rate-score variance identity `∫ (a / r - x)² d(gammaMeasure a r) = a / r²` for `a > 0` and
`r > 0`. -/
theorem integral_rate_score_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (a / r - x) ^ 2 ∂gammaMeasure a r) = a / r ^ 2 := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure a r) :=
    TauCeti.Probability.integrable_pow_gammaMeasure ha hr 2
  have h12 : Integrable (fun x : ℝ ↦ (a / r) ^ 2 - 2 * (a / r) * x) (gammaMeasure a r) :=
    (integrable_const _).sub (hid.const_mul (2 * (a / r)))
  have hexpand : (fun x : ℝ ↦ (a / r - x) ^ 2) =
      fun x : ℝ ↦ (a / r) ^ 2 - 2 * (a / r) * x + x ^ 2 := funext fun _ ↦ by ring
  rw [hexpand, integral_add h12 hsq, integral_sub (integrable_const _) (hid.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr,
    TauCeti.Probability.integral_sq_gammaMeasure ha hr]
  field_simp [hr.ne']
  ring

/-- Under `gammaMeasure a r` (`a > 0`, `r > 0`), `x ↦ x * Real.log x` is integrable. -/
theorem integrable_mul_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure a r) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  have hc : IntegrableOn
      (fun x : ℝ ↦ (r ^ a / Real.Gamma a) *
        (Real.log x * x ^ (a + 1 - 1) * Real.exp (-(r * x)))) (Ioi 0) :=
    (Real.integrableOn_log_mul_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 1) hr).const_mul
      (r ^ a / Real.Gamma a)
  refine hc.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have hpow : x ^ (a - 1) * x = x ^ (a + 1 - 1) := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  simp only [smul_eq_mul, ← hpow]
  ring

/-- First log-weighted moment `∫ x * log x d(gammaMeasure a r) = a / r * (ψ(a) - log r) + 1 / r`
for `a > 0` and `r > 0`. -/
theorem integral_mul_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x * Real.log x ∂gammaMeasure a r) = a / r * (Real.digamma a - Real.log r) + 1 / r := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • (x * Real.log x)) =
      ∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a) * (Real.log x * x ^ (a + 1 - 1) * Real.exp (-(r * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hpow : x ^ (a - 1) * x = x ^ (a + 1 - 1) := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    simp only [smul_eq_mul, ← hpow]
    ring
  rw [hcongr, integral_const_mul,
    Real.integral_log_mul_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 1) hr,
    Real.Gamma_add_one ha.ne', Real.rpow_add_one hr.ne',
    Real.digamma_apply_add_one (ne_neg_nat_of_pos ha)]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne', hr.ne', ha.ne']
  ring

/-- Cross-score covariance identity
`∫ (log r - ψ(a) + log x) * (a / r - x) d(gammaMeasure a r) = -1 / r` for `a > 0` and `r > 0`. -/
theorem integral_shape_mul_rate_score_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (Real.log r - Real.digamma a + Real.log x) * (a / r - x) ∂gammaMeasure a r) =
      -1 / r := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have h1 : Integrable (fun x : ℝ ↦ a / r * (Real.log r - Real.digamma a + Real.log x))
      (gammaMeasure a r) :=
    ((integrable_const _).add (integrable_log_gammaMeasure ha hr)).const_mul (a / r)
  have h2 : Integrable (fun x : ℝ ↦ (Real.log r - Real.digamma a) * x) (gammaMeasure a r) :=
    hid.const_mul (Real.log r - Real.digamma a)
  have h12 : Integrable
      (fun x : ℝ ↦ a / r * (Real.log r - Real.digamma a + Real.log x) -
        (Real.log r - Real.digamma a) * x) (gammaMeasure a r) := h1.sub h2
  have h3 : Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure a r) :=
    integrable_mul_log_gammaMeasure ha hr
  have hexpand : (fun x : ℝ ↦ (Real.log r - Real.digamma a + Real.log x) * (a / r - x)) =
      fun x : ℝ ↦ (a / r * (Real.log r - Real.digamma a + Real.log x) -
        (Real.log r - Real.digamma a) * x) - x * Real.log x := funext fun _ ↦ by ring
  rw [hexpand, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_shape_score_gammaMeasure ha hr, mul_zero, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr, integral_mul_log_gammaMeasure ha hr]
  ring

/-- Determinant `det I(a, r) = (a ψ'(a) - 1) / r²` of the shape-rate Gamma Fisher matrix for
`r ≠ 0`. -/
theorem gammaRateFisherMatrix_det {a r : ℝ} (hr : r ≠ 0) :
    (gammaRateFisherMatrix a r).det = (a * Real.polygamma 1 a - 1) / r ^ 2 := by
  rw [Matrix.det_fin_two, gammaRateFisherMatrix_zero_zero, gammaRateFisherMatrix_zero_one,
    gammaRateFisherMatrix_one_zero, gammaRateFisherMatrix_one_one]
  field_simp [hr]

/-- For `a > 0` and `r > 0`, `det I(a, r)` is strictly positive. -/
theorem gammaRateFisherMatrix_det_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < (gammaRateFisherMatrix a r).det := by
  rw [gammaRateFisherMatrix_det hr.ne']
  exact div_pos (Real.mul_polygamma_one_sub_one_pos ha) (sq_pos_of_pos hr)

/-- The shape-rate Fisher matrix `gammaRateFisherMatrix a r` is symmetric. -/
theorem isSymm_gammaRateFisherMatrix (a r : ℝ) : (gammaRateFisherMatrix a r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma posDef_fin_two_of_one_one_pos_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (h11 : 0 < M 1 1) (hdet : 0 < M.det) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun v hv ↦ ?_
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, h10]; ring
  have hquad : M 1 1 * (star v ⬝ᵥ (M *ᵥ v)) =
      (M 1 1 * v 1 + M 0 1 * v 0) ^ 2 + M.det * v 0 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
    rw [h10, hdet_eq]
    ring
  have hprod_pos : 0 < M 1 1 * (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [hquad]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext i; fin_cases i <;> assumption)
      have hlin : M 1 1 * v 1 + M 0 1 * v 0 ≠ 0 := by
        rw [hv0, mul_zero, add_zero]
        exact mul_ne_zero h11.ne' hv1
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hlin) (by rw [hv0]; simp)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hv0))
  exact pos_of_mul_pos_right hprod_pos h11.le

/-- For `a > 0` and `r > 0`, the shape-rate Fisher matrix `gammaRateFisherMatrix a r` is positive
definite. -/
theorem posDef_gammaRateFisherMatrix {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaRateFisherMatrix a r).PosDef :=
  posDef_fin_two_of_one_one_pos_of_det_pos (isSymm_gammaRateFisherMatrix a r)
    (by rw [gammaRateFisherMatrix_one_one]; exact div_pos ha (sq_pos_of_pos hr))
    (gammaRateFisherMatrix_det_pos ha hr)

/-- Jacobian matrix `∂(α, β) / ∂(W, H) = [[1, 0], [σ(w) δ(w, h), -δ(w, h)]]` ordered in `(W, H)`
column order for Fisher-information congruence. -/
noncomputable def gammaWHToRateJacobian (w h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0],
    ![gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h,
      -InformationTheory.gammaRateOfEntropy w h]]

/-- Definitional unfolding of `gammaWHToRateJacobian`. -/
theorem gammaWHToRateJacobian_def (w h : ℝ) :
    gammaWHToRateJacobian w h =
      Matrix.of ![![1, 0],
        ![gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h,
          -InformationTheory.gammaRateOfEntropy w h]] := (rfl)

@[simp, grind =]
theorem gammaWHToRateJacobian_zero_zero (w h : ℝ) : gammaWHToRateJacobian w h 0 0 = 1 := (rfl)
@[simp, grind =]
theorem gammaWHToRateJacobian_zero_one (w h : ℝ) : gammaWHToRateJacobian w h 0 1 = 0 := (rfl)
@[simp, grind =]
theorem gammaWHToRateJacobian_one_zero (w h : ℝ) :
    gammaWHToRateJacobian w h 1 0 =
      gammaReparamSigma w * InformationTheory.gammaRateOfEntropy w h := (rfl)
@[simp, grind =]
theorem gammaWHToRateJacobian_one_one (w h : ℝ) :
    gammaWHToRateJacobian w h 1 1 = -InformationTheory.gammaRateOfEntropy w h := (rfl)

/-- Determinant `det J_{W,H}(w, h) = -δ(w, h)` of the `(W, H) ↦ (α, β)` Jacobian matrix. -/
theorem gammaWHToRateJacobian_det (w h : ℝ) :
    (gammaWHToRateJacobian w h).det = -InformationTheory.gammaRateOfEntropy w h := by
  rw [Matrix.det_fin_two]; simp

/-- Per-observation Fisher information matrix
`I(w, h) = [[ψ'(w) - 2 σ(w) + w σ(w)², 1 - σ(w) w], [1 - σ(w) w, w]]` for the entropy-reparametrized
Gamma model in `(W, H)` coordinates. -/
noncomputable def gammaEntropyFisherMatrix (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.polygamma 1 w - 2 * gammaReparamSigma w + w * gammaReparamSigma w ^ 2,
      1 - gammaReparamSigma w * w],
    ![1 - gammaReparamSigma w * w, w]]

/-- Definitional unfolding of `gammaEntropyFisherMatrix`. -/
theorem gammaEntropyFisherMatrix_def (w : ℝ) :
    gammaEntropyFisherMatrix w =
      Matrix.of ![![Real.polygamma 1 w - 2 * gammaReparamSigma w + w * gammaReparamSigma w ^ 2,
          1 - gammaReparamSigma w * w],
        ![1 - gammaReparamSigma w * w, w]] := (rfl)

@[simp, grind =]
theorem gammaEntropyFisherMatrix_zero_zero (w : ℝ) :
    gammaEntropyFisherMatrix w 0 0 =
      Real.polygamma 1 w - 2 * gammaReparamSigma w + w * gammaReparamSigma w ^ 2 := (rfl)
@[simp, grind =]
theorem gammaEntropyFisherMatrix_zero_one (w : ℝ) :
    gammaEntropyFisherMatrix w 0 1 = 1 - gammaReparamSigma w * w := (rfl)
@[simp, grind =]
theorem gammaEntropyFisherMatrix_one_zero (w : ℝ) :
    gammaEntropyFisherMatrix w 1 0 = 1 - gammaReparamSigma w * w := (rfl)
@[simp, grind =]
theorem gammaEntropyFisherMatrix_one_one (w : ℝ) : gammaEntropyFisherMatrix w 1 1 = w := (rfl)

/-- Exact Jacobian congruence `J_{W,H}ᵀ I(w, δ(w, h)) J_{W,H} = I(w, h)` transforming the
shape-rate Fisher matrix into the shape-entropy Fisher matrix. -/
theorem gammaWHToRateJacobian_transpose_mul_gammaRateFisherMatrix_mul (w h : ℝ) :
    (gammaWHToRateJacobian w h).transpose *
        gammaRateFisherMatrix w (InformationTheory.gammaRateOfEntropy w h) *
        gammaWHToRateJacobian w h =
      gammaEntropyFisherMatrix w := by
  have hδ : InformationTheory.gammaRateOfEntropy w h ≠ 0 :=
    (InformationTheory.gammaRateOfEntropy_pos w h).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, gammaWHToRateJacobian_zero_zero, gammaWHToRateJacobian_zero_one,
      gammaWHToRateJacobian_one_zero, gammaWHToRateJacobian_one_one,
      gammaRateFisherMatrix_zero_zero, gammaRateFisherMatrix_zero_one,
      gammaRateFisherMatrix_one_zero, gammaRateFisherMatrix_one_one,
      gammaEntropyFisherMatrix_zero_zero, gammaEntropyFisherMatrix_zero_one,
      gammaEntropyFisherMatrix_one_zero, gammaEntropyFisherMatrix_one_one] <;>
    field_simp [hδ] <;> ring

/-- Determinant `det I(w, h) = w ψ'(w) - 1` of the reparametrized Fisher information matrix. -/
theorem gammaEntropyFisherMatrix_det (w : ℝ) :
    (gammaEntropyFisherMatrix w).det = w * Real.polygamma 1 w - 1 := by
  rw [Matrix.det_fin_two, gammaEntropyFisherMatrix_zero_zero, gammaEntropyFisherMatrix_zero_one,
    gammaEntropyFisherMatrix_one_zero, gammaEntropyFisherMatrix_one_one]
  ring

/-- For `w > 0`, `det I(w, h) = w ψ'(w) - 1` is strictly positive. -/
theorem gammaEntropyFisherMatrix_det_pos {w : ℝ} (hw : 0 < w) :
    0 < (gammaEntropyFisherMatrix w).det := by
  rw [gammaEntropyFisherMatrix_det]
  exact Real.mul_polygamma_one_sub_one_pos hw

/-- The reparametrized Fisher matrix `gammaEntropyFisherMatrix w` is symmetric. -/
theorem isSymm_gammaEntropyFisherMatrix (w : ℝ) : (gammaEntropyFisherMatrix w).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `w > 0`, the reparametrized Fisher matrix `gammaEntropyFisherMatrix w` is positive
definite. -/
theorem posDef_gammaEntropyFisherMatrix {w : ℝ} (hw : 0 < w) :
    (gammaEntropyFisherMatrix w).PosDef :=
  posDef_fin_two_of_one_one_pos_of_det_pos (isSymm_gammaEntropyFisherMatrix w)
    (by rw [gammaEntropyFisherMatrix_one_one]; exact hw) (gammaEntropyFisherMatrix_det_pos hw)

/-- Exact `(1, 1)`-entry `(I(w, h)⁻¹)₁₁ = (1 - w)² ψ'(w) + 2 - w` (`(I(W, H)⁻¹)₂₂` in 1-indexed
notation) of the inverse reparametrized Fisher information matrix for `w > 0`. -/
theorem gammaEntropyFisherMatrix_inv_one_one {w : ℝ} (hw : 0 < w) :
    (gammaEntropyFisherMatrix w)⁻¹ 1 1 = (1 - w) ^ 2 * Real.polygamma 1 w + 2 - w := by
  have hdet_ne : (gammaEntropyFisherMatrix w).det ≠ 0 := (gammaEntropyFisherMatrix_det_pos hw).ne'
  have hadj : (gammaEntropyFisherMatrix w).adjugate 1 1 = gammaEntropyFisherMatrix w 0 0 := by
    have h := congr_fun (congr_fun (Matrix.adjugate_fin_two (gammaEntropyFisherMatrix w)) 1) 1
    simpa using h
  have halg : gammaEntropyFisherMatrix w 0 0 =
      (w * Real.polygamma 1 w - 1) * ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w) := by
    rw [gammaEntropyFisherMatrix_zero_zero, gammaReparamSigma_def]; ring
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hadj,
    gammaEntropyFisherMatrix_det]
  rw [gammaEntropyFisherMatrix_det] at hdet_ne
  rw [halg, inv_mul_cancel_left₀ hdet_ne]

/-- Per-observation asymptotic Wald confidence interval
`(hHat - z * √((1 - w)² ψ'(w) + 2 - w), hHat + z * √((1 - w)² ψ'(w) + 2 - w))` for the Gamma
differential entropy `H`. -/
noncomputable def gammaEntropyConfInterval (hHat w z : ℝ) : Set ℝ :=
  Set.Ioo (hHat - z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w))
    (hHat + z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w))

/-- Definitional unfolding of `gammaEntropyConfInterval`. -/
theorem gammaEntropyConfInterval_def (hHat w z : ℝ) :
    gammaEntropyConfInterval hHat w z =
      Set.Ioo (hHat - z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w))
        (hHat + z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w)) := (rfl)

@[simp, grind =]
theorem mem_gammaEntropyConfInterval_iff {hHat w z h : ℝ} :
    h ∈ gammaEntropyConfInterval hHat w z ↔
      hHat - z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w) < h ∧
        h < hHat + z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w) := (Iff.rfl)

/-- For `w > 0` and critical value `z > 0`, the center estimate `hHat` lies strictly inside
`gammaEntropyConfInterval hHat w z`. -/
theorem self_mem_gammaEntropyConfInterval (hHat : ℝ) {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    hHat ∈ gammaEntropyConfInterval hHat w z := by
  rw [mem_gammaEntropyConfInterval_iff]
  have hrad : 0 < z * Real.sqrt ((1 - w) ^ 2 * Real.polygamma 1 w + 2 - w) :=
    mul_pos hz (Real.sqrt_pos.mpr (Real.gamma_entropy_asymp_var_pos hw))
  constructor <;> linarith

/-! ### 4. Monte Carlo Metrics and Louzada–Ramos Initial Estimators -/

/-- Monte Carlo bias `(∑ i, (hHat i - hTrue)) / N` across `N` simulation replicates. -/
noncomputable def mcBias {N : ℕ} (hHat : Fin N → ℝ) (hTrue : ℝ) : ℝ :=
  (∑ i, (hHat i - hTrue)) / (N : ℝ)

/-- Definitional unfolding of `mcBias`. -/
theorem mcBias_def {N : ℕ} (hHat : Fin N → ℝ) (hTrue : ℝ) :
    mcBias hHat hTrue = (∑ i, (hHat i - hTrue)) / (N : ℝ) := (rfl)

/-- Monte Carlo mean squared error `(∑ i, (hHat i - hTrue)²) / N` across `N` simulation
replicates. -/
noncomputable def mcMSE {N : ℕ} (hHat : Fin N → ℝ) (hTrue : ℝ) : ℝ :=
  (∑ i, (hHat i - hTrue) ^ 2) / (N : ℝ)

/-- Definitional unfolding of `mcMSE`. -/
theorem mcMSE_def {N : ℕ} (hHat : Fin N → ℝ) (hTrue : ℝ) :
    mcMSE hHat hTrue = (∑ i, (hHat i - hTrue) ^ 2) / (N : ℝ) := (rfl)

/-- Monte Carlo mean squared error is always nonnegative. -/
theorem mcMSE_nonneg {N : ℕ} (hHat : Fin N → ℝ) (hTrue : ℝ) : 0 ≤ mcMSE hHat hTrue := by
  rw [mcMSE_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Variance decomposition `mcMSE = mcBias² + (∑ i, (hHat i - hTrue - mcBias)²) / N` for `N ≥ 1`. -/
theorem mcMSE_eq_mcBias_sq_add {N : ℕ} (hN : 1 ≤ N) (hHat : Fin N → ℝ) (hTrue : ℝ) :
    mcMSE hHat hTrue =
      mcBias hHat hTrue ^ 2 +
        (∑ i, (hHat i - hTrue - mcBias hHat hTrue) ^ 2) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  let b := mcBias hHat hTrue
  have hsum_d : (∑ i, (hHat i - hTrue)) = (N : ℝ) * b := by
    dsimp only [b]; rw [mcBias_def, mul_div_cancel₀ _ hN_ne]
  have hvar : (∑ i, (hHat i - hTrue - b) ^ 2) =
      (∑ i, (hHat i - hTrue) ^ 2) - (N : ℝ) * b ^ 2 := by
    have hexp : ∀ i : Fin N, (hHat i - hTrue - b) ^ 2 =
        ((hHat i - hTrue) ^ 2 - 2 * b * (hHat i - hTrue)) + b ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_d]
    ring
  rw [mcMSE_def]
  change (∑ i, (hHat i - hTrue) ^ 2) / (N : ℝ) = b ^ 2 + (∑ i, (hHat i - hTrue - b) ^ 2) / (N : ℝ)
  rw [hvar]; field_simp [hN_ne]; ring

/-- Squared Monte Carlo bias never exceeds Monte Carlo mean squared error (`N ≥ 1`). -/
theorem mcBias_sq_le_mcMSE {N : ℕ} (hN : 1 ≤ N) (hHat : Fin N → ℝ) (hTrue : ℝ) :
    mcBias hHat hTrue ^ 2 ≤ mcMSE hHat hTrue := by
  rw [mcMSE_eq_mcBias_sq_add hN hHat hTrue]
  have hvar_nn : 0 ≤ (∑ i, (hHat i - hTrue - mcBias hHat hTrue) ^ 2) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
  linarith

/-- Unnormalized empirical log-covariance `n ∑ t_i log t_i - (∑ t_i) (∑ log t_i)` appearing in the
Louzada–Ramos closed-form Gamma estimators. -/
noncomputable def louzadaRamosLogCov {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (∑ i, t i * Real.log (t i)) - (∑ i, t i) * (∑ i, Real.log (t i))

/-- Definitional unfolding of `louzadaRamosLogCov`. -/
theorem louzadaRamosLogCov_def {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosLogCov t =
      (n : ℝ) * (∑ i, t i * Real.log (t i)) - (∑ i, t i) * (∑ i, Real.log (t i)) := (rfl)

/-- Chebyshev double-sum identity
`louzadaRamosLogCov t = (1 / 2) ∑ i, ∑ j, (t_i - t_j) (log t_i - log t_j)`. -/
theorem louzadaRamosLogCov_eq_half_sum {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosLogCov t =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (t i - t j) * (Real.log (t i) - Real.log (t j)) := by
  have hexp : ∀ i j : Fin n,
      (t i - t j) * (Real.log (t i) - Real.log (t j)) =
        (t i * Real.log (t i) + t j * Real.log (t j)) -
          (t i * Real.log (t j) + t j * Real.log (t i)) := fun _ _ ↦ by ring
  have h1 : (∑ i : Fin n, ∑ _j : Fin n, t i * Real.log (t i)) =
      (n : ℝ) * ∑ i, t i * Real.log (t i) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have h2 : (∑ _i : Fin n, ∑ j : Fin n, t j * Real.log (t j)) =
      (n : ℝ) * ∑ j, t j * Real.log (t j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, t i * Real.log (t j)) =
      (∑ i, t i) * ∑ j, Real.log (t j) := by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  have h4 : (∑ i : Fin n, ∑ j : Fin n, t j * Real.log (t i)) =
      (∑ j, t j) * ∑ i, Real.log (t i) := by
    simp_rw [← Finset.sum_mul]; rw [← Finset.mul_sum]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, louzadaRamosLogCov_def]
  ring

private lemma sub_mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr (Real.log_lt_log ha hab))).le
  · simp
  · exact (mul_pos (sub_pos.mpr hba) (sub_pos.mpr (Real.log_lt_log hb hba))).le

private lemma sub_mul_log_sub_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < (a - b) * (Real.log a - Real.log b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log ha hlt))
  · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hb hgt))

/-- Strict positivity of `louzadaRamosLogCov t` whenever all observations are positive and at least
two observations are distinct. -/
theorem louzadaRamosLogCov_pos {n : ℕ} {t : Fin n → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_distinct : ∃ i j, t i ≠ t j) :
    0 < louzadaRamosLogCov t := by
  obtain ⟨i₀, j₀, hij⟩ := ht_distinct
  rw [louzadaRamosLogCov_eq_half_sum]
  refine mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ?_
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    sub_mul_log_sub_nonneg (ht_pos i) (ht_pos j)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ sub_mul_log_sub_nonneg (ht_pos i₀) (ht_pos j))
    ⟨j₀, Finset.mem_univ j₀, sub_mul_log_sub_pos (ht_pos i₀) (ht_pos j₀) hij⟩

/-- Louzada–Ramos closed-form initial shape estimator
`((n - 2.9) / n) * (n ∑ t_i / louzadaRamosLogCov t)`. -/
noncomputable def louzadaRamosAlpha {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (((n : ℝ) - 29 / 10) / (n : ℝ)) * ((n : ℝ) * (∑ i, t i) / louzadaRamosLogCov t)

/-- Definitional unfolding of `louzadaRamosAlpha`. -/
theorem louzadaRamosAlpha_def {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosAlpha t =
      (((n : ℝ) - 29 / 10) / (n : ℝ)) * ((n : ℝ) * (∑ i, t i) / louzadaRamosLogCov t) := (rfl)

/-- Louzada–Ramos closed-form initial estimator `louzadaRamosLogCov t / n²`. -/
noncomputable def louzadaRamosBeta {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  louzadaRamosLogCov t / (n : ℝ) ^ 2

/-- Definitional unfolding of `louzadaRamosBeta`. -/
theorem louzadaRamosBeta_def {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosBeta t = louzadaRamosLogCov t / (n : ℝ) ^ 2 := (rfl)

/-- Initial `W` value `louzadaRamosInitW t = louzadaRamosAlpha t` for iterative likelihood or MCMC
routines in `(W, H)` coordinates. -/
noncomputable def louzadaRamosInitW {n : ℕ} (t : Fin n → ℝ) : ℝ := louzadaRamosAlpha t

/-- Definitional unfolding of `louzadaRamosInitW`. -/
theorem louzadaRamosInitW_def {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosInitW t = louzadaRamosAlpha t := (rfl)

/-- Initial entropy value `louzadaRamosInitH t = H(louzadaRamosAlpha t, louzadaRamosBeta t)` for
iterative likelihood or MCMC routines in `(W, H)` coordinates. -/
noncomputable def louzadaRamosInitH {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  InformationTheory.gammaDiffEntropyReal (louzadaRamosAlpha t) (louzadaRamosBeta t)

/-- Definitional unfolding of `louzadaRamosInitH`. -/
theorem louzadaRamosInitH_def {n : ℕ} (t : Fin n → ℝ) :
    louzadaRamosInitH t =
      InformationTheory.gammaDiffEntropyReal (louzadaRamosAlpha t) (louzadaRamosBeta t) := (rfl)

/-- Strict positivity `0 < louzadaRamosBeta t` for positive samples containing at least two distinct
observations. -/
theorem louzadaRamosBeta_pos {n : ℕ} {t : Fin n → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_distinct : ∃ i j, t i ≠ t j) :
    0 < louzadaRamosBeta t := by
  have ⟨i₀, _, _⟩ := ht_distinct
  rw [louzadaRamosBeta_def]
  exact div_pos (louzadaRamosLogCov_pos ht_pos ht_distinct)
    (sq_pos_of_pos (Nat.cast_pos.mpr i₀.pos))

/-- Strict positivity `0 < louzadaRamosAlpha t` for sample sizes `n ≥ 3` with positive observations
that are not all equal. -/
theorem louzadaRamosAlpha_pos {n : ℕ} (hn : 3 ≤ n) {t : Fin n → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_distinct : ∃ i j, t i ≠ t j) :
    0 < louzadaRamosAlpha t := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn_sub : 0 < (n : ℝ) - 29 / 10 := by linarith
  have hsum_pos : 0 < ∑ i, t i :=
    Finset.sum_pos (fun i _ ↦ ht_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [louzadaRamosAlpha_def]
  exact mul_pos (div_pos hn_sub hn_pos)
    (div_pos (mul_pos hn_pos hsum_pos) (louzadaRamosLogCov_pos ht_pos ht_distinct))

/-- Strict positivity `0 < louzadaRamosInitW t` for sample sizes `n ≥ 3` with positive observations
that are not all equal. -/
theorem louzadaRamosInitW_pos {n : ℕ} (hn : 3 ≤ n) {t : Fin n → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_distinct : ∃ i j, t i ≠ t j) :
    0 < louzadaRamosInitW t := by
  rw [louzadaRamosInitW_def]; exact louzadaRamosAlpha_pos hn ht_pos ht_distinct

/-- Applying `InformationTheory.gammaRateOfEntropy` to `(louzadaRamosInitW t, louzadaRamosInitH t)`
recovers `louzadaRamosBeta t` whenever `n ≥ 3` and `t` has positive, not-all-equal entries. -/
theorem gammaRateOfEntropy_louzadaRamosInit {n : ℕ} (hn : 3 ≤ n) {t : Fin n → ℝ}
    (ht_pos : ∀ i, 0 < t i) (ht_distinct : ∃ i j, t i ≠ t j) :
    InformationTheory.gammaRateOfEntropy (louzadaRamosInitW t) (louzadaRamosInitH t) =
      louzadaRamosBeta t := by
  rw [louzadaRamosInitW_def, louzadaRamosInitH_def]
  exact InformationTheory.gammaRateOfEntropy_gammaDiffEntropyReal
    (louzadaRamosAlpha_pos hn ht_pos ht_distinct) (louzadaRamosBeta_pos ht_pos ht_distinct)

end Papers.arxiv_2012_14081
