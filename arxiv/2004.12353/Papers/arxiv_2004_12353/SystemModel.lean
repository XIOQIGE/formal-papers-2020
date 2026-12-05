/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, "Improved User
   Fairness in Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect
   SIC", arXiv:2004.12353 (v1), https://arxiv.org/abs/2004.12353. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ComplexGaussianFading
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System and Channel Model for Reversed and Conventional DF-NOMA

This module formalizes Section II of Ferdi Kara and Hakan Kaya, *Improved User Fairness in
Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect SIC*
(`arXiv:2004.12353v1`), covering:

1. **Path-loss and Rayleigh fading model**: large-scale variance
   $\sigma_{i,k}^2 = \mu d_{i,k}^{-\tau}$, independent proper complex Gaussian fading
   coefficients $h_{s,r} \sim \mathcal{CN}(0, \sigma_{s,r}^2)$ and
   $h_{r,i} \sim \mathcal{CN}(0, \sigma_{r,i}^2)$ ($i = 1, 2$), additive white Gaussian noise
   $n_r, n_1, n_2 \sim \mathcal{CN}(0, N_0)$, and exponential channel power gains
   $\gamma_{i,k} = \|h_{i,k}\|^2 \sim \mathrm{Exp}(1/\sigma_{i,k}^2)$.
2. **Baseband superposition signals and ML / SIC detection rules**: received signals at the
   relay and destinations and maximum-likelihood / successive interference cancellation decision
   metrics for both Reversed DF-NOMA (R-DFNOMA) and Conventional DF-NOMA (C-DFNOMA).
3. **Instantaneous SINR definitions and tail distributions**: exact fractional-linear SINR
   expressions for both schemes under fading-dependent imperfect SIC coefficients
   $\Xi_r, \Xi_1 \in [0, 1]$, together with threshold inversion and joint survival
   probabilities of $Z_i = \min\{\mathrm{SINR}_i^{(s,r)}, \mathrm{SINR}_i^{(r,i)}\}$.

## Main declarations

* `Papers.arxiv_2004_12353.pathLossVar`, `Papers.arxiv_2004_12353.RelayLinkGeometry`,
  `Papers.arxiv_2004_12353.RDFPowerAllocation`, `Papers.arxiv_2004_12353.CDFPowerAllocation`:
  geometric path-loss variance and valid power-allocation / imperfect-SIC parameter records.
* `Papers.arxiv_2004_12353.RelayFadingProcess`: probability-space realization of the
  independent flat Rayleigh fading links $h_{s,r}, h_{r,1}, h_{r,2}$ and exponential power gains
  $\gamma_{s,r}, \gamma_{r,1}, \gamma_{r,2}$.
* `Papers.arxiv_2004_12353.receivedRelaySignal`, `Papers.arxiv_2004_12353.receivedDestSignal`,
  `Papers.arxiv_2004_12353.mlMetric`, `Papers.arxiv_2004_12353.sicResidual`: baseband
  superposition signals, ML decision metric, and SIC post-cancellation residual.
* `Papers.arxiv_2004_12353.sinrFrac`, `Papers.arxiv_2004_12353.sinrR1Sr`,
  `Papers.arxiv_2004_12353.sinrR2Sr`, `Papers.arxiv_2004_12353.sinrR2R2`,
  `Papers.arxiv_2004_12353.sinrR1R1`, `Papers.arxiv_2004_12353.sinrC2Sr`,
  `Papers.arxiv_2004_12353.sinrC1Sr`: instantaneous SINRs for R-DFNOMA and C-DFNOMA, with
  threshold-inversion lemmas and `Papers.arxiv_2004_12353.tailProb_min_sinrFrac`.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section II, Table 1 (`kara_draft.tex:506-554`): `pathLossVar`, `RelayLinkGeometry`.
* Section II.A, Eqs. (1)-(12) (`kara_draft.tex:498-609`): `RDFPowerAllocation`,
  `receivedRelaySignal`, `receivedDestSignal`, `mlMetric`, `sicResidual`, `sinrR1Sr`,
  `sinrR2Sr`, `sinrR2R2`, `sinrR1R1`.
* Section II.B, Eqs. (13)-(17) (`kara_draft.tex:610-633`): `CDFPowerAllocation`,
  `sinrC2Sr`, `sinrC1Sr`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2004_12353

/-! ### 1. Large-scale path loss and geometric parameters -/

/-- Large-scale path-loss channel variance $\sigma_{i,k}^2 = \mu d_{i,k}^{-\tau}$ for propagation
constant `μ`, path-loss exponent `τ`, and Euclidean link distance `d`. -/
@[expose] def pathLossVar (μ τ d : ℝ) : ℝ :=
  μ * d ^ (-τ)

/-- Unfolding formula for `pathLossVar`. -/
theorem pathLossVar_def (μ τ d : ℝ) : pathLossVar μ τ d = μ * d ^ (-τ) := rfl

/-- Evaluation lemma for `pathLossVar`. -/
@[simp]
theorem pathLossVar_apply (μ τ d : ℝ) : pathLossVar μ τ d = μ * d ^ (-τ) := rfl

/-- Large-scale path-loss variance is strictly positive when `0 < μ` and `0 < d`. -/
theorem pathLossVar_pos {μ τ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) : 0 < pathLossVar μ τ d :=
  mul_pos hμ (Real.rpow_pos_of_pos hd _)

/-- Larger link distance yields smaller or equal large-scale variance when `0 < μ` and
`0 ≤ τ`. -/
theorem pathLossVar_antitone_dist {μ τ d₁ d₂ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    pathLossVar μ τ d₂ ≤ pathLossVar μ τ d₁ := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd
  have hpow : d₁ ^ τ ≤ d₂ ^ τ := Real.rpow_le_rpow hd₁.le hd hτ
  have hinv : (d₂ ^ τ)⁻¹ ≤ (d₁ ^ τ)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hd₁ _) hpow
  simpa only [pathLossVar_apply, Real.rpow_neg hd₁.le, Real.rpow_neg hd₂.le] using
    mul_le_mul_of_nonneg_left hinv hμ.le

/-- Physical link geometry and transmit power ratios for the two-hop relay network
$S \to R \to \{D_1, D_2\}$ with $0 < d_{r,1} \le d_{r,2}$ ($D_1$ near user, $D_2$ far user). -/
@[ext]
structure RelayLinkGeometry where
  /-- Propagation constant $\mu > 0$. -/
  μ : ℝ
  /-- Path-loss exponent $\tau > 0$. -/
  τ : ℝ
  /-- Euclidean distance $d_{s,r} > 0$ from source to relay. -/
  dSr : ℝ
  /-- Euclidean distance $d_{r,1} > 0$ from relay to near user $D_1$. -/
  dR1 : ℝ
  /-- Euclidean distance $d_{r,2} \ge d_{r,1}$ from relay to far user $D_2$. -/
  dR2 : ℝ
  /-- Source transmit SNR $\rho_s = P_s / N_0 > 0$. -/
  ρS : ℝ
  /-- Relay transmit SNR $\rho_r = P_r / N_0 > 0$. -/
  ρR : ℝ
  /-- Positivity of propagation constant. -/
  hμ : 0 < μ
  /-- Positivity of path-loss exponent. -/
  hτ : 0 < τ
  /-- Positivity of $S$–$R$ distance. -/
  hdSr : 0 < dSr
  /-- Positivity of $R$–$D_1$ distance. -/
  hdR1 : 0 < dR1
  /-- Near/far user distance ordering $d_{r,1} \le d_{r,2}$. -/
  hdR_le : dR1 ≤ dR2
  /-- Positivity of source transmit SNR. -/
  hρS : 0 < ρS
  /-- Positivity of relay transmit SNR. -/
  hρR : 0 < ρR

namespace RelayLinkGeometry

/-- Large-scale variance $\sigma_{s,r}^2 = \mu d_{s,r}^{-\tau}$ on the $S$–$R$ link. -/
@[expose] def σSqSr (g : RelayLinkGeometry) : ℝ := pathLossVar g.μ g.τ g.dSr

/-- Large-scale variance $\sigma_{r,1}^2 = \mu d_{r,1}^{-\tau}$ on the $R$–$D_1$ link. -/
@[expose] def σSqR1 (g : RelayLinkGeometry) : ℝ := pathLossVar g.μ g.τ g.dR1

/-- Large-scale variance $\sigma_{r,2}^2 = \mu d_{r,2}^{-\tau}$ on the $R$–$D_2$ link. -/
@[expose] def σSqR2 (g : RelayLinkGeometry) : ℝ := pathLossVar g.μ g.τ g.dR2

/-- Positivity of $\sigma_{s,r}^2$. -/
theorem σSqSr_pos (g : RelayLinkGeometry) : 0 < g.σSqSr := pathLossVar_pos g.hμ g.hdSr

/-- Positivity of $\sigma_{r,1}^2$. -/
theorem σSqR1_pos (g : RelayLinkGeometry) : 0 < g.σSqR1 := pathLossVar_pos g.hμ g.hdR1

/-- Positivity of $\sigma_{r,2}^2$. -/
theorem σSqR2_pos (g : RelayLinkGeometry) : 0 < g.σSqR2 :=
  pathLossVar_pos g.hμ (lt_of_lt_of_le g.hdR1 g.hdR_le)

/-- Near user $D_1$ has larger or equal average channel gain to $R$ than far user $D_2$:
$\sigma_{r,2}^2 \le \sigma_{r,1}^2$. -/
theorem σSqR2_le_σSqR1 (g : RelayLinkGeometry) : g.σSqR2 ≤ g.σSqR1 :=
  pathLossVar_antitone_dist g.hμ g.hτ.le g.hdR1 g.hdR_le

end RelayLinkGeometry

/-! ### 2. Power allocation and imperfect SIC parameter structures -/

/-- Power allocation and imperfect SIC parameters for proposed Reversed DF-NOMA (R-DFNOMA):
$\alpha_1 > \alpha_2 > 0$, $\alpha_1 + \alpha_2 = 1$ in Phase 1 ($S \to R$),
$\beta_2 > \beta_1 > 0$, $\beta_1 + \beta_2 = 1$ in Phase 2 ($R \to \{D_1, D_2\}$), and
$\Xi_r, \Xi_1 \in [0, 1]$. -/
@[ext]
structure RDFPowerAllocation where
  /-- Source power allocation coefficient $\alpha_1$ for $D_1$'s symbol. -/
  α₁ : ℝ
  /-- Source power allocation coefficient $\alpha_2$ for $D_2$'s symbol. -/
  α₂ : ℝ
  /-- Relay power allocation coefficient $\beta_1$ for $D_1$'s symbol. -/
  β₁ : ℝ
  /-- Relay power allocation coefficient $\beta_2$ for $D_2$'s symbol. -/
  β₂ : ℝ
  /-- Imperfect SIC factor $\Xi_r \in [0, 1]$ at relay $R$. -/
  ΞR : ℝ
  /-- Imperfect SIC factor $\Xi_1 \in [0, 1]$ at destination $D_1$. -/
  Ξ₁ : ℝ
  /-- Strict positivity of $\alpha_2$. -/
  hα₂ : 0 < α₂
  /-- Reversed Phase-1 power ordering $\alpha_2 < \alpha_1$. -/
  hα_ord : α₂ < α₁
  /-- Phase-1 power conservation $\alpha_1 + \alpha_2 = 1$. -/
  hα_sum : α₁ + α₂ = 1
  /-- Strict positivity of $\beta_1$. -/
  hβ₁ : 0 < β₁
  /-- Conventional Phase-2 power ordering $\beta_1 < \beta_2$. -/
  hβ_ord : β₁ < β₂
  /-- Phase-2 power conservation $\beta_1 + \beta_2 = 1$. -/
  hβ_sum : β₁ + β₂ = 1
  /-- Lower bound $0 \le \Xi_r$. -/
  hΞR_nonneg : 0 ≤ ΞR
  /-- Upper bound $\Xi_r \le 1$. -/
  hΞR_le_one : ΞR ≤ 1
  /-- Lower bound $0 \le \Xi_1$. -/
  hΞ₁_nonneg : 0 ≤ Ξ₁
  /-- Upper bound $\Xi_1 \le 1$. -/
  hΞ₁_le_one : Ξ₁ ≤ 1

/-- Positivity of $\alpha_1$ in `RDFPowerAllocation`. -/
theorem RDFPowerAllocation.hα₁ (p : RDFPowerAllocation) : 0 < p.α₁ :=
  lt_trans p.hα₂ p.hα_ord

/-- Positivity of $\beta_2$ in `RDFPowerAllocation`. -/
theorem RDFPowerAllocation.hβ₂ (p : RDFPowerAllocation) : 0 < p.β₂ :=
  lt_trans p.hβ₁ p.hβ_ord

/-- Power allocation and imperfect SIC parameters for benchmark Conventional DF-NOMA (C-DFNOMA):
$\alpha_2^* > \alpha_1^* > 0$, $\alpha_1^* + \alpha_2^* = 1$ in Phase 1 ($S \to R$), and
$\beta_2 > \beta_1 > 0$, $\beta_1 + \beta_2 = 1$ in Phase 2 ($R \to \{D_1, D_2\}$). -/
@[ext]
structure CDFPowerAllocation where
  /-- Source power allocation coefficient $\alpha_1^*$ for $D_1$'s symbol. -/
  α₁Star : ℝ
  /-- Source power allocation coefficient $\alpha_2^*$ for $D_2$'s symbol. -/
  α₂Star : ℝ
  /-- Relay power allocation coefficient $\beta_1$ for $D_1$'s symbol. -/
  β₁ : ℝ
  /-- Relay power allocation coefficient $\beta_2$ for $D_2$'s symbol. -/
  β₂ : ℝ
  /-- Imperfect SIC factor $\Xi_r \in [0, 1]$ at relay $R$. -/
  ΞR : ℝ
  /-- Imperfect SIC factor $\Xi_1 \in [0, 1]$ at destination $D_1$. -/
  Ξ₁ : ℝ
  /-- Strict positivity of $\alpha_1^*$. -/
  hα₁Star : 0 < α₁Star
  /-- Conventional Phase-1 power ordering $\alpha_1^* < \alpha_2^*$. -/
  hαStar_ord : α₁Star < α₂Star
  /-- Phase-1 power conservation $\alpha_1^* + \alpha_2^* = 1$. -/
  hαStar_sum : α₁Star + α₂Star = 1
  /-- Strict positivity of $\beta_1$. -/
  hβ₁ : 0 < β₁
  /-- Conventional Phase-2 power ordering $\beta_1 < \beta_2$. -/
  hβ_ord : β₁ < β₂
  /-- Phase-2 power conservation $\beta_1 + \beta_2 = 1$. -/
  hβ_sum : β₁ + β₂ = 1
  /-- Lower bound $0 \le \Xi_r$. -/
  hΞR_nonneg : 0 ≤ ΞR
  /-- Upper bound $\Xi_r \le 1$. -/
  hΞR_le_one : ΞR ≤ 1
  /-- Lower bound $0 \le \Xi_1$. -/
  hΞ₁_nonneg : 0 ≤ Ξ₁
  /-- Upper bound $\Xi_1 \le 1$. -/
  hΞ₁_le_one : Ξ₁ ≤ 1

/-- Positivity of $\alpha_2^*$ in `CDFPowerAllocation`. -/
theorem CDFPowerAllocation.hα₂Star (p : CDFPowerAllocation) : 0 < p.α₂Star :=
  lt_trans p.hα₁Star p.hαStar_ord

/-- Complementary Phase-1 power allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$
from Section IV (`kara_draft.tex:808`, footnote 3: $\alpha_1^* = 1 - \alpha_1$). -/
@[expose]
def RDFPowerAllocation.toComplementaryCDF (p : RDFPowerAllocation) : CDFPowerAllocation where
  α₁Star := p.α₂
  α₂Star := p.α₁
  β₁ := p.β₁
  β₂ := p.β₂
  ΞR := p.ΞR
  Ξ₁ := p.Ξ₁
  hα₁Star := p.hα₂
  hαStar_ord := p.hα_ord
  hαStar_sum := by linarith [p.hα_sum]
  hβ₁ := p.hβ₁
  hβ_ord := p.hβ_ord
  hβ_sum := p.hβ_sum
  hΞR_nonneg := p.hΞR_nonneg
  hΞR_le_one := p.hΞR_le_one
  hΞ₁_nonneg := p.hΞ₁_nonneg
  hΞ₁_le_one := p.hΞ₁_le_one

/-! ### 3. Baseband superposition signals and ML / SIC detection metrics -/

/-- Superposition-coded received signal at the relay $R$ in Phase 1 (Eq. (1), `kara_draft.tex:557`):
$y_r = \sqrt{P_s} h_{s,r} (\sqrt{\alpha_1} x_1 + \sqrt{\alpha_2} x_2) + n_r$. -/
@[expose] def receivedRelaySignal (pS α₁ α₂ : ℝ) (hSr x₁ x₂ nR : ℂ) : ℂ :=
  (Real.sqrt pS : ℂ) * hSr * ((Real.sqrt α₁ : ℂ) * x₁ + (Real.sqrt α₂ : ℂ) * x₂) + nR

/-- Unfolding formula for `receivedRelaySignal`. -/
theorem receivedRelaySignal_def (pS α₁ α₂ : ℝ) (hSr x₁ x₂ nR : ℂ) :
    receivedRelaySignal pS α₁ α₂ hSr x₁ x₂ nR =
      (Real.sqrt pS : ℂ) * hSr * ((Real.sqrt α₁ : ℂ) * x₁ + (Real.sqrt α₂ : ℂ) * x₂) + nR :=
  rfl

/-- Evaluation lemma for `receivedRelaySignal`. -/
@[simp]
theorem receivedRelaySignal_apply (pS α₁ α₂ : ℝ) (hSr x₁ x₂ nR : ℂ) :
    receivedRelaySignal pS α₁ α₂ hSr x₁ x₂ nR =
      (Real.sqrt pS : ℂ) * hSr * ((Real.sqrt α₁ : ℂ) * x₁ + (Real.sqrt α₂ : ℂ) * x₂) + nR :=
  rfl

/-- Superposition-coded received signal at destination $D_i$ ($i = 1, 2$) in Phase 2
(Eq. (7), `kara_draft.tex:583`):
$y_i = \sqrt{P_r} h_{r,i} (\sqrt{\beta_1} \hat{x}_1 + \sqrt{\beta_2} \hat{x}_2) + n_i$. -/
@[expose] def receivedDestSignal (pR β₁ β₂ : ℝ) (hRi xHat₁ xHat₂ nI : ℂ) : ℂ :=
  (Real.sqrt pR : ℂ) * hRi * ((Real.sqrt β₁ : ℂ) * xHat₁ + (Real.sqrt β₂ : ℂ) * xHat₂) + nI

/-- Unfolding formula for `receivedDestSignal`. -/
theorem receivedDestSignal_def (pR β₁ β₂ : ℝ) (hRi xHat₁ xHat₂ nI : ℂ) :
    receivedDestSignal pR β₁ β₂ hRi xHat₁ xHat₂ nI =
      (Real.sqrt pR : ℂ) * hRi * ((Real.sqrt β₁ : ℂ) * xHat₁ + (Real.sqrt β₂ : ℂ) * xHat₂) + nI :=
  rfl

/-- Evaluation lemma for `receivedDestSignal`. -/
@[simp]
theorem receivedDestSignal_apply (pR β₁ β₂ : ℝ) (hRi xHat₁ xHat₂ nI : ℂ) :
    receivedDestSignal pR β₁ β₂ hRi xHat₁ xHat₂ nI =
      (Real.sqrt pR : ℂ) * hRi * ((Real.sqrt β₁ : ℂ) * xHat₁ + (Real.sqrt β₂ : ℂ) * xHat₂) + nI :=
  rfl

/-- Squared Euclidean maximum-likelihood detection metric
$\|y - \sqrt{P}\,h\,\sqrt{w}\,x_k\|^2$ (Eqs. (2), (4), (8), (10), (13), (14)). -/
@[expose] def mlMetric (y : ℂ) (p w : ℝ) (h xk : ℂ) : ℝ :=
  ‖y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xk‖ ^ 2

/-- Unfolding formula for `mlMetric`. -/
theorem mlMetric_def (y : ℂ) (p w : ℝ) (h xk : ℂ) :
    mlMetric y p w h xk = ‖y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xk‖ ^ 2 := rfl

/-- Evaluation lemma for `mlMetric`. -/
@[simp]
theorem mlMetric_apply (y : ℂ) (p w : ℝ) (h xk : ℂ) :
    mlMetric y p w h xk = ‖y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xk‖ ^ 2 := rfl

/-- Post-SIC residual signal $y' = y - \sqrt{P}\,h\,\sqrt{w}\,\hat{x}$ after subtracting the
regenerated higher-power symbol $\hat{x}$ (Eqs. (5), (11), (15)). -/
@[expose] def sicResidual (y : ℂ) (p w : ℝ) (h xHat : ℂ) : ℂ :=
  y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xHat

/-- Unfolding formula for `sicResidual`. -/
theorem sicResidual_def (y : ℂ) (p w : ℝ) (h xHat : ℂ) :
    sicResidual y p w h xHat = y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xHat := rfl

/-- Evaluation lemma for `sicResidual`. -/
@[simp]
theorem sicResidual_apply (y : ℂ) (p w : ℝ) (h xHat : ℂ) :
    sicResidual y p w h xHat = y - (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xHat := rfl

/-- Exact decomposition of the relay post-SIC residual when $\hat{x}_1$ is subtracted from
`receivedRelaySignal` (Eq. (5)):
$y_{s,r}' = \sqrt{P_s} h_{s,r} \sqrt{\alpha_2} x_2 +
\sqrt{P_s} h_{s,r} \sqrt{\alpha_1}(x_1 - \hat{x}_1) + n_r$. -/
theorem sicResidual_receivedRelaySignal (pS α₁ α₂ : ℝ) (hSr x₁ x₂ xHat₁ nR : ℂ) :
    sicResidual (receivedRelaySignal pS α₁ α₂ hSr x₁ x₂ nR) pS α₁ hSr xHat₁ =
      (Real.sqrt pS : ℂ) * hSr * (Real.sqrt α₂ : ℂ) * x₂ +
        (Real.sqrt pS : ℂ) * hSr * (Real.sqrt α₁ : ℂ) * (x₁ - xHat₁) + nR := by
  simp only [sicResidual_apply, receivedRelaySignal_apply]
  ring

/-- Exact decomposition of the $D_1$ post-SIC residual when $\tilde{x}_2$ is subtracted from
`receivedDestSignal` (Eq. (11)):
$y_{r,1}' = \sqrt{P_r} h_{r,1} \sqrt{\beta_1} \hat{x}_1 +
\sqrt{P_r} h_{r,1} \sqrt{\beta_2}(\hat{x}_2 - \tilde{x}_2) + n_1$. -/
theorem sicResidual_receivedDestSignal (pR β₁ β₂ : ℝ) (hR1 xHat₁ xHat₂ xTilde₂ n₁ : ℂ) :
    sicResidual (receivedDestSignal pR β₁ β₂ hR1 xHat₁ xHat₂ n₁) pR β₂ hR1 xTilde₂ =
      (Real.sqrt pR : ℂ) * hR1 * (Real.sqrt β₁ : ℂ) * xHat₁ +
        (Real.sqrt pR : ℂ) * hR1 * (Real.sqrt β₂ : ℂ) * (xHat₂ - xTilde₂) + n₁ := by
  simp only [sicResidual_apply, receivedDestSignal_apply]
  ring

/-! ### 4. Instantaneous SINRs and threshold-inversion calculus -/

/-- Generic fractional-linear SINR map $\gamma \mapsto \frac{a \gamma}{b \gamma + 1}$. -/
@[expose] def sinrFrac (a b γ : ℝ) : ℝ :=
  (a * γ) / (b * γ + 1)

/-- Unfolding formula for `sinrFrac`. -/
theorem sinrFrac_def (a b γ : ℝ) : sinrFrac a b γ = (a * γ) / (b * γ + 1) := rfl

/-- Evaluation lemma for `sinrFrac`. -/
@[simp]
theorem sinrFrac_apply (a b γ : ℝ) : sinrFrac a b γ = (a * γ) / (b * γ + 1) := rfl

/-- `sinrFrac` vanishes at $\gamma = 0$. -/
theorem sinrFrac_zero (a b : ℝ) : sinrFrac a b 0 = 0 := by
  simp [sinrFrac_apply]

/-- `sinrFrac` is nonnegative for $a \ge 0$, $b \ge 0$, and $\gamma \ge 0$. -/
theorem sinrFrac_nonneg {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    0 ≤ sinrFrac a b γ := by
  rw [sinrFrac_apply]
  positivity

/-- `sinrFrac` is strictly positive for $a > 0$, $b \ge 0$, and $\gamma > 0$. -/
theorem sinrFrac_pos {a b γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    0 < sinrFrac a b γ := by
  rw [sinrFrac_apply]
  positivity

/-- When $b > 0$, $\gamma \ge 0$, and $a > 0$, `sinrFrac a b γ < a / b`. -/
theorem sinrFrac_lt_div {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 ≤ γ) :
    sinrFrac a b γ < a / b := by
  rw [sinrFrac_apply, div_lt_div_iff₀ (by positivity) hb]
  nlinarith

/-- Threshold inversion (`<`): when $b \ge 0$, $\gamma \ge 0$, and $a - b z > 0$,
$z < \frac{a \gamma}{b \gamma + 1} \iff \frac{z}{a - b z} < \gamma$. -/
theorem lt_sinrFrac_iff {a b γ z : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (habz : 0 < a - b * z) :
    z < sinrFrac a b γ ↔ z / (a - b * z) < γ := by
  have hden : 0 < b * γ + 1 := by positivity
  rw [sinrFrac_apply, lt_div_iff₀ hden, div_lt_iff₀ habz]
  constructor <;> intro h <;> nlinarith

/-- Threshold inversion (`≤`): when $b \ge 0$, $\gamma \ge 0$, and $a - b z > 0$,
$\frac{a \gamma}{b \gamma + 1} \le z \iff \gamma \le \frac{z}{a - b z}$. -/
theorem sinrFrac_le_iff {a b γ z : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (habz : 0 < a - b * z) :
    sinrFrac a b γ ≤ z ↔ γ ≤ z / (a - b * z) := by
  rw [← not_lt, lt_sinrFrac_iff hb hγ habz, not_lt]

/-- Threshold inversion (`<` on left): when $b \ge 0$, $\gamma \ge 0$, and $a - b z > 0$,
$\frac{a \gamma}{b \gamma + 1} < z \iff \gamma < \frac{z}{a - b z}$. -/
theorem sinrFrac_lt_iff {a b γ z : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (habz : 0 < a - b * z) :
    sinrFrac a b γ < z ↔ γ < z / (a - b * z) := by
  have hden : 0 < b * γ + 1 := by positivity
  rw [sinrFrac_apply, div_lt_iff₀ hden, lt_div_iff₀ habz]
  constructor <;> intro h <;> nlinarith

/-- R-DFNOMA Phase-1 SINR for $D_1$'s symbol at relay $R$ (Eq. (3), `kara_draft.tex:565`):
$\mathrm{SINR}_1^{(s,r)} =
\frac{\rho_s \alpha_1 \gamma_{s,r}}{\rho_s \alpha_2 \gamma_{s,r} + 1}$. -/
@[expose] def sinrR1Sr (ρS α₁ α₂ γSr : ℝ) : ℝ :=
  sinrFrac (ρS * α₁) (ρS * α₂) γSr

/-- Unfolding formula for `sinrR1Sr`. -/
theorem sinrR1Sr_def (ρS α₁ α₂ γSr : ℝ) :
    sinrR1Sr ρS α₁ α₂ γSr = (ρS * α₁ * γSr) / (ρS * α₂ * γSr + 1) := rfl

/-- Evaluation lemma for `sinrR1Sr`. -/
@[simp]
theorem sinrR1Sr_apply (ρS α₁ α₂ γSr : ℝ) :
    sinrR1Sr ρS α₁ α₂ γSr = (ρS * α₁ * γSr) / (ρS * α₂ * γSr + 1) := rfl

/-- R-DFNOMA Phase-1 SINR for $D_2$'s symbol after SIC at relay $R$
(Eq. (6), `kara_draft.tex:577`):
$\mathrm{SINR}_2^{(s,r)} =
\frac{\rho_s \alpha_2 \gamma_{s,r}}{\Xi_r \rho_s \alpha_1 \gamma_{s,r} + 1}$. -/
@[expose] def sinrR2Sr (ρS α₁ α₂ ΞR γSr : ℝ) : ℝ :=
  sinrFrac (ρS * α₂) (ΞR * ρS * α₁) γSr

/-- Unfolding formula for `sinrR2Sr`. -/
theorem sinrR2Sr_def (ρS α₁ α₂ ΞR γSr : ℝ) :
    sinrR2Sr ρS α₁ α₂ ΞR γSr = (ρS * α₂ * γSr) / (ΞR * ρS * α₁ * γSr + 1) := rfl

/-- Evaluation lemma for `sinrR2Sr`. -/
@[simp]
theorem sinrR2Sr_apply (ρS α₁ α₂ ΞR γSr : ℝ) :
    sinrR2Sr ρS α₁ α₂ ΞR γSr = (ρS * α₂ * γSr) / (ΞR * ρS * α₁ * γSr + 1) := rfl

/-- Phase-2 SINR at far destination $D_2$ (Eq. (9), `kara_draft.tex:591`; shared by R-DFNOMA
and C-DFNOMA):
$\mathrm{SINR}_2^{(r,2)} = \frac{\rho_r \beta_2 \gamma_{r,2}}{\rho_r \beta_1 \gamma_{r,2} + 1}$. -/
@[expose] def sinrR2R2 (ρR β₁ β₂ γR2 : ℝ) : ℝ :=
  sinrFrac (ρR * β₂) (ρR * β₁) γR2

/-- Unfolding formula for `sinrR2R2`. -/
theorem sinrR2R2_def (ρR β₁ β₂ γR2 : ℝ) :
    sinrR2R2 ρR β₁ β₂ γR2 = (ρR * β₂ * γR2) / (ρR * β₁ * γR2 + 1) := rfl

/-- Evaluation lemma for `sinrR2R2`. -/
@[simp]
theorem sinrR2R2_apply (ρR β₁ β₂ γR2 : ℝ) :
    sinrR2R2 ρR β₁ β₂ γR2 = (ρR * β₂ * γR2) / (ρR * β₁ * γR2 + 1) := rfl

/-- Phase-2 SINR after SIC at near destination $D_1$ (Eq. (12), `kara_draft.tex:606`; shared
by R-DFNOMA and C-DFNOMA):
$\mathrm{SINR}_1^{(r,1)} =
\frac{\rho_r \beta_1 \gamma_{r,1}}{\Xi_1 \rho_r \beta_2 \gamma_{r,1} + 1}$. -/
@[expose] def sinrR1R1 (ρR β₁ β₂ Ξ₁ γR1 : ℝ) : ℝ :=
  sinrFrac (ρR * β₁) (Ξ₁ * ρR * β₂) γR1

/-- Unfolding formula for `sinrR1R1`. -/
theorem sinrR1R1_def (ρR β₁ β₂ Ξ₁ γR1 : ℝ) :
    sinrR1R1 ρR β₁ β₂ Ξ₁ γR1 = (ρR * β₁ * γR1) / (Ξ₁ * ρR * β₂ * γR1 + 1) := rfl

/-- Evaluation lemma for `sinrR1R1`. -/
@[simp]
theorem sinrR1R1_apply (ρR β₁ β₂ Ξ₁ γR1 : ℝ) :
    sinrR1R1 ρR β₁ β₂ Ξ₁ γR1 = (ρR * β₁ * γR1) / (Ξ₁ * ρR * β₂ * γR1 + 1) := rfl

/-- C-DFNOMA Phase-1 SINR for $D_2$'s symbol at relay $R$ (Eq. (16), `kara_draft.tex:625`):
$\mathrm{SINR}_2^{(s,r)} =
\frac{\rho_s \alpha_2^* \gamma_{s,r}}{\rho_s \alpha_1^* \gamma_{s,r} + 1}$. -/
@[expose] def sinrC2Sr (ρS α₁Star α₂Star γSr : ℝ) : ℝ :=
  sinrFrac (ρS * α₂Star) (ρS * α₁Star) γSr

/-- Unfolding formula for `sinrC2Sr`. -/
theorem sinrC2Sr_def (ρS α₁Star α₂Star γSr : ℝ) :
    sinrC2Sr ρS α₁Star α₂Star γSr = (ρS * α₂Star * γSr) / (ρS * α₁Star * γSr + 1) := rfl

/-- Evaluation lemma for `sinrC2Sr`. -/
@[simp]
theorem sinrC2Sr_apply (ρS α₁Star α₂Star γSr : ℝ) :
    sinrC2Sr ρS α₁Star α₂Star γSr = (ρS * α₂Star * γSr) / (ρS * α₁Star * γSr + 1) := rfl

/-- C-DFNOMA Phase-1 SINR for $D_1$'s symbol after SIC at relay $R$
(Eq. (17), `kara_draft.tex:629`):
$\mathrm{SINR}_1^{(s,r)} =
\frac{\rho_s \alpha_1^* \gamma_{s,r}}{\Xi_r \rho_s \alpha_2^* \gamma_{s,r} + 1}$. -/
@[expose] def sinrC1Sr (ρS α₁Star α₂Star ΞR γSr : ℝ) : ℝ :=
  sinrFrac (ρS * α₁Star) (ΞR * ρS * α₂Star) γSr

/-- Unfolding formula for `sinrC1Sr`. -/
theorem sinrC1Sr_def (ρS α₁Star α₂Star ΞR γSr : ℝ) :
    sinrC1Sr ρS α₁Star α₂Star ΞR γSr =
      (ρS * α₁Star * γSr) / (ΞR * ρS * α₂Star * γSr + 1) := rfl

/-- Evaluation lemma for `sinrC1Sr`. -/
@[simp]
theorem sinrC1Sr_apply (ρS α₁Star α₂Star ΞR γSr : ℝ) :
    sinrC1Sr ρS α₁Star α₂Star ΞR γSr =
      (ρS * α₁Star * γSr) / (ΞR * ρS * α₂Star * γSr + 1) := rfl

/-! ### 5. Probability-space Rayleigh fading process and minimum-SINR tail laws -/

/-- Probability-space realization of the independent flat Rayleigh fading links
$h_{s,r} \sim \mathcal{CN}(0, \sigma_{s,r}^2)$, $h_{r,1} \sim \mathcal{CN}(0, \sigma_{r,1}^2)$,
$h_{r,2} \sim \mathcal{CN}(0, \sigma_{r,2}^2)$ over a probability space `(Ω, mΩ, P)`. -/
structure RelayFadingProcess (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    (g : RelayLinkGeometry) where
  /-- Complex fading coefficient $h_{s,r}$ on the $S$–$R$ link. -/
  hSr : Ω → ℂ
  /-- Complex fading coefficient $h_{r,1}$ on the $R$–$D_1$ link. -/
  hR1 : Ω → ℂ
  /-- Complex fading coefficient $h_{r,2}$ on the $R$–$D_2$ link. -/
  hR2 : Ω → ℂ
  /-- $h_{s,r}$ is distributed as $\mathcal{CN}(0, \sigma_{s,r}^2)$. -/
  law_hSr : HasLaw hSr (InformationTheory.complexGaussian1D 0 g.σSqSr) P
  /-- $h_{r,1}$ is distributed as $\mathcal{CN}(0, \sigma_{r,1}^2)$. -/
  law_hR1 : HasLaw hR1 (InformationTheory.complexGaussian1D 0 g.σSqR1) P
  /-- $h_{r,2}$ is distributed as $\mathcal{CN}(0, \sigma_{r,2}^2)$. -/
  law_hR2 : HasLaw hR2 (InformationTheory.complexGaussian1D 0 g.σSqR2) P
  /-- Independence of $h_{s,r}$ and $h_{r,1}$. -/
  indep_hSr_hR1 : IndepFun hSr hR1 P
  /-- Independence of $h_{s,r}$ and $h_{r,2}$. -/
  indep_hSr_hR2 : IndepFun hSr hR2 P

namespace RelayFadingProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : RelayLinkGeometry}

/-- Channel power gain $\gamma_{s,r} = \|h_{s,r}\|^2$. -/
@[expose] def γSr (proc : RelayFadingProcess Ω P g) (ω : Ω) : ℝ := ‖proc.hSr ω‖ ^ 2

/-- Channel power gain $\gamma_{r,1} = \|h_{r,1}\|^2$. -/
@[expose] def γR1 (proc : RelayFadingProcess Ω P g) (ω : Ω) : ℝ := ‖proc.hR1 ω‖ ^ 2

/-- Channel power gain $\gamma_{r,2} = \|h_{r,2}\|^2$. -/
@[expose] def γR2 (proc : RelayFadingProcess Ω P g) (ω : Ω) : ℝ := ‖proc.hR2 ω‖ ^ 2

/-- $\gamma_{s,r}$ follows $\mathrm{Exp}(1/\sigma_{s,r}^2)$. -/
theorem law_γSr (proc : RelayFadingProcess Ω P g) :
    HasLaw proc.γSr (expMeasure g.σSqSr⁻¹) P :=
  proc.law_hSr.norm_sq_complexGaussian1D g.σSqSr_pos

/-- $\gamma_{r,1}$ follows $\mathrm{Exp}(1/\sigma_{r,1}^2)$. -/
theorem law_γR1 (proc : RelayFadingProcess Ω P g) :
    HasLaw proc.γR1 (expMeasure g.σSqR1⁻¹) P :=
  proc.law_hR1.norm_sq_complexGaussian1D g.σSqR1_pos

/-- $\gamma_{r,2}$ follows $\mathrm{Exp}(1/\sigma_{r,2}^2)$. -/
theorem law_γR2 (proc : RelayFadingProcess Ω P g) :
    HasLaw proc.γR2 (expMeasure g.σSqR2⁻¹) P :=
  proc.law_hR2.norm_sq_complexGaussian1D g.σSqR2_pos

private lemma measurable_norm_sq_complex : Measurable fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop

/-- Independence of $\gamma_{s,r}$ and $\gamma_{r,1}$. -/
theorem indep_γSr_γR1 (proc : RelayFadingProcess Ω P g) :
    IndepFun proc.γSr proc.γR1 P :=
  proc.indep_hSr_hR1.comp measurable_norm_sq_complex measurable_norm_sq_complex

/-- Independence of $\gamma_{s,r}$ and $\gamma_{r,2}$. -/
theorem indep_γSr_γR2 (proc : RelayFadingProcess Ω P g) :
    IndepFun proc.γSr proc.γR2 P :=
  proc.indep_hSr_hR2.comp measurable_norm_sq_complex measurable_norm_sq_complex

end RelayFadingProcess

/-- Canonical product-space realization of `RelayFadingProcess` on `ℂ × ℂ × ℂ`. -/
@[expose] def canonicalRelayFadingProcess (g : RelayLinkGeometry) :
    RelayFadingProcess (ℂ × ℂ × ℂ)
      ((InformationTheory.complexGaussian1D 0 g.σSqSr).prod
        ((InformationTheory.complexGaussian1D 0 g.σSqR1).prod
          (InformationTheory.complexGaussian1D 0 g.σSqR2))) g where
  hSr ω := ω.1
  hR1 ω := ω.2.1
  hR2 ω := ω.2.2
  law_hSr :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := by simp }
  law_hR1 :=
    { aemeasurable := (measurable_fst.comp measurable_snd).aemeasurable
      map_eq := by
        have hcomp : (fun ω : ℂ × ℂ × ℂ ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_fst measurable_snd]
        simp }
  law_hR2 :=
    { aemeasurable := (measurable_snd.comp measurable_snd).aemeasurable
      map_eq := by
        have hcomp : (fun ω : ℂ × ℂ × ℂ ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
        simp }
  indep_hSr_hR1 := by
    have hindep : IndepFun (Prod.fst : ℂ × ℂ × ℂ → ℂ) Prod.snd
        ((InformationTheory.complexGaussian1D 0 g.σSqSr).prod
          ((InformationTheory.complexGaussian1D 0 g.σSqR1).prod
            (InformationTheory.complexGaussian1D 0 g.σSqR2))) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      have hinter : (Prod.fst : ℂ × ℂ × ℂ → ℂ) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
      have h1 : (Prod.fst : ℂ × ℂ × ℂ → ℂ) ⁻¹' s = s ×ˢ univ := by ext ⟨a, b⟩; simp
      have h2 : (Prod.snd : ℂ × ℂ × ℂ → ℂ × ℂ) ⁻¹' t = univ ×ˢ t := by ext ⟨a, b⟩; simp
      rw [hinter, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp only [measure_univ, mul_one, one_mul]
    exact hindep.comp measurable_id measurable_fst
  indep_hSr_hR2 := by
    have hindep : IndepFun (Prod.fst : ℂ × ℂ × ℂ → ℂ) Prod.snd
        ((InformationTheory.complexGaussian1D 0 g.σSqSr).prod
          ((InformationTheory.complexGaussian1D 0 g.σSqR1).prod
            (InformationTheory.complexGaussian1D 0 g.σSqR2))) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      have hinter : (Prod.fst : ℂ × ℂ × ℂ → ℂ) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
      have h1 : (Prod.fst : ℂ × ℂ × ℂ → ℂ) ⁻¹' s = s ×ˢ univ := by ext ⟨a, b⟩; simp
      have h2 : (Prod.snd : ℂ × ℂ × ℂ → ℂ × ℂ) ⁻¹' t = univ ×ˢ t := by ext ⟨a, b⟩; simp
      rw [hinter, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp only [measure_univ, mul_one, one_mul]
    exact hindep.comp measurable_id measurable_snd

/-- Tail probability of a single exponential random variable $X \sim \mathrm{Exp}(\sigma^{-2})$:
$P(t < X) = \exp(-t / \sigma^2)$ for $t \ge 0$ and $\sigma^2 > 0$. -/
theorem HasLaw.measureReal_gt_expMeasure_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σSq : ℝ} (hX : HasLaw X (expMeasure σSq⁻¹) P)
    (hσ : 0 < σSq) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < X ω} = Real.exp (-t / σSq) := by
  have hset : {ω | t < X ω} = X ⁻¹' Ioi t := rfl
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
    hX.map_eq, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr hσ) t,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  congr 1
  field_simp

/-- Tail probability of `sinrFrac a b X` when $X \sim \mathrm{Exp}(\sigma^{-2})$:
for $z \ge 0$, $b \ge 0$, $\sigma^2 > 0$, and $a - b z > 0$,
$P(z < \mathrm{sinrFrac}(a, b, X)) = \exp\!\left(-\frac{z}{(a - b z)\sigma^2}\right)$. -/
theorem HasLaw.measureReal_gt_sinrFrac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σSq a b z : ℝ}
    (hX : HasLaw X (expMeasure σSq⁻¹) P) (hσ : 0 < σSq) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (habz : 0 < a - b * z) :
    P.real {ω | z < sinrFrac a b (X ω)} = Real.exp (-z / ((a - b * z) * σSq)) := by
  have hae : ∀ᵐ ω ∂P, 0 < X ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX
  have heq : {ω | z < sinrFrac a b (X ω)} =ᵐ[P] {ω | z / (a - b * z) < X ω} := by
    filter_upwards [hae] with ω hω
    exact lt_sinrFrac_iff hb hω.le habz
  rw [measureReal_congr heq,
    HasLaw.measureReal_gt_expMeasure_inv hX hσ (div_nonneg hz habz.le)]
  congr 1
  field_simp

/-- When $b > 0$, $a > 0$, $\sigma^2 > 0$, and $a / b \le z$,
$P(z < \mathrm{sinrFrac}(a, b, X)) = 0$. -/
theorem HasLaw.measureReal_gt_sinrFrac_eq_zero_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σSq a b z : ℝ}
    (hX : HasLaw X (expMeasure σSq⁻¹) P) (ha : 0 < a) (hb : 0 < b) (hz : a / b ≤ z) :
    P.real {ω | z < sinrFrac a b (X ω)} = 0 := by
  have hae : ∀ᵐ ω ∂P, 0 < X ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX
  have hempty : {ω | z < sinrFrac a b (X ω)} =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hae] with ω hω
    exact ⟨fun h ↦ (not_lt.mpr (le_trans (sinrFrac_lt_div ha hb hω.le).le hz)) h, False.elim⟩
  rw [measureReal_congr hempty]
  simp

private lemma measurable_sinrFrac (a b : ℝ) : Measurable (sinrFrac a b) := by
  unfold sinrFrac
  fun_prop

/-- Joint survival probability of
$Z = \min\{\mathrm{sinrFrac}(a_1, b_1, X_1),\, \mathrm{sinrFrac}(a_2, b_2, X_2)\}$
for independent $X_1 \sim \mathrm{Exp}(\sigma_1^{-2})$ and $X_2 \sim \mathrm{Exp}(\sigma_2^{-2})$:
for $z \ge 0$, $b_1, b_2 \ge 0$, $\sigma_1^2, \sigma_2^2 > 0$, $a_1 - b_1 z > 0$, and
$a_2 - b_2 z > 0$,
$P(z < Z) =
\exp\!\left(-\frac{z}{(a_1 - b_1 z)\sigma_1^2} - \frac{z}{(a_2 - b_2 z)\sigma_2^2}\right)$. -/
theorem tailProb_min_sinrFrac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {σ₁Sq σ₂Sq a₁ b₁ a₂ b₂ z : ℝ}
    (hindep : IndepFun X₁ X₂ P) (hX₁ : HasLaw X₁ (expMeasure σ₁Sq⁻¹) P)
    (hX₂ : HasLaw X₂ (expMeasure σ₂Sq⁻¹) P) (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hz : 0 ≤ z)
    (hab₁ : 0 < a₁ - b₁ * z) (hab₂ : 0 < a₂ - b₂ * z) :
    P.real {ω | z < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))} =
      Real.exp (-z / ((a₁ - b₁ * z) * σ₁Sq) - z / ((a₂ - b₂ * z) * σ₂Sq)) := by
  have hindep_sinr :
      IndepFun (fun ω ↦ sinrFrac a₁ b₁ (X₁ ω)) (fun ω ↦ sinrFrac a₂ b₂ (X₂ ω)) P :=
    hindep.comp (measurable_sinrFrac a₁ b₁) (measurable_sinrFrac a₂ b₂)
  have hset : {ω | z < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))} =
      (fun ω ↦ sinrFrac a₁ b₁ (X₁ ω)) ⁻¹' Ioi z ∩
        (fun ω ↦ sinrFrac a₂ b₂ (X₂ ω)) ⁻¹' Ioi z := by
    ext ω
    simp [lt_min_iff]
  rw [hset, measureReal_def,
    hindep_sinr.measure_inter_preimage_eq_mul (Ioi z) (Ioi z) measurableSet_Ioi measurableSet_Ioi,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change P.real {ω | z < sinrFrac a₁ b₁ (X₁ ω)} * P.real {ω | z < sinrFrac a₂ b₂ (X₂ ω)} = _
  rw [HasLaw.measureReal_gt_sinrFrac hX₁ hσ₁ hb₁ hz hab₁,
    HasLaw.measureReal_gt_sinrFrac hX₂ hσ₂ hb₂ hz hab₂,
    ← Real.exp_add]
  congr 1
  ring

/-- Vanishing of the joint survival probability of
$Z = \min\{\mathrm{sinrFrac}(a_1, b_1, X_1),\, \mathrm{sinrFrac}(a_2, b_2, X_2)\}$
when $z$ exceeds either hop's interference-limited ceiling $a_1 / b_1$ or $a_2 / b_2$. -/
theorem tailProb_min_sinrFrac_eq_zero_of_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {σ₁Sq σ₂Sq a₁ b₁ a₂ b₂ z : ℝ}
    (hX₁ : HasLaw X₁ (expMeasure σ₁Sq⁻¹) P) (hX₂ : HasLaw X₂ (expMeasure σ₂Sq⁻¹) P)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hge : (0 < b₁ ∧ a₁ / b₁ ≤ z) ∨ (0 < b₂ ∧ a₂ / b₂ ≤ z)) :
    P.real {ω | z < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))} = 0 := by
  have hae₁ : ∀ᵐ ω ∂P, 0 < X₁ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX₁
  have hae₂ : ∀ᵐ ω ∂P, 0 < X₂ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX₂
  have hempty : {ω | z < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))} =ᵐ[P]
      (∅ : Set Ω) := by
    filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    refine ⟨fun h ↦ ?_, False.elim⟩
    rcases hge with ⟨hb₁p, hz₁⟩ | ⟨hb₂p, hz₂⟩
    · exact (not_lt.mpr (min_le_of_left_le
        (le_trans (sinrFrac_lt_div ha₁ hb₁p hω₁.le).le hz₁))) h
    · exact (not_lt.mpr (min_le_of_right_le
        (le_trans (sinrFrac_lt_div ha₂ hb₂p hω₂.le).le hz₂))) h
  rw [measureReal_congr hempty]
  simp

end Papers.arxiv_2004_12353

end
