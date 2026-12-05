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

public import Papers.arxiv_2004_12353.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real

/-!
# Outage Probability Analysis for Reversed and Conventional DF-NOMA

This module formalizes Section III.B and the outage probability analysis in Section IV.A of
Ferdi Kara and Hakan Kaya, *Improved User Fairness in Decode-Forward Relaying Non-orthogonal
Multiple Access Schemes with Imperfect SIC* (`arXiv:2004.12353v1`), covering:

1. **Outage events and target SINR thresholds**: equivalence between the end-to-end rate outage
   event $R_i = \frac{1}{2}\min\{\log_2(1+\mathrm{SINR}_i^{(s,r)}),
   \log_2(1+\mathrm{SINR}_i^{(r,i)})\} < \acute{R}_i$ and the minimum-SINR threshold event
   $\min\{\mathrm{SINR}_i^{(s,r)}, \mathrm{SINR}_i^{(r,i)}\} < \phi_i$ with
   $\phi_i = 2^{2\acute{R}_i} - 1$.
2. **Exact closed-form outage probabilities**: probability-space identities equating user outage
   probabilities under independent Rayleigh fading to closed-form exponential expressions in the
   unsaturated regime and to $1$ above the interference-limited SINR ceiling, for both
   Reversed DF-NOMA (R-DFNOMA) and Conventional DF-NOMA (C-DFNOMA).
3. **Qualitative analytic properties**: range bounds $[0, 1]$, strict monotonicity in transmit
   SNRs $(\rho_s, \rho_r)$, monotonicity in target rate thresholds $\phi_i$ and imperfect SIC
   coefficients $(\Xi_1, \Xi_r)$, and high-SNR convergence to $0$ vs. an irreducible outage floor
   of $1$.

## Main declarations

* `Papers.arxiv_2004_12353.targetSinr`: target SINR threshold $\phi_i = 2^{2\acute{R}_i} - 1$.
* `Papers.arxiv_2004_12353.half_min_logb_lt_iff`: exact equivalence between rate outage and
  minimum-SINR threshold outage.
* `Papers.arxiv_2004_12353.outageProbR1`, `Papers.arxiv_2004_12353.outageProbR2`,
  `Papers.arxiv_2004_12353.outageProbC1`, `Papers.arxiv_2004_12353.outageProbC2`:
  probability-space outage probabilities for R-DFNOMA and C-DFNOMA.
* `Papers.arxiv_2004_12353.outageFormulaR1`, `Papers.arxiv_2004_12353.outageFormulaR2`,
  `Papers.arxiv_2004_12353.outageFormulaC1`, `Papers.arxiv_2004_12353.outageFormulaC2`:
  closed-form outage probability formulas with saturation at the interference-limited ceiling.
* `Papers.arxiv_2004_12353.outageProbR1_eq_outageFormulaR1`,
  `Papers.arxiv_2004_12353.outageProbR2_eq_outageFormulaR2`,
  `Papers.arxiv_2004_12353.outageProbC1_eq_outageFormulaC1`,
  `Papers.arxiv_2004_12353.outageProbC2_eq_outageFormulaC2`: exact closed-form outage theorems.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section III.B, Eqs. (25)-(27) (`kara_draft.tex:680-694`): `targetSinr`, `half_min_logb_lt_iff`,
  `outageProbR1`, `outageProbR2`, `outageProbC1`, `outageProbC2`.
* Section III.B, Eqs. (28)-(29) (`kara_draft.tex:695-707`): `outageFormulaR1`, `outageFormulaR2`,
  `outageFormulaC1`, `outageFormulaC2`, `outageProbR1_eq_outageFormulaR1`,
  `outageProbR2_eq_outageFormulaR2`, `outageProbC1_eq_outageFormulaC1`,
  `outageProbC2_eq_outageFormulaC2`.
* Section IV.A (`kara_draft.tex:825, 837`): range bounds, monotonicity in SNRs, target rate, and
  imperfect SIC, and high-SNR limits.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the piecewise saturation $P_i(\mathrm{out}) = 1$
when $\phi_i$ reaches or exceeds the interference-limited SINR ceiling in Eqs. (28)-(29).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2004_12353

/-! ### 1. Outage events and target SINR thresholds -/

/-- Target SINR threshold $\phi_i = 2^{2 \acute{R}_i} - 1$ for target rate $\acute{R}_i$
(Section III.B, `kara_draft.tex:694`). -/
def targetSinr (rTarget : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * rTarget) - 1

/-- Unfolding formula for `targetSinr`. -/
theorem targetSinr_def : targetSinr = fun rTarget : ℝ ↦ (2 : ℝ) ^ (2 * rTarget) - 1 := by
  rfl

/-- Evaluation lemma for `targetSinr`. -/
@[simp]
theorem targetSinr_apply (rTarget : ℝ) : targetSinr rTarget = (2 : ℝ) ^ (2 * rTarget) - 1 := by
  rfl

/-- Zero target rate corresponds to zero target SINR threshold. -/
theorem targetSinr_zero : targetSinr 0 = 0 := by
  simp [targetSinr_apply]

/-- Strictly positive target rate yields strictly positive target SINR threshold. -/
theorem targetSinr_pos {rTarget : ℝ} (hr : 0 < rTarget) : 0 < targetSinr rTarget := by
  rw [targetSinr_apply]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * rTarget) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  linarith

/-- Nonnegative target rate yields nonnegative target SINR threshold. -/
theorem targetSinr_nonneg {rTarget : ℝ} (hr : 0 ≤ rTarget) : 0 ≤ targetSinr rTarget := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · exact (targetSinr_pos hpos).le

/-- Target SINR threshold is strictly increasing in target rate. -/
theorem targetSinr_strictMono : StrictMono targetSinr := by
  intro a b hab
  simp only [targetSinr_apply]
  have hpow : (2 : ℝ) ^ (2 * a) < (2 : ℝ) ^ (2 * b) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  linarith

/-- Target SINR threshold is monotone in target rate. -/
theorem targetSinr_mono : Monotone targetSinr :=
  targetSinr_strictMono.monotone

private lemma logb_two_one_add_lt_iff {x y : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) < y ↔ x < (2 : ℝ) ^ y - 1 := by
  have hx1 : 0 < 1 + x := by linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hx1]
  constructor <;> intro h <;> linarith

/-- Exact equivalence between end-to-end two-hop DF-NOMA rate outage and minimum-SINR threshold
outage (Eqs. (25)-(27), `kara_draft.tex:680-694`):
$\frac{1}{2}\min\{\log_2(1 + \gamma_1), \log_2(1 + \gamma_2)\} < \acute{R} \iff
\min\{\gamma_1, \gamma_2\} < 2^{2\acute{R}} - 1$. -/
theorem half_min_logb_lt_iff {sinrSr sinrRi rTarget : ℝ}
    (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) (_hr : 0 ≤ rTarget) :
    (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi)) < rTarget ↔
      min sinrSr sinrRi < targetSinr rTarget := by
  rw [targetSinr_apply]
  have hhalf :
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi)) < rTarget ↔
        min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi)) < 2 * rTarget := by
    constructor <;> intro h <;> linarith
  rw [hhalf, min_lt_iff, min_lt_iff, logb_two_one_add_lt_iff hSr, logb_two_one_add_lt_iff hRi]

/-- Probability-space outage probability for near user $D_1$ in R-DFNOMA
(Eq. (25), `kara_draft.tex:686`). -/
def outageProbR1 {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation)
    (rTarget₁ : ℝ) : ℝ :=
  P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω)))
    (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁}

/-- Unfolding formula for `outageProbR1`. -/
theorem outageProbR1_def {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    outageProbR1 P proc p = fun rTarget₁ ↦
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} := by
  rfl

/-- Evaluation lemma for `outageProbR1`. -/
@[simp]
theorem outageProbR1_apply {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation)
    (rTarget₁ : ℝ) :
    outageProbR1 P proc p rTarget₁ =
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} := by
  rfl

/-- Probability-space outage probability for far user $D_2$ in R-DFNOMA
(Eq. (25), `kara_draft.tex:686`). -/
def outageProbR2 {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation)
    (rTarget₂ : ℝ) : ℝ :=
  P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω)))
    (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂}

/-- Unfolding formula for `outageProbR2`. -/
theorem outageProbR2_def {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    outageProbR2 P proc p = fun rTarget₂ ↦
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} := by
  rfl

/-- Evaluation lemma for `outageProbR2`. -/
@[simp]
theorem outageProbR2_apply {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation)
    (rTarget₂ : ℝ) :
    outageProbR2 P proc p rTarget₂ =
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} := by
  rfl

/-- Probability-space outage probability for near user $D_1$ in C-DFNOMA. -/
def outageProbC1 {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation)
    (rTarget₁ : ℝ) : ℝ :=
  P.real {ω | (1 / 2) * min
    (Real.logb 2 (1 + sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω)))
    (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁}

/-- Unfolding formula for `outageProbC1`. -/
theorem outageProbC1_def {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    outageProbC1 P proc p = fun rTarget₁ ↦
      P.real {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} := by
  rfl

/-- Evaluation lemma for `outageProbC1`. -/
@[simp]
theorem outageProbC1_apply {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation)
    (rTarget₁ : ℝ) :
    outageProbC1 P proc p rTarget₁ =
      P.real {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} := by
  rfl

/-- Probability-space outage probability for far user $D_2$ in C-DFNOMA. -/
def outageProbC2 {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation)
    (rTarget₂ : ℝ) : ℝ :=
  P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω)))
    (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂}

/-- Unfolding formula for `outageProbC2`. -/
theorem outageProbC2_def {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    outageProbC2 P proc p = fun rTarget₂ ↦
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} := by
  rfl

/-- Evaluation lemma for `outageProbC2`. -/
@[simp]
theorem outageProbC2_apply {Ω : Type*} [MeasurableSpace Ω] {g : RelayLinkGeometry}
    (P : Measure Ω) (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation)
    (rTarget₂ : ℝ) :
    outageProbC2 P proc p rTarget₂ =
      P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} := by
  rfl

/-! ### 2. Closed-form outage probabilities (Eqs. (28)-(29) with ceiling saturation) -/

/-- Closed-form outage probability formula for near user $D_1$ in R-DFNOMA
(Eq. (28), `kara_draft.tex:698`, extended by $1$ at or above the interference-limited ceiling). -/
def outageFormulaR1 (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) : ℝ :=
  if φ₁ < α₁ / α₂ ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
    1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
  else
    1

/-- Unfolding formula for `outageFormulaR1`. -/
theorem outageFormulaR1_def (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 = fun φ₁ ↦
      if φ₁ < α₁ / α₂ ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
        1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
          φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
      else
        1 := by
  rfl

/-- Evaluation lemma for `outageFormulaR1`. -/
@[simp]
theorem outageFormulaR1_apply (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ =
      if φ₁ < α₁ / α₂ ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
        1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
          φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
      else
        1 := by
  rfl

/-- Closed-form outage probability formula for far user $D_2$ in R-DFNOMA
(Eq. (29), `kara_draft.tex:705`, extended by $1$ at or above the interference-limited ceiling). -/
def outageFormulaR2 (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) : ℝ :=
  if (ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) ∧ φ₂ < β₂ / β₁ then
    1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
      φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
  else
    1

/-- Unfolding formula for `outageFormulaR2`. -/
theorem outageFormulaR2_def (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 = fun φ₂ ↦
      if (ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) ∧ φ₂ < β₂ / β₁ then
        1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
          φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
      else
        1 := by
  rfl

/-- Evaluation lemma for `outageFormulaR2`. -/
@[simp]
theorem outageFormulaR2_apply (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ =
      if (ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) ∧ φ₂ < β₂ / β₁ then
        1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
          φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
      else
        1 := by
  rfl

/-- Closed-form outage probability formula for near user $D_1$ in C-DFNOMA. -/
def outageFormulaC1 (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ : ℝ) : ℝ :=
  if (ΞR = 0 ∨ φ₁ < α₁Star / (α₂Star * ΞR)) ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
    1 - Real.exp (-φ₁ / ((α₁Star - α₂Star * ΞR * φ₁) * ρS * σSqSr) -
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
  else
    1

/-- Unfolding formula for `outageFormulaC1`. -/
theorem outageFormulaC1_def (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 : ℝ) :
    outageFormulaC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 = fun φ₁ ↦
      if (ΞR = 0 ∨ φ₁ < α₁Star / (α₂Star * ΞR)) ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
        1 - Real.exp (-φ₁ / ((α₁Star - α₂Star * ΞR * φ₁) * ρS * σSqSr) -
          φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
      else
        1 := by
  rfl

/-- Evaluation lemma for `outageFormulaC1`. -/
@[simp]
theorem outageFormulaC1_apply (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ : ℝ) :
    outageFormulaC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ =
      if (ΞR = 0 ∨ φ₁ < α₁Star / (α₂Star * ΞR)) ∧ (Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) then
        1 - Real.exp (-φ₁ / ((α₁Star - α₂Star * ΞR * φ₁) * ρS * σSqSr) -
          φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))
      else
        1 := by
  rfl

/-- Closed-form outage probability formula for far user $D_2$ in C-DFNOMA. -/
def outageFormulaC2 (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ : ℝ) : ℝ :=
  if φ₂ < α₂Star / α₁Star ∧ φ₂ < β₂ / β₁ then
    1 - Real.exp (-φ₂ / ((α₂Star - α₁Star * φ₂) * ρS * σSqSr) -
      φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
  else
    1

/-- Unfolding formula for `outageFormulaC2`. -/
theorem outageFormulaC2_def (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) :
    outageFormulaC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 = fun φ₂ ↦
      if φ₂ < α₂Star / α₁Star ∧ φ₂ < β₂ / β₁ then
        1 - Real.exp (-φ₂ / ((α₂Star - α₁Star * φ₂) * ρS * σSqSr) -
          φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
      else
        1 := by
  rfl

/-- Evaluation lemma for `outageFormulaC2`. -/
@[simp]
theorem outageFormulaC2_apply (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ : ℝ) :
    outageFormulaC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ =
      if φ₂ < α₂Star / α₁Star ∧ φ₂ < β₂ / β₁ then
        1 - Real.exp (-φ₂ / ((α₂Star - α₁Star * φ₂) * ρS * σSqSr) -
          φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))
      else
        1 := by
  rfl

/-- Explicit unsaturated-regime form of Eq. (28) for near user $D_1$ in R-DFNOMA. -/
theorem outageFormulaR1_of_lt {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h₁ : φ₁ < α₁ / α₂) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ =
      1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1)) := by
  simp [outageFormulaR1_apply, h₁, h₂]

/-- Explicit unsaturated-regime form of Eq. (29) for far user $D_2$ in R-DFNOMA. -/
theorem outageFormulaR2_of_lt {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) (h₂ : φ₂ < β₂ / β₁) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ =
      1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2)) := by
  simp [outageFormulaR2_apply, h₁, h₂]

/-- Explicit unsaturated-regime form for near user $D_1$ in C-DFNOMA. -/
theorem outageFormulaC1_of_lt {ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h₁ : ΞR = 0 ∨ φ₁ < α₁Star / (α₂Star * ΞR)) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    outageFormulaC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ =
      1 - Real.exp (-φ₁ / ((α₁Star - α₂Star * ΞR * φ₁) * ρS * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1)) := by
  simp [outageFormulaC1_apply, h₁, h₂]

/-- Explicit unsaturated-regime form for far user $D_2$ in C-DFNOMA. -/
theorem outageFormulaC2_of_lt {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ : ℝ}
    (h₁ : φ₂ < α₂Star / α₁Star) (h₂ : φ₂ < β₂ / β₁) :
    outageFormulaC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ =
      1 - Real.exp (-φ₂ / ((α₂Star - α₁Star * φ₂) * ρS * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2)) := by
  simp [outageFormulaC2_apply, h₁, h₂]

/-- Saturated-regime identity $P_1(\mathrm{out}) = 1$ for R-DFNOMA when $\phi_1$ meets or exceeds
either hop's interference-limited ceiling (`kara_draft.tex:837`). -/
theorem outageFormulaR1_eq_one_of_ge {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h : α₁ / α₂ ≤ φ₁ ∨ (0 < Ξ₁ ∧ β₁ / (β₂ * Ξ₁) ≤ φ₁)) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ = 1 := by
  rw [outageFormulaR1_apply, ite_eq_right_iff.mpr]
  rintro ⟨h₁, h₂⟩
  rcases h with hge₁ | ⟨hΞ, hge₂⟩
  · exact absurd h₁ (not_lt.mpr hge₁)
  · rcases h₂ with rfl | hlt₂
    · exact absurd rfl hΞ.ne'
    · exact absurd hlt₂ (not_lt.mpr hge₂)

/-- Saturated-regime identity $P_2(\mathrm{out}) = 1$ for R-DFNOMA when $\phi_2$ meets or exceeds
either hop's interference-limited ceiling (`kara_draft.tex:837`). -/
theorem outageFormulaR2_eq_one_of_ge {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (h : (0 < ΞR ∧ α₂ / (α₁ * ΞR) ≤ φ₂) ∨ β₂ / β₁ ≤ φ₂) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ = 1 := by
  rw [outageFormulaR2_apply, ite_eq_right_iff.mpr]
  rintro ⟨h₁, h₂⟩
  rcases h with ⟨hΞ, hge₁⟩ | hge₂
  · rcases h₁ with rfl | hlt₁
    · exact absurd rfl hΞ.ne'
    · exact absurd hlt₁ (not_lt.mpr hge₁)
  · exact absurd h₂ (not_lt.mpr hge₂)

/-- Saturated-regime identity $P_1(\mathrm{out}) = 1$ for C-DFNOMA when $\phi_1$ meets or exceeds
either hop's interference-limited ceiling. -/
theorem outageFormulaC1_eq_one_of_ge {ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h : (0 < ΞR ∧ α₁Star / (α₂Star * ΞR) ≤ φ₁) ∨ (0 < Ξ₁ ∧ β₁ / (β₂ * Ξ₁) ≤ φ₁)) :
    outageFormulaC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 φ₁ = 1 := by
  rw [outageFormulaC1_apply, ite_eq_right_iff.mpr]
  rintro ⟨h₁, h₂⟩
  rcases h with ⟨hΞ, hge₁⟩ | ⟨hΞ, hge₂⟩
  · rcases h₁ with rfl | hlt₁
    · exact absurd rfl hΞ.ne'
    · exact absurd hlt₁ (not_lt.mpr hge₁)
  · rcases h₂ with rfl | hlt₂
    · exact absurd rfl hΞ.ne'
    · exact absurd hlt₂ (not_lt.mpr hge₂)

/-- Saturated-regime identity $P_2(\mathrm{out}) = 1$ for C-DFNOMA when $\phi_2$ meets or exceeds
either hop's interference-limited ceiling. -/
theorem outageFormulaC2_eq_one_of_ge {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ : ℝ}
    (h : α₂Star / α₁Star ≤ φ₂ ∨ β₂ / β₁ ≤ φ₂) :
    outageFormulaC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 φ₂ = 1 := by
  rw [outageFormulaC2_apply, ite_eq_right_iff.mpr]
  rintro ⟨h₁, h₂⟩
  rcases h with hge₁ | hge₂
  · exact absurd h₁ (not_lt.mpr hge₁)
  · exact absurd h₂ (not_lt.mpr hge₂)

/-! #### Private probability-space bridge lemmas -/

private lemma measure_sinrFrac_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σSq a b z : ℝ}
    (hX : HasLaw X (expMeasure σSq⁻¹) P) (ha : 0 < a) (hb : 0 ≤ b) :
    P {ω | sinrFrac a b (X ω) = z} = 0 := by
  have hae : ∀ᵐ ω ∂P, 0 < X ω :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX
  by_cases hz : z ≤ 0
  · have hnull : {ω | sinrFrac a b (X ω) = z} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hae] with ω hω
      exact ⟨fun h ↦ (ne_of_gt (lt_of_le_of_lt hz (sinrFrac_pos ha hb hω))) h, False.elim⟩
    rw [measure_congr hnull, measure_empty]
  · push Not at hz
    by_cases habz : a - b * z ≤ 0
    · have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb with rfl | hbp
        · linarith
        · exact hbp
      have hdiv_le : a / b ≤ z := (div_le_iff₀ hb_pos).mpr (by linarith)
      have hnull : {ω | sinrFrac a b (X ω) = z} =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hae] with ω hω
        exact ⟨fun h ↦ (ne_of_lt (lt_of_lt_of_le (sinrFrac_lt_div ha hb_pos hω.le) hdiv_le)) h,
          False.elim⟩
      rw [measure_congr hnull, measure_empty]
    · push Not at habz
      set c := z / (a - b * z)
      have hnull : {ω | sinrFrac a b (X ω) = z} =ᵐ[P] X ⁻¹' {c} := by
        filter_upwards [hae] with ω hω
        change (sinrFrac a b (X ω) = z) ↔ (X ω = c)
        constructor
        · intro heq
          apply le_antisymm
          · exact (sinrFrac_le_iff hb hω.le habz).mp heq.le
          · rw [← not_lt]
            intro hlt
            have hlt' : sinrFrac a b (X ω) < z := (sinrFrac_lt_iff hb hω.le habz).mpr hlt
            linarith
        · intro heq
          apply le_antisymm
          · exact (sinrFrac_le_iff hb hω.le habz).mpr heq.le
          · rw [← not_lt]
            intro hlt
            have hlt' : X ω < c := (sinrFrac_lt_iff hb hω.le habz).mp hlt
            linarith
      rw [measure_congr hnull,
        ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton c),
        hX.map_eq, measure_singleton]

private lemma prob_half_min_logb_sinrFrac_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} {σ₁Sq σ₂Sq a₁ b₁ a₂ b₂ rTarget : ℝ}
    (hindep : IndepFun X₁ X₂ P) (hX₁ : HasLaw X₁ (expMeasure σ₁Sq⁻¹) P)
    (hX₂ : HasLaw X₂ (expMeasure σ₂Sq⁻¹) P) (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq)
    (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂) (hr : 0 ≤ rTarget) :
    P.real {ω | (1 / 2) * min (Real.logb 2 (1 + sinrFrac a₁ b₁ (X₁ ω)))
      (Real.logb 2 (1 + sinrFrac a₂ b₂ (X₂ ω))) < rTarget} =
      if 0 < a₁ - b₁ * targetSinr rTarget ∧ 0 < a₂ - b₂ * targetSinr rTarget then
        1 - Real.exp (-targetSinr rTarget / ((a₁ - b₁ * targetSinr rTarget) * σ₁Sq) -
          targetSinr rTarget / ((a₂ - b₂ * targetSinr rTarget) * σ₂Sq))
      else
        1 := by
  set φ := targetSinr rTarget
  have hφ : 0 ≤ φ := targetSinr_nonneg hr
  have hae₁ : ∀ᵐ ω ∂P, 0 < X₁ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX₁
  have hae₂ : ∀ᵐ ω ∂P, 0 < X₂ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX₂
  have hev : {ω | (1 / 2) * min (Real.logb 2 (1 + sinrFrac a₁ b₁ (X₁ ω)))
      (Real.logb 2 (1 + sinrFrac a₂ b₂ (X₂ ω))) < rTarget} =ᵐ[P]
      {ω | min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) < φ} := by
    filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    exact half_min_logb_lt_iff
      (sinrFrac_nonneg ha₁.le hb₁ hω₁.le) (sinrFrac_nonneg ha₂.le hb₂ hω₂.le) hr
  rw [measureReal_congr hev]
  have hnull_eq :
      P {ω | min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) = φ} = 0 := by
    apply measure_mono_null (t := {ω | sinrFrac a₁ b₁ (X₁ ω) = φ} ∪ {ω | sinrFrac a₂ b₂ (X₂ ω) = φ})
    · intro ω hω
      change sinrFrac a₁ b₁ (X₁ ω) = φ ∨ sinrFrac a₂ b₂ (X₂ ω) = φ
      have hω' : min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) = φ := hω
      rcases min_cases (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (hmin ▸ hω')
      · exact Or.inr (hmin ▸ hω')
    · exact measure_union_null
        (measure_sinrFrac_eq_zero hX₁ ha₁ hb₁) (measure_sinrFrac_eq_zero hX₂ ha₂ hb₂)
  have hlt_le : {ω | min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) < φ} =ᵐ[P]
      {ω | min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≤ φ} := by
    have hae_ne : ∀ᵐ ω ∂P, min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≠ φ :=
      ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull_eq)
    filter_upwards [hae_ne] with ω hne
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩
  rw [measureReal_congr hlt_le]
  have hcompl : {ω | min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≤ φ} =
      {ω | φ < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))}ᶜ := by
    ext ω
    change (min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≤ φ) ↔
      ¬ (φ < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)))
    exact Iff.symm not_lt
  have hmeas :
      NullMeasurableSet {ω | φ < min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))} P := by
    have hm₁ : AEMeasurable (fun ω ↦ sinrFrac a₁ b₁ (X₁ ω)) P := by
      have : (fun ω ↦ sinrFrac a₁ b₁ (X₁ ω)) = fun ω ↦ (a₁ * X₁ ω) / (b₁ * X₁ ω + 1) := by
        ext ω; rw [sinrFrac_def]
      rw [this]
      exact (hX₁.aemeasurable.const_mul a₁).div ((hX₁.aemeasurable.const_mul b₁).add_const 1)
    have hm₂ : AEMeasurable (fun ω ↦ sinrFrac a₂ b₂ (X₂ ω)) P := by
      have : (fun ω ↦ sinrFrac a₂ b₂ (X₂ ω)) = fun ω ↦ (a₂ * X₂ ω) / (b₂ * X₂ ω + 1) := by
        ext ω; rw [sinrFrac_def]
      rw [this]
      exact (hX₂.aemeasurable.const_mul a₂).div ((hX₂.aemeasurable.const_mul b₂).add_const 1)
    exact nullMeasurableSet_lt aemeasurable_const (hm₁.min hm₂)
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  split_ifs with hcond
  · rw [tailProb_min_sinrFrac hindep hX₁ hX₂ hσ₁ hσ₂ hb₁ hb₂ hφ hcond.1 hcond.2]
  · have hge : (0 < b₁ ∧ a₁ / b₁ ≤ φ) ∨ (0 < b₂ ∧ a₂ / b₂ ≤ φ) := by
      rw [not_and_or, not_lt, not_lt] at hcond
      rcases hcond with h1 | h2
      · left
        have hb₁p : 0 < b₁ := by
          rcases eq_or_lt_of_le hb₁ with rfl | hbp
          · linarith
          · exact hbp
        exact ⟨hb₁p, (div_le_iff₀ hb₁p).mpr (by nlinarith)⟩
      · right
        have hb₂p : 0 < b₂ := by
          rcases eq_or_lt_of_le hb₂ with rfl | hbp
          · linarith
          · exact hbp
        exact ⟨hb₂p, (div_le_iff₀ hb₂p).mpr (by nlinarith)⟩
    rw [tailProb_min_sinrFrac_eq_zero_of_ge hX₁ hX₂ ha₁ ha₂ hge, sub_zero]

private lemma pos_sub_mul_iff_lt_div {a b φ : ℝ} (hb : 0 < b) :
    0 < a - b * φ ↔ φ < a / b := by
  rw [lt_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith

private lemma pos_sub_mul_mul_iff {a b Ξ φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΞ : 0 ≤ Ξ) :
    0 < a - b * Ξ * φ ↔ Ξ = 0 ∨ φ < a / (b * Ξ) := by
  rcases eq_or_lt_of_le hΞ with rfl | hΞp
  · simp [ha]
  · have hbΞ : 0 < b * Ξ := mul_pos hb hΞp
    rw [lt_div_iff₀ hbΞ]
    constructor
    · intro h; right; nlinarith
    · rintro (h0 | hlt)
      · exact absurd h0 hΞp.ne'
      · nlinarith

/-! #### Exact probability-space outage theorems -/

/-- Closed-form outage probability for near user $D_1$ in R-DFNOMA
(Eq. (28), `kara_draft.tex:698`). -/
theorem outageProbR1_eq_outageFormulaR1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) {rTarget₁ : ℝ} (hr : 0 ≤ rTarget₁) :
    outageProbR1 P proc p rTarget₁ =
      outageFormulaR1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1 (targetSinr rTarget₁) := by
  rw [outageProbR1_apply, outageFormulaR1_apply]
  have hrewrite :
      {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} =
      {ω | (1 / 2) * min (Real.logb 2 (1 + sinrFrac (g.ρS * p.α₁) (g.ρS * p.α₂) (proc.γSr ω)))
        (Real.logb 2 (1 + sinrFrac (g.ρR * p.β₁) (p.Ξ₁ * g.ρR * p.β₂) (proc.γR1 ω))) < rTarget₁} :=
    rfl
  rw [hrewrite, prob_half_min_logb_sinrFrac_lt proc.indep_γSr_γR1 proc.law_γSr proc.law_γR1
    g.σSqSr_pos g.σSqR1_pos (mul_pos g.hρS p.hα₁) (mul_nonneg g.hρS.le p.hα₂.le)
    (mul_pos g.hρR p.hβ₁) (mul_nonneg (mul_nonneg p.hΞ₁_nonneg g.hρR.le) p.hβ₂.le) hr]
  set φ₁ := targetSinr rTarget₁
  have hc₁ : 0 < g.ρS * p.α₁ - g.ρS * p.α₂ * φ₁ ↔ φ₁ < p.α₁ / p.α₂ := by
    have hfac : g.ρS * p.α₁ - g.ρS * p.α₂ * φ₁ = g.ρS * (p.α₁ - p.α₂ * φ₁) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρS, pos_sub_mul_iff_lt_div p.hα₂]
  have hc₂ :
      0 < g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁ ↔ p.Ξ₁ = 0 ∨ φ₁ < p.β₁ / (p.β₂ * p.Ξ₁) := by
    have hfac :
        g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁ = g.ρR * (p.β₁ - p.β₂ * p.Ξ₁ * φ₁) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρR, pos_sub_mul_mul_iff p.hβ₁ p.hβ₂ p.hΞ₁_nonneg]
  simp only [hc₁, hc₂]
  split_ifs with hcond
  · congr 2
    have hd₁ : (g.ρS * p.α₁ - g.ρS * p.α₂ * φ₁) * g.σSqSr =
        (p.α₁ - p.α₂ * φ₁) * g.ρS * g.σSqSr := by ring
    have hd₂ : (g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁) * g.σSqR1 =
        (p.β₁ - p.β₂ * p.Ξ₁ * φ₁) * g.ρR * g.σSqR1 := by ring
    rw [hd₁, hd₂]
  · rfl

/-- Closed-form outage probability for far user $D_2$ in R-DFNOMA
(Eq. (29), `kara_draft.tex:705`). -/
theorem outageProbR2_eq_outageFormulaR2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) {rTarget₂ : ℝ} (hr : 0 ≤ rTarget₂) :
    outageProbR2 P proc p rTarget₂ =
      outageFormulaR2 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR g.σSqSr g.σSqR2 (targetSinr rTarget₂) := by
  rw [outageProbR2_apply, outageFormulaR2_apply]
  have hrewrite :
      {ω | (1 / 2) * min (Real.logb 2 (1 + sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} =
      {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrFrac (g.ρS * p.α₂) (p.ΞR * g.ρS * p.α₁) (proc.γSr ω)))
        (Real.logb 2 (1 + sinrFrac (g.ρR * p.β₂) (g.ρR * p.β₁) (proc.γR2 ω))) < rTarget₂} :=
    rfl
  rw [hrewrite, prob_half_min_logb_sinrFrac_lt proc.indep_γSr_γR2 proc.law_γSr proc.law_γR2
    g.σSqSr_pos g.σSqR2_pos (mul_pos g.hρS p.hα₂)
    (mul_nonneg (mul_nonneg p.hΞR_nonneg g.hρS.le) p.hα₁.le)
    (mul_pos g.hρR p.hβ₂) (mul_nonneg g.hρR.le p.hβ₁.le) hr]
  set φ₂ := targetSinr rTarget₂
  have hc₁ :
      0 < g.ρS * p.α₂ - p.ΞR * g.ρS * p.α₁ * φ₂ ↔ p.ΞR = 0 ∨ φ₂ < p.α₂ / (p.α₁ * p.ΞR) := by
    have hfac :
        g.ρS * p.α₂ - p.ΞR * g.ρS * p.α₁ * φ₂ = g.ρS * (p.α₂ - p.α₁ * p.ΞR * φ₂) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρS, pos_sub_mul_mul_iff p.hα₂ p.hα₁ p.hΞR_nonneg]
  have hc₂ : 0 < g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂ ↔ φ₂ < p.β₂ / p.β₁ := by
    have hfac : g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂ = g.ρR * (p.β₂ - p.β₁ * φ₂) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρR, pos_sub_mul_iff_lt_div p.hβ₁]
  simp only [hc₁, hc₂]
  split_ifs with hcond
  · congr 2
    have hd₁ : (g.ρS * p.α₂ - p.ΞR * g.ρS * p.α₁ * φ₂) * g.σSqSr =
        (p.α₂ - p.α₁ * p.ΞR * φ₂) * g.ρS * g.σSqSr := by ring
    have hd₂ : (g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂) * g.σSqR2 =
        (p.β₂ - p.β₁ * φ₂) * g.ρR * g.σSqR2 := by ring
    rw [hd₁, hd₂]
  · rfl

/-- Closed-form outage probability for near user $D_1$ in C-DFNOMA. -/
theorem outageProbC1_eq_outageFormulaC1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : CDFPowerAllocation) {rTarget₁ : ℝ} (hr : 0 ≤ rTarget₁) :
    outageProbC1 P proc p rTarget₁ =
      outageFormulaC1 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ p.ΞR p.Ξ₁ g.σSqSr g.σSqR1
        (targetSinr rTarget₁) := by
  rw [outageProbC1_apply, outageFormulaC1_apply]
  have hβ₂ : 0 < p.β₂ := lt_trans p.hβ₁ p.hβ_ord
  have hrewrite :
      {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω))) < rTarget₁} =
      {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrFrac (g.ρS * p.α₁Star) (p.ΞR * g.ρS * p.α₂Star) (proc.γSr ω)))
        (Real.logb 2 (1 + sinrFrac (g.ρR * p.β₁) (p.Ξ₁ * g.ρR * p.β₂) (proc.γR1 ω))) < rTarget₁} :=
    rfl
  rw [hrewrite, prob_half_min_logb_sinrFrac_lt proc.indep_γSr_γR1 proc.law_γSr proc.law_γR1
    g.σSqSr_pos g.σSqR1_pos (mul_pos g.hρS p.hα₁Star)
    (mul_nonneg (mul_nonneg p.hΞR_nonneg g.hρS.le) p.hα₂Star.le)
    (mul_pos g.hρR p.hβ₁) (mul_nonneg (mul_nonneg p.hΞ₁_nonneg g.hρR.le) hβ₂.le) hr]
  set φ₁ := targetSinr rTarget₁
  have hc₁ :
      0 < g.ρS * p.α₁Star - p.ΞR * g.ρS * p.α₂Star * φ₁ ↔
        p.ΞR = 0 ∨ φ₁ < p.α₁Star / (p.α₂Star * p.ΞR) := by
    have hfac :
        g.ρS * p.α₁Star - p.ΞR * g.ρS * p.α₂Star * φ₁ =
          g.ρS * (p.α₁Star - p.α₂Star * p.ΞR * φ₁) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρS, pos_sub_mul_mul_iff p.hα₁Star p.hα₂Star p.hΞR_nonneg]
  have hc₂ :
      0 < g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁ ↔ p.Ξ₁ = 0 ∨ φ₁ < p.β₁ / (p.β₂ * p.Ξ₁) := by
    have hfac :
        g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁ = g.ρR * (p.β₁ - p.β₂ * p.Ξ₁ * φ₁) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρR, pos_sub_mul_mul_iff p.hβ₁ hβ₂ p.hΞ₁_nonneg]
  simp only [hc₁, hc₂]
  split_ifs with hcond
  · congr 2
    have hd₁ : (g.ρS * p.α₁Star - p.ΞR * g.ρS * p.α₂Star * φ₁) * g.σSqSr =
        (p.α₁Star - p.α₂Star * p.ΞR * φ₁) * g.ρS * g.σSqSr := by ring
    have hd₂ : (g.ρR * p.β₁ - p.Ξ₁ * g.ρR * p.β₂ * φ₁) * g.σSqR1 =
        (p.β₁ - p.β₂ * p.Ξ₁ * φ₁) * g.ρR * g.σSqR1 := by ring
    rw [hd₁, hd₂]
  · rfl

/-- Closed-form outage probability for far user $D_2$ in C-DFNOMA. -/
theorem outageProbC2_eq_outageFormulaC2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : CDFPowerAllocation) {rTarget₂ : ℝ} (hr : 0 ≤ rTarget₂) :
    outageProbC2 P proc p rTarget₂ =
      outageFormulaC2 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ g.σSqSr g.σSqR2
        (targetSinr rTarget₂) := by
  rw [outageProbC2_apply, outageFormulaC2_apply]
  have hβ₂ : 0 < p.β₂ := lt_trans p.hβ₁ p.hβ_ord
  have hrewrite :
      {ω | (1 / 2) * min (Real.logb 2 (1 + sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω)))
        (Real.logb 2 (1 + sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω))) < rTarget₂} =
      {ω | (1 / 2) * min
        (Real.logb 2 (1 + sinrFrac (g.ρS * p.α₂Star) (g.ρS * p.α₁Star) (proc.γSr ω)))
        (Real.logb 2 (1 + sinrFrac (g.ρR * p.β₂) (g.ρR * p.β₁) (proc.γR2 ω))) < rTarget₂} :=
    rfl
  rw [hrewrite, prob_half_min_logb_sinrFrac_lt proc.indep_γSr_γR2 proc.law_γSr proc.law_γR2
    g.σSqSr_pos g.σSqR2_pos (mul_pos g.hρS p.hα₂Star) (mul_nonneg g.hρS.le p.hα₁Star.le)
    (mul_pos g.hρR hβ₂) (mul_nonneg g.hρR.le p.hβ₁.le) hr]
  set φ₂ := targetSinr rTarget₂
  have hc₁ : 0 < g.ρS * p.α₂Star - g.ρS * p.α₁Star * φ₂ ↔ φ₂ < p.α₂Star / p.α₁Star := by
    have hfac :
        g.ρS * p.α₂Star - g.ρS * p.α₁Star * φ₂ = g.ρS * (p.α₂Star - p.α₁Star * φ₂) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρS, pos_sub_mul_iff_lt_div p.hα₁Star]
  have hc₂ : 0 < g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂ ↔ φ₂ < p.β₂ / p.β₁ := by
    have hfac : g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂ = g.ρR * (p.β₂ - p.β₁ * φ₂) := by ring
    rw [hfac, mul_pos_iff_of_pos_left g.hρR, pos_sub_mul_iff_lt_div p.hβ₁]
  simp only [hc₁, hc₂]
  split_ifs with hcond
  · congr 2
    have hd₁ : (g.ρS * p.α₂Star - g.ρS * p.α₁Star * φ₂) * g.σSqSr =
        (p.α₂Star - p.α₁Star * φ₂) * g.ρS * g.σSqSr := by ring
    have hd₂ : (g.ρR * p.β₂ - g.ρR * p.β₁ * φ₂) * g.σSqR2 =
        (p.β₂ - p.β₁ * φ₂) * g.ρR * g.σSqR2 := by ring
    rw [hd₁, hd₂]
  · rfl

/-! ### 3. Qualitative analytic properties (Section IV.A) -/

private lemma denom_pos_of_lt_div {a b φ : ℝ} (hb : 0 < b) (h : φ < a / b) :
    0 < a - b * φ := by
  have hlt : φ * b < a := (lt_div_iff₀ hb).mp h
  nlinarith

private lemma denom_pos_of_zero_or_lt_div {a b Ξ φ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΞ : 0 ≤ Ξ) (h : Ξ = 0 ∨ φ < a / (b * Ξ)) :
    0 < a - b * Ξ * φ := by
  rcases eq_or_lt_of_le hΞ with rfl | hΞp
  · simp [ha]
  · rcases h with rfl | hlt
    · exact absurd rfl hΞp.ne'
    · have hlt' : φ * (b * Ξ) < a := (lt_div_iff₀ (mul_pos hb hΞp)).mp hlt
      nlinarith

/-- Upper bound `outageFormulaR1 ≤ 1`. -/
theorem outageFormulaR1_le_one (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ ≤ 1 := by
  rw [outageFormulaR1_apply]
  split_ifs
  · linarith [Real.exp_pos (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))]
  · exact le_rfl

/-- Lower bound `0 ≤ outageFormulaR1` under physical positivity assumptions. -/
theorem outageFormulaR1_nonneg {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞ₁ : 0 ≤ Ξ₁) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) (hφ₁ : 0 ≤ φ₁) :
    0 ≤ outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ := by
  rw [outageFormulaR1_apply]
  split_ifs with hcond
  · have hd₁ : 0 < (α₁ - α₂ * φ₁) * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_lt_div hα₂ hcond.1) hρS) hσSr
    have hd₂ : 0 < (β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1 :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hβ₁ hβ₂ hΞ₁ hcond.2) hρR) hσR1
    have hexp :
        -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) ≤ 0 := by
      have ht₁ : 0 ≤ φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) := div_nonneg hφ₁ hd₁.le
      have ht₂ : 0 ≤ φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := div_nonneg hφ₁ hd₂.le
      linarith [neg_div ((α₁ - α₂ * φ₁) * ρS * σSqSr) φ₁]
    linarith [Real.exp_le_one_iff.mpr hexp]
  · exact zero_le_one

/-- Strict positivity `0 < outageFormulaR1` for strictly positive threshold `0 < φ₁`. -/
theorem outageFormulaR1_pos {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞ₁ : 0 ≤ Ξ₁) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) (hφ₁ : 0 < φ₁) :
    0 < outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ := by
  rw [outageFormulaR1_apply]
  split_ifs with hcond
  · have hd₁ : 0 < (α₁ - α₂ * φ₁) * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_lt_div hα₂ hcond.1) hρS) hσSr
    have hd₂ : 0 < (β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1 :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hβ₁ hβ₂ hΞ₁ hcond.2) hρR) hσR1
    have hexp :
        -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) < 0 := by
      have ht₁ : 0 < φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) := div_pos hφ₁ hd₁
      have ht₂ : 0 < φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := div_pos hφ₁ hd₂
      linarith [neg_div ((α₁ - α₂ * φ₁) * ρS * σSqSr) φ₁]
    linarith [Real.exp_lt_one_iff.mpr hexp]
  · exact zero_lt_one

/-- Strict upper bound `outageFormulaR1 < 1` in the unsaturated regime. -/
theorem outageFormulaR1_lt_one {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h₁ : φ₁ < α₁ / α₂) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ < 1 := by
  rw [outageFormulaR1_of_lt h₁ h₂]
  linarith [Real.exp_pos (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
    φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))]

/-- Upper bound `outageFormulaR2 ≤ 1`. -/
theorem outageFormulaR2_le_one (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ ≤ 1 := by
  rw [outageFormulaR2_apply]
  split_ifs
  · linarith [Real.exp_pos (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
      φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))]
  · exact le_rfl

/-- Lower bound `0 ≤ outageFormulaR2` under physical positivity assumptions. -/
theorem outageFormulaR2_nonneg {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hΞR : 0 ≤ ΞR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) (hφ₂ : 0 ≤ φ₂) :
    0 ≤ outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ := by
  rw [outageFormulaR2_apply]
  split_ifs with hcond
  · have hd₁ : 0 < (α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hα₂ hα₁ hΞR hcond.1) hρS) hσSr
    have hd₂ : 0 < (β₂ - β₁ * φ₂) * ρR * σSqR2 :=
      mul_pos (mul_pos (denom_pos_of_lt_div hβ₁ hcond.2) hρR) hσR2
    have hexp :
        -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) ≤ 0 := by
      have ht₁ : 0 ≤ φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) := div_nonneg hφ₂ hd₁.le
      have ht₂ : 0 ≤ φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := div_nonneg hφ₂ hd₂.le
      linarith [neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) φ₂]
    linarith [Real.exp_le_one_iff.mpr hexp]
  · exact zero_le_one

/-- Strict positivity `0 < outageFormulaR2` for strictly positive threshold `0 < φ₂`. -/
theorem outageFormulaR2_pos {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hΞR : 0 ≤ ΞR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) (hφ₂ : 0 < φ₂) :
    0 < outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ := by
  rw [outageFormulaR2_apply]
  split_ifs with hcond
  · have hd₁ : 0 < (α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hα₂ hα₁ hΞR hcond.1) hρS) hσSr
    have hd₂ : 0 < (β₂ - β₁ * φ₂) * ρR * σSqR2 :=
      mul_pos (mul_pos (denom_pos_of_lt_div hβ₁ hcond.2) hρR) hσR2
    have hexp :
        -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) < 0 := by
      have ht₁ : 0 < φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) := div_pos hφ₂ hd₁
      have ht₂ : 0 < φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := div_pos hφ₂ hd₂
      linarith [neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) φ₂]
    linarith [Real.exp_lt_one_iff.mpr hexp]
  · exact zero_lt_one

/-- Strict upper bound `outageFormulaR2 < 1` in the unsaturated regime. -/
theorem outageFormulaR2_lt_one {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) (h₂ : φ₂ < β₂ / β₁) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ < 1 := by
  rw [outageFormulaR2_of_lt h₁ h₂]
  linarith [Real.exp_pos (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
    φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))]

/-- Increasing source transmit SNR $\rho_s$ strictly decreases $D_1$'s R-DFNOMA outage
probability in the unsaturated regime (`kara_draft.tex:825`). -/
theorem outageFormulaR1_anti_ρS {ρS₁ ρS₂ ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (hρS₁ : 0 < ρS₁) (hρS : ρS₁ < ρS₂) (hα₂ : 0 < α₂)
    (hσSr : 0 < σSqSr) (hφ₁ : 0 < φ₁)
    (h₁ : φ₁ < α₁ / α₂) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    outageFormulaR1 ρS₂ ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ <
      outageFormulaR1 ρS₁ ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ := by
  rw [outageFormulaR1_of_lt h₁ h₂, outageFormulaR1_of_lt h₁ h₂]
  have hd : 0 < α₁ - α₂ * φ₁ := denom_pos_of_lt_div hα₂ h₁
  have hden₁ : 0 < (α₁ - α₂ * φ₁) * ρS₁ * σSqSr := mul_pos (mul_pos hd hρS₁) hσSr
  have hden_lt : (α₁ - α₂ * φ₁) * ρS₁ * σSqSr < (α₁ - α₂ * φ₁) * ρS₂ * σSqSr := by
    nlinarith
  have hdiv :
      φ₁ / ((α₁ - α₂ * φ₁) * ρS₂ * σSqSr) < φ₁ / ((α₁ - α₂ * φ₁) * ρS₁ * σSqSr) :=
    div_lt_div_of_pos_left hφ₁ hden₁ hden_lt
  have hexp_lt :
      -φ₁ / ((α₁ - α₂ * φ₁) * ρS₁ * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) <
        -φ₁ / ((α₁ - α₂ * φ₁) * ρS₂ * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := by
    linarith [neg_div ((α₁ - α₂ * φ₁) * ρS₁ * σSqSr) φ₁,
      neg_div ((α₁ - α₂ * φ₁) * ρS₂ * σSqSr) φ₁]
  linarith [Real.exp_lt_exp.mpr hexp_lt]

/-- Increasing relay transmit SNR $\rho_r$ strictly decreases $D_1$'s R-DFNOMA outage
probability in the unsaturated regime (`kara_draft.tex:825`). -/
theorem outageFormulaR1_anti_ρR {ρS ρR₁ ρR₂ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (hρR₁ : 0 < ρR₁) (hρR : ρR₁ < ρR₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 ≤ Ξ₁)
    (hσR1 : 0 < σSqR1) (hφ₁ : 0 < φ₁)
    (h₁ : φ₁ < α₁ / α₂) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    outageFormulaR1 ρS ρR₂ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ <
      outageFormulaR1 ρS ρR₁ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ := by
  rw [outageFormulaR1_of_lt h₁ h₂, outageFormulaR1_of_lt h₁ h₂]
  have hd : 0 < β₁ - β₂ * Ξ₁ * φ₁ := denom_pos_of_zero_or_lt_div hβ₁ hβ₂ hΞ₁ h₂
  have hden₁ : 0 < (β₁ - β₂ * Ξ₁ * φ₁) * ρR₁ * σSqR1 := mul_pos (mul_pos hd hρR₁) hσR1
  have hden_lt : (β₁ - β₂ * Ξ₁ * φ₁) * ρR₁ * σSqR1 < (β₁ - β₂ * Ξ₁ * φ₁) * ρR₂ * σSqR1 := by
    nlinarith
  have hdiv :
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR₂ * σSqR1) < φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR₁ * σSqR1) :=
    div_lt_div_of_pos_left hφ₁ hden₁ hden_lt
  have hexp_lt :
      -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR₁ * σSqR1) <
        -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR₂ * σSqR1) := by
    linarith
  linarith [Real.exp_lt_exp.mpr hexp_lt]

/-- Increasing source transmit SNR $\rho_s$ strictly decreases $D_2$'s R-DFNOMA outage
probability in the unsaturated regime (`kara_draft.tex:825`). -/
theorem outageFormulaR2_anti_ρS {ρS₁ ρS₂ ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (hρS₁ : 0 < ρS₁) (hρS : ρS₁ < ρS₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΞR : 0 ≤ ΞR)
    (hσSr : 0 < σSqSr) (hφ₂ : 0 < φ₂)
    (h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) (h₂ : φ₂ < β₂ / β₁) :
    outageFormulaR2 ρS₂ ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ <
      outageFormulaR2 ρS₁ ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ := by
  rw [outageFormulaR2_of_lt h₁ h₂, outageFormulaR2_of_lt h₁ h₂]
  have hd : 0 < α₂ - α₁ * ΞR * φ₂ := denom_pos_of_zero_or_lt_div hα₂ hα₁ hΞR h₁
  have hden₁ : 0 < (α₂ - α₁ * ΞR * φ₂) * ρS₁ * σSqSr := mul_pos (mul_pos hd hρS₁) hσSr
  have hden_lt : (α₂ - α₁ * ΞR * φ₂) * ρS₁ * σSqSr < (α₂ - α₁ * ΞR * φ₂) * ρS₂ * σSqSr := by
    nlinarith
  have hdiv :
      φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS₂ * σSqSr) < φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS₁ * σSqSr) :=
    div_lt_div_of_pos_left hφ₂ hden₁ hden_lt
  have hexp_lt :
      -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS₁ * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) <
        -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS₂ * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := by
    linarith [neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS₁ * σSqSr) φ₂,
      neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS₂ * σSqSr) φ₂]
  linarith [Real.exp_lt_exp.mpr hexp_lt]

/-- Increasing relay transmit SNR $\rho_r$ strictly decreases $D_2$'s R-DFNOMA outage
probability in the unsaturated regime (`kara_draft.tex:825`). -/
theorem outageFormulaR2_anti_ρR {ρS ρR₁ ρR₂ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (hρR₁ : 0 < ρR₁) (hρR : ρR₁ < ρR₂) (hβ₁ : 0 < β₁)
    (hσR2 : 0 < σSqR2) (hφ₂ : 0 < φ₂)
    (h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) (h₂ : φ₂ < β₂ / β₁) :
    outageFormulaR2 ρS ρR₂ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ <
      outageFormulaR2 ρS ρR₁ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ := by
  rw [outageFormulaR2_of_lt h₁ h₂, outageFormulaR2_of_lt h₁ h₂]
  have hd : 0 < β₂ - β₁ * φ₂ := denom_pos_of_lt_div hβ₁ h₂
  have hden₁ : 0 < (β₂ - β₁ * φ₂) * ρR₁ * σSqR2 := mul_pos (mul_pos hd hρR₁) hσR2
  have hden_lt : (β₂ - β₁ * φ₂) * ρR₁ * σSqR2 < (β₂ - β₁ * φ₂) * ρR₂ * σSqR2 := by
    nlinarith
  have hdiv :
      φ₂ / ((β₂ - β₁ * φ₂) * ρR₂ * σSqR2) < φ₂ / ((β₂ - β₁ * φ₂) * ρR₁ * σSqR2) :=
    div_lt_div_of_pos_left hφ₂ hden₁ hden_lt
  have hexp_lt :
      -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR₁ * σSqR2) <
        -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR₂ * σSqR2) := by
    linarith
  linarith [Real.exp_lt_exp.mpr hexp_lt]

/-- Higher target SINR threshold $\phi_1 \le \phi_1'$ (stricter QoS requirement) increases $D_1$'s
outage probability (`kara_draft.tex:825, 837`). -/
theorem outageFormulaR1_mono_φ {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ φ₁' : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞ₁ : 0 ≤ Ξ₁) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₁') :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ ≤
      outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁' := by
  by_cases hcond' : φ₁' < α₁ / α₂ ∧ (Ξ₁ = 0 ∨ φ₁' < β₁ / (β₂ * Ξ₁))
  · have h₁ : φ₁ < α₁ / α₂ := lt_of_le_of_lt hφ hcond'.1
    have h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁) :=
      hcond'.2.imp id fun hlt' ↦ lt_of_le_of_lt hφ hlt'
    rw [outageFormulaR1_of_lt h₁ h₂, outageFormulaR1_of_lt hcond'.1 hcond'.2]
    have hd₁' : 0 < (α₁ - α₂ * φ₁') * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_lt_div hα₂ hcond'.1) hρS) hσSr
    have hd₁_le : (α₁ - α₂ * φ₁') * ρS * σSqSr ≤ (α₁ - α₂ * φ₁) * ρS * σSqSr := by
      have : α₁ - α₂ * φ₁' ≤ α₁ - α₂ * φ₁ := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hρS.le) hσSr.le
    have hd₂' : 0 < (β₁ - β₂ * Ξ₁ * φ₁') * ρR * σSqR1 :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hβ₁ hβ₂ hΞ₁ hcond'.2) hρR) hσR1
    have hd₂_le : (β₁ - β₂ * Ξ₁ * φ₁') * ρR * σSqR1 ≤ (β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1 := by
      have hsub : β₁ - β₂ * Ξ₁ * φ₁' ≤ β₁ - β₂ * Ξ₁ * φ₁ := by
        have hmul : β₂ * Ξ₁ * φ₁ ≤ β₂ * Ξ₁ * φ₁' :=
          mul_le_mul_of_nonneg_left hφ (mul_nonneg hβ₂.le hΞ₁)
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hρR.le) hσR1.le
    have hdiv₁ :
        φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) ≤ φ₁' / ((α₁ - α₂ * φ₁') * ρS * σSqSr) :=
      div_le_div₀ (le_trans hφ₁ hφ) hφ hd₁' hd₁_le
    have hdiv₂ :
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) ≤ φ₁' / ((β₁ - β₂ * Ξ₁ * φ₁') * ρR * σSqR1) :=
      div_le_div₀ (le_trans hφ₁ hφ) hφ hd₂' hd₂_le
    have hexp_le :
        -φ₁' / ((α₁ - α₂ * φ₁') * ρS * σSqSr) - φ₁' / ((β₁ - β₂ * Ξ₁ * φ₁') * ρR * σSqR1) ≤
          -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := by
      linarith [neg_div ((α₁ - α₂ * φ₁) * ρS * σSqSr) φ₁,
        neg_div ((α₁ - α₂ * φ₁') * ρS * σSqSr) φ₁']
    linarith [Real.exp_le_exp.mpr hexp_le]
  · have hrhs : outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁' = 1 := by
      rw [outageFormulaR1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
    rw [hrhs]
    exact outageFormulaR1_le_one ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁

/-- Higher target SINR threshold $\phi_2 \le \phi_2'$ (stricter QoS requirement) increases $D_2$'s
outage probability (`kara_draft.tex:825, 837`). -/
theorem outageFormulaR2_mono_φ {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ φ₂' : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hΞR : 0 ≤ ΞR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) (hφ₂ : 0 ≤ φ₂) (hφ : φ₂ ≤ φ₂') :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ ≤
      outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂' := by
  by_cases hcond' : (ΞR = 0 ∨ φ₂' < α₂ / (α₁ * ΞR)) ∧ φ₂' < β₂ / β₁
  · have h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR) :=
      hcond'.1.imp id fun hlt' ↦ lt_of_le_of_lt hφ hlt'
    have h₂ : φ₂ < β₂ / β₁ := lt_of_le_of_lt hφ hcond'.2
    rw [outageFormulaR2_of_lt h₁ h₂, outageFormulaR2_of_lt hcond'.1 hcond'.2]
    have hd₁' : 0 < (α₂ - α₁ * ΞR * φ₂') * ρS * σSqSr :=
      mul_pos (mul_pos (denom_pos_of_zero_or_lt_div hα₂ hα₁ hΞR hcond'.1) hρS) hσSr
    have hd₁_le : (α₂ - α₁ * ΞR * φ₂') * ρS * σSqSr ≤ (α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr := by
      have hsub : α₂ - α₁ * ΞR * φ₂' ≤ α₂ - α₁ * ΞR * φ₂ := by
        have hmul : α₁ * ΞR * φ₂ ≤ α₁ * ΞR * φ₂' :=
          mul_le_mul_of_nonneg_left hφ (mul_nonneg hα₁.le hΞR)
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hρS.le) hσSr.le
    have hd₂' : 0 < (β₂ - β₁ * φ₂') * ρR * σSqR2 :=
      mul_pos (mul_pos (denom_pos_of_lt_div hβ₁ hcond'.2) hρR) hσR2
    have hd₂_le : (β₂ - β₁ * φ₂') * ρR * σSqR2 ≤ (β₂ - β₁ * φ₂) * ρR * σSqR2 := by
      have : β₂ - β₁ * φ₂' ≤ β₂ - β₁ * φ₂ := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hρR.le) hσR2.le
    have hdiv₁ :
        φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) ≤ φ₂' / ((α₂ - α₁ * ΞR * φ₂') * ρS * σSqSr) :=
      div_le_div₀ (le_trans hφ₂ hφ) hφ hd₁' hd₁_le
    have hdiv₂ :
        φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) ≤ φ₂' / ((β₂ - β₁ * φ₂') * ρR * σSqR2) :=
      div_le_div₀ (le_trans hφ₂ hφ) hφ hd₂' hd₂_le
    have hexp_le :
        -φ₂' / ((α₂ - α₁ * ΞR * φ₂') * ρS * σSqSr) - φ₂' / ((β₂ - β₁ * φ₂') * ρR * σSqR2) ≤
          -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := by
      linarith [neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) φ₂,
        neg_div ((α₂ - α₁ * ΞR * φ₂') * ρS * σSqSr) φ₂']
    linarith [Real.exp_le_exp.mpr hexp_le]
  · have hrhs : outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂' = 1 := by
      rw [outageFormulaR2_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
    rw [hrhs]
    exact outageFormulaR2_le_one ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂

/-- Higher target rate $\acute{R}_1 \le \acute{R}_1'$ increases $D_1$'s outage probability. -/
theorem outageFormulaR1_mono_rTarget {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 rTarget₁ rTarget₁' : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞ₁ : 0 ≤ Ξ₁) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1)
    (hr₁ : 0 ≤ rTarget₁) (hr : rTarget₁ ≤ rTarget₁') :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 (targetSinr rTarget₁) ≤
      outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 (targetSinr rTarget₁') :=
  outageFormulaR1_mono_φ hρS hρR hα₂ hβ₁ hβ₂ hΞ₁ hσSr hσR1
    (targetSinr_nonneg hr₁) (targetSinr_mono hr)

/-- Higher target rate $\acute{R}_2 \le \acute{R}_2'$ increases $D_2$'s outage probability. -/
theorem outageFormulaR2_mono_rTarget {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 rTarget₂ rTarget₂' : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hΞR : 0 ≤ ΞR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2)
    (hr₂ : 0 ≤ rTarget₂) (hr : rTarget₂ ≤ rTarget₂') :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 (targetSinr rTarget₂) ≤
      outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 (targetSinr rTarget₂') :=
  outageFormulaR2_mono_φ hρS hρR hα₁ hα₂ hβ₁ hΞR hσSr hσR2
    (targetSinr_nonneg hr₂) (targetSinr_mono hr)

/-- Increasing the imperfect SIC factor $\Xi_1 \le \Xi_1'$ at $D_1$ increases $D_1$'s outage
probability (`kara_draft.tex:825, 837`). -/
theorem outageFormulaR1_mono_Ξ₁ {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ Ξ₁' σSqSr σSqR1 φ₁ : ℝ}
    (hρR : 0 < ρR) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞ₁ : 0 ≤ Ξ₁) (hΞ : Ξ₁ ≤ Ξ₁') (hσR1 : 0 < σSqR1) (hφ₁ : 0 ≤ φ₁) :
    outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ ≤
      outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁' σSqSr σSqR1 φ₁ := by
  by_cases hcond' : φ₁ < α₁ / α₂ ∧ (Ξ₁' = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁'))
  · have hpos' : 0 < β₁ - β₂ * Ξ₁' * φ₁ :=
      denom_pos_of_zero_or_lt_div hβ₁ hβ₂ (le_trans hΞ₁ hΞ) hcond'.2
    have hsub_le : β₁ - β₂ * Ξ₁' * φ₁ ≤ β₁ - β₂ * Ξ₁ * φ₁ := by
      have hmul : β₂ * Ξ₁ * φ₁ ≤ β₂ * Ξ₁' * φ₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ hβ₂.le) hφ₁
      linarith
    have hcond₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁) :=
      (pos_sub_mul_mul_iff hβ₁ hβ₂ hΞ₁).mp (lt_of_lt_of_le hpos' hsub_le)
    rw [outageFormulaR1_of_lt hcond'.1 hcond₂, outageFormulaR1_of_lt hcond'.1 hcond'.2]
    have hd₂' : 0 < (β₁ - β₂ * Ξ₁' * φ₁) * ρR * σSqR1 := mul_pos (mul_pos hpos' hρR) hσR1
    have hd₂_le : (β₁ - β₂ * Ξ₁' * φ₁) * ρR * σSqR1 ≤ (β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub_le hρR.le) hσR1.le
    have hdiv₂ :
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) ≤ φ₁ / ((β₁ - β₂ * Ξ₁' * φ₁) * ρR * σSqR1) :=
      div_le_div_of_nonneg_left hφ₁ hd₂' hd₂_le
    have hexp_le :
        -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁' * φ₁) * ρR * σSqR1) ≤
          -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := by
      linarith
    linarith [Real.exp_le_exp.mpr hexp_le]
  · have hrhs : outageFormulaR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁' σSqSr σSqR1 φ₁ = 1 := by
      rw [outageFormulaR1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
    rw [hrhs]
    exact outageFormulaR1_le_one ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁

/-- Increasing the imperfect SIC factor $\Xi_r \le \Xi_r'$ at relay $R$ increases $D_2$'s outage
probability (`kara_draft.tex:825, 837`). -/
theorem outageFormulaR2_mono_ΞR {ρS ρR α₁ α₂ β₁ β₂ ΞR ΞR' σSqSr σSqR2 φ₂ : ℝ}
    (hρS : 0 < ρS) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hΞR : 0 ≤ ΞR) (hΞ : ΞR ≤ ΞR') (hσSr : 0 < σSqSr) (hφ₂ : 0 ≤ φ₂) :
    outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ ≤
      outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR' σSqSr σSqR2 φ₂ := by
  by_cases hcond' : (ΞR' = 0 ∨ φ₂ < α₂ / (α₁ * ΞR')) ∧ φ₂ < β₂ / β₁
  · have hpos' : 0 < α₂ - α₁ * ΞR' * φ₂ :=
      denom_pos_of_zero_or_lt_div hα₂ hα₁ (le_trans hΞR hΞ) hcond'.1
    have hsub_le : α₂ - α₁ * ΞR' * φ₂ ≤ α₂ - α₁ * ΞR * φ₂ := by
      have hmul : α₁ * ΞR * φ₂ ≤ α₁ * ΞR' * φ₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ hα₁.le) hφ₂
      linarith
    have hcond₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR) :=
      (pos_sub_mul_mul_iff hα₂ hα₁ hΞR).mp (lt_of_lt_of_le hpos' hsub_le)
    rw [outageFormulaR2_of_lt hcond₁ hcond'.2, outageFormulaR2_of_lt hcond'.1 hcond'.2]
    have hd₁' : 0 < (α₂ - α₁ * ΞR' * φ₂) * ρS * σSqSr := mul_pos (mul_pos hpos' hρS) hσSr
    have hd₁_le : (α₂ - α₁ * ΞR' * φ₂) * ρS * σSqSr ≤ (α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub_le hρS.le) hσSr.le
    have hdiv₁ :
        φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) ≤ φ₂ / ((α₂ - α₁ * ΞR' * φ₂) * ρS * σSqSr) :=
      div_le_div_of_nonneg_left hφ₂ hd₁' hd₁_le
    have hexp_le :
        -φ₂ / ((α₂ - α₁ * ΞR' * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) ≤
          -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := by
      linarith [neg_div ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) φ₂,
        neg_div ((α₂ - α₁ * ΞR' * φ₂) * ρS * σSqSr) φ₂]
    linarith [Real.exp_le_exp.mpr hexp_le]
  · have hrhs : outageFormulaR2 ρS ρR α₁ α₂ β₁ β₂ ΞR' σSqSr σSqR2 φ₂ = 1 := by
      rw [outageFormulaR2_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
    rw [hrhs]
    exact outageFormulaR2_le_one ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂

/-- In the unsaturated regime, $D_1$'s R-DFNOMA outage probability vanishes as $\rho_s = \rho_r =
\rho \to \infty$ (contrasting with the saturated outage floor $1$ in
`outageFormulaR1_eq_one_of_ge`). -/
theorem tendsto_outageFormulaR1_atTop {α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (h₁ : φ₁ < α₁ / α₂) (h₂ : Ξ₁ = 0 ∨ φ₁ < β₁ / (β₂ * Ξ₁)) :
    Tendsto (fun ρ ↦ outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁) atTop (𝓝 0) := by
  have heq :
      (fun ρ ↦ outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁) =
        fun ρ ↦ 1 - Real.exp ((-φ₁ / ((α₁ - α₂ * φ₁) * σSqSr) -
          φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * σSqR1)) * ρ⁻¹) := by
    ext ρ
    rw [outageFormulaR1_of_lt h₁ h₂]
    congr 2
    have hfac₁ : (α₁ - α₂ * φ₁) * ρ * σSqSr = ((α₁ - α₂ * φ₁) * σSqSr) * ρ := by ring
    have hfac₂ : (β₁ - β₂ * Ξ₁ * φ₁) * ρ * σSqR1 = ((β₁ - β₂ * Ξ₁ * φ₁) * σSqR1) * ρ := by ring
    rw [hfac₁, hfac₂]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  have hlim0 :
      Tendsto (fun ρ ↦ (-φ₁ / ((α₁ - α₂ * φ₁) * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * σSqR1)) * ρ⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul
      (-φ₁ / ((α₁ - α₂ * φ₁) * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * σSqR1))
  have hlim1 :
      Tendsto (fun ρ ↦ (1 : ℝ) - Real.exp ((-φ₁ / ((α₁ - α₂ * φ₁) * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * σSqR1)) * ρ⁻¹)) atTop (𝓝 (1 - Real.exp 0)) :=
    tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hlim0)
  simpa using hlim1

/-- In the unsaturated regime, $D_2$'s R-DFNOMA outage probability vanishes as $\rho_s = \rho_r =
\rho \to \infty$ (contrasting with the saturated outage floor $1$ in
`outageFormulaR2_eq_one_of_ge`). -/
theorem tendsto_outageFormulaR2_atTop {α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (h₁ : ΞR = 0 ∨ φ₂ < α₂ / (α₁ * ΞR)) (h₂ : φ₂ < β₂ / β₁) :
    Tendsto (fun ρ ↦ outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂) atTop (𝓝 0) := by
  have heq :
      (fun ρ ↦ outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂) =
        fun ρ ↦ 1 - Real.exp ((-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * σSqSr) -
          φ₂ / ((β₂ - β₁ * φ₂) * σSqR2)) * ρ⁻¹) := by
    ext ρ
    rw [outageFormulaR2_of_lt h₁ h₂]
    congr 2
    have hfac₁ : (α₂ - α₁ * ΞR * φ₂) * ρ * σSqSr = ((α₂ - α₁ * ΞR * φ₂) * σSqSr) * ρ := by ring
    have hfac₂ : (β₂ - β₁ * φ₂) * ρ * σSqR2 = ((β₂ - β₁ * φ₂) * σSqR2) * ρ := by ring
    rw [hfac₁, hfac₂]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  have hlim0 :
      Tendsto (fun ρ ↦ (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * σSqR2)) * ρ⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul
      (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * σSqR2))
  have hlim1 :
      Tendsto (fun ρ ↦ (1 : ℝ) - Real.exp ((-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * σSqR2)) * ρ⁻¹)) atTop (𝓝 (1 - Real.exp 0)) :=
    tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hlim0)
  simpa using hlim1

end Papers.arxiv_2004_12353

end
