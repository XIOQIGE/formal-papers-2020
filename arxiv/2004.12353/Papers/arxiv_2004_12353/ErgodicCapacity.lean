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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2004_12353.SystemModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Ergodic Capacity Analysis for Reversed and Conventional DF-NOMA

This module formalizes Section III.A of Ferdi Kara and Hakan Kaya, *Improved User Fairness in
Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect SIC*
(`arXiv:2004.12353v1`), covering:

1. **Achievable Shannon rates**: two-slot decode-and-forward bottleneck rates
   $R_i = \frac{1}{2} \min\{\log_2(1 + \mathrm{SINR}_i^{(s,r)}),\,
   \log_2(1 + \mathrm{SINR}_i^{(r,i)})\} = \frac{1}{2} \log_2(1 + \min\{\dots\})$
   for near user $D_1$ and far user $D_2$.
2. **High-SNR interference ceilings and asymptotic limits**: exact high-SNR SINR ceilings
   $\eta_1, \eta_2$, pointwise convergence as $\rho_s, \rho_r \to \infty$, strict finite-SNR
   upper bounds $C_i < \frac{1}{2}\log_2(1 + \eta_i)$, and dominated-convergence limits
   $\lim_{\rho_s, \rho_r \to \infty} C_i = \frac{1}{2}\log_2(1 + \eta_i)$ for both R-DFNOMA
   and C-DFNOMA.
3. **Exact single-integral representations of ergodic capacity**: layer-cake and exponential
   change-of-variables representation
   $\mathbb{E}[\log(1 + Z)] = \int_0^\infty \frac{\mathbb{P}(Z > z)}{1 + z}\,dz$
   yielding exact closed-form single-integral formulas for $C_1$ and $C_2$ over the active
   positive-tail domain $(0, \eta_i)$ (handling both imperfect SIC $\Xi_k > 0$ and perfect SIC
   $\Xi_k = 0$), together with strict positivity, SNR monotonicity, and imperfect-SIC
   antitonicity.

## Main declarations

* `Papers.arxiv_2004_12353.achievableRate`, `Papers.arxiv_2004_12353.achievableRate1`,
  `Papers.arxiv_2004_12353.achievableRate2`: instantaneous two-hop achievable Shannon rates.
* `Papers.arxiv_2004_12353.etaR1`, `Papers.arxiv_2004_12353.etaR2`,
  `Papers.arxiv_2004_12353.etaC1`, `Papers.arxiv_2004_12353.etaC2`: high-SNR SINR ceilings
  for R-DFNOMA and C-DFNOMA.
* `Papers.arxiv_2004_12353.ergodicCapacityR1`, `Papers.arxiv_2004_12353.ergodicCapacityR2`,
  `Papers.arxiv_2004_12353.ergodicCapacityC1`, `Papers.arxiv_2004_12353.ergodicCapacityC2`:
  ergodic capacities defined as expectations of instantaneous achievable rates.
* `Papers.arxiv_2004_12353.ecIntegralR1`, `Papers.arxiv_2004_12353.ecIntegralR2`,
  `Papers.arxiv_2004_12353.ecIntegralC1`, `Papers.arxiv_2004_12353.ecIntegralC2`:
  exact single-integral representations and their equivalence, asymptotics, and monotonicity.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section III.A, Eqs. (18)-(19) (`kara_draft.tex:639-648`): `achievableRate`, `achievableRate1`,
  `achievableRate_eq_half_logb_one_add_min`, `ergodicCapacityR1`.
* Section III.A, Eq. (20) (`kara_draft.tex:650-655`): `ecIntegralR1`,
  `ergodicCapacityR1_eq_ecIntegralR1` (upper integration limit restricted to the positive-tail
  interval $(0, \eta_1)$ where $1 - F_Z(z) > 0$; see `README.md`, `## Formalization Notes`).
* Section III.A, Eq. (21) (`kara_draft.tex:656-660`): `etaR1`, `tendsto_min_sinrR1_atTop`,
  `ergodicCapacityR1_lt_highSNR`, `tendsto_ergodicCapacityR1_atTop` (preserving the $1 + \eta_1$
  argument inside $\log_2(1 + \eta_1)$; see `README.md`, `## Formalization Notes`).
* Section III.A, Eqs. (22)-(24) (`kara_draft.tex:662-676`): `achievableRate2`, `etaR2`,
  `ergodicCapacityR2`, `ecIntegralR2`, `ergodicCapacityR2_eq_ecIntegralR2`,
  `ergodicCapacityR2_lt_highSNR`, `tendsto_ergodicCapacityR2_atTop`, and C-DFNOMA counterparts.

## Formalization notes

See `README.md` (`## Formalization Notes`) for Eqs. (20)-(21) and (23)-(24) (truncation of the
integral domain at the interference ceiling $\eta_i$ and retention of $1 + \eta_i$ in the
high-SNR limit).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2004_12353

private lemma cdf_hβ₂ (p : CDFPowerAllocation) : 0 < p.β₂ :=
  lt_trans p.hβ₁ p.hβ_ord

/-! ### 1. Achievable Shannon rates -/

/-- Two-slot decode-and-forward achievable Shannon rate
$R = \frac{1}{2} \min\{\log_2(1 + \mathrm{SINR}^{(s,r)}),\, \log_2(1 + \mathrm{SINR}^{(r,i)})\}$. -/
@[expose] def achievableRate (sinrSr sinrRi : ℝ) : ℝ :=
  (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi))

theorem achievableRate_def (sinrSr sinrRi : ℝ) :
    achievableRate sinrSr sinrRi =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi)) := rfl

@[simp]
theorem achievableRate_apply (sinrSr sinrRi : ℝ) :
    achievableRate sinrSr sinrRi =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrRi)) := rfl

/-- Achievable Shannon rate $R_1$ for near user $D_1$. -/
@[expose] def achievableRate1 (sinrSr sinrR1 : ℝ) : ℝ :=
  achievableRate sinrSr sinrR1

theorem achievableRate1_def (sinrSr sinrR1 : ℝ) :
    achievableRate1 sinrSr sinrR1 =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrR1)) := rfl

@[simp]
theorem achievableRate1_apply (sinrSr sinrR1 : ℝ) :
    achievableRate1 sinrSr sinrR1 =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrR1)) := rfl

/-- Achievable Shannon rate $R_2$ for far user $D_2$. -/
@[expose] def achievableRate2 (sinrSr sinrR2 : ℝ) : ℝ :=
  achievableRate sinrSr sinrR2

theorem achievableRate2_def (sinrSr sinrR2 : ℝ) :
    achievableRate2 sinrSr sinrR2 =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrR2)) := rfl

@[simp]
theorem achievableRate2_apply (sinrSr sinrR2 : ℝ) :
    achievableRate2 sinrSr sinrR2 =
      (1 / 2) * min (Real.logb 2 (1 + sinrSr)) (Real.logb 2 (1 + sinrR2)) := rfl

private lemma monotoneOn_logb_two_one_add :
    MonotoneOn (fun x : ℝ ↦ Real.logb 2 (1 + x)) (Ici 0) := by
  intro x hx y hy hxy
  rw [Real.logb_le_logb (by norm_num) (by linarith [mem_Ici.mp hx]) (by linarith [mem_Ici.mp hy])]
  linarith

/-- Equivalence between the minimum of per-hop rates and the rate of the minimum SINR:
$\frac{1}{2}\min\{\log_2(1 + \mathrm{SINR}^{(s,r)}), \log_2(1 + \mathrm{SINR}^{(r,i)})\}
= \frac{1}{2}\log_2(1 + \min\{\mathrm{SINR}^{(s,r)}, \mathrm{SINR}^{(r,i)}\})$. -/
theorem achievableRate_eq_half_logb_one_add_min {sinrSr sinrRi : ℝ}
    (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) :
    achievableRate sinrSr sinrRi = (1 / 2) * Real.logb 2 (1 + min sinrSr sinrRi) := by
  rw [achievableRate_apply, ← monotoneOn_logb_two_one_add.map_min hSr hRi]

/-- Natural-logarithm form of `achievableRate`:
$R = \frac{\ln(1 + \min\{\mathrm{SINR}^{(s,r)}, \mathrm{SINR}^{(r,i)}\})}{2 \ln 2}$. -/
theorem achievableRate_eq_half_log_div_log_two {sinrSr sinrRi : ℝ}
    (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) :
    achievableRate sinrSr sinrRi = Real.log (1 + min sinrSr sinrRi) / (2 * Real.log 2) := by
  rw [achievableRate_eq_half_logb_one_add_min hSr hRi, Real.logb]
  ring

/-- `achievableRate` is nonnegative when both hop SINRs are nonnegative. -/
theorem achievableRate_nonneg {sinrSr sinrRi : ℝ} (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) :
    0 ≤ achievableRate sinrSr sinrRi := by
  rw [achievableRate_eq_half_logb_one_add_min hSr hRi]
  have hmin : 0 ≤ min sinrSr sinrRi := le_min hSr hRi
  have hlog : 0 ≤ Real.logb 2 (1 + min sinrSr sinrRi) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  positivity

/-- Upper bound on `achievableRate` from a bound on `min sinrSr sinrRi`. -/
theorem achievableRate_le_of_min_le {sinrSr sinrRi M : ℝ}
    (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) (hM : min sinrSr sinrRi ≤ M) :
    achievableRate sinrSr sinrRi ≤ (1 / 2) * Real.logb 2 (1 + M) := by
  rw [achievableRate_eq_half_logb_one_add_min hSr hRi]
  have hmin : 0 ≤ min sinrSr sinrRi := le_min hSr hRi
  have hlog : Real.logb 2 (1 + min sinrSr sinrRi) ≤ Real.logb 2 (1 + M) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  linarith

/-- Strict upper bound on `achievableRate` from a strict bound on `min sinrSr sinrRi`. -/
theorem achievableRate_lt_of_min_lt {sinrSr sinrRi M : ℝ}
    (hSr : 0 ≤ sinrSr) (hRi : 0 ≤ sinrRi) (hM : min sinrSr sinrRi < M) :
    achievableRate sinrSr sinrRi < (1 / 2) * Real.logb 2 (1 + M) := by
  rw [achievableRate_eq_half_logb_one_add_min hSr hRi]
  have hmin : 0 ≤ min sinrSr sinrRi := le_min hSr hRi
  have hlog : Real.logb 2 (1 + min sinrSr sinrRi) < Real.logb 2 (1 + M) :=
    Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
  linarith

/-! ### 2. High-SNR interference ceilings and pointwise convergence -/

/-- High-SNR SINR ceiling $\eta_1 = \min\{\alpha_1 / \alpha_2,\, \beta_1 / (\Xi_1 \beta_2)\}$
for R-DFNOMA near user $D_1$ when $\Xi_1 > 0$. -/
@[expose] def etaR1 (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) : ℝ :=
  min (α₁ / α₂) (β₁ / (Ξ₁ * β₂))

theorem etaR1_def (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) :
    etaR1 α₁ α₂ β₁ β₂ Ξ₁ = min (α₁ / α₂) (β₁ / (Ξ₁ * β₂)) := rfl

@[simp]
theorem etaR1_apply (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) :
    etaR1 α₁ α₂ β₁ β₂ Ξ₁ = min (α₁ / α₂) (β₁ / (Ξ₁ * β₂)) := rfl

/-- High-SNR SINR ceiling $\eta_2 = \min\{\alpha_2 / (\Xi_r \alpha_1),\, \beta_2 / \beta_1\}$
for R-DFNOMA far user $D_2$ when $\Xi_r > 0$. -/
@[expose] def etaR2 (α₁ α₂ β₁ β₂ ΞR : ℝ) : ℝ :=
  min (α₂ / (ΞR * α₁)) (β₂ / β₁)

theorem etaR2_def (α₁ α₂ β₁ β₂ ΞR : ℝ) :
    etaR2 α₁ α₂ β₁ β₂ ΞR = min (α₂ / (ΞR * α₁)) (β₂ / β₁) := rfl

@[simp]
theorem etaR2_apply (α₁ α₂ β₁ β₂ ΞR : ℝ) :
    etaR2 α₁ α₂ β₁ β₂ ΞR = min (α₂ / (ΞR * α₁)) (β₂ / β₁) := rfl

/-- High-SNR SINR ceiling $\eta_{1,\mathrm{C}} = \min\{\alpha_1^* / (\Xi_r \alpha_2^*),\,
\beta_1 / (\Xi_1 \beta_2)\}$ for C-DFNOMA near user $D_1$ when $\Xi_r > 0$ and $\Xi_1 > 0$. -/
@[expose] def etaC1 (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) : ℝ :=
  min (α₁Star / (ΞR * α₂Star)) (β₁ / (Ξ₁ * β₂))

theorem etaC1_def (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) :
    etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ = min (α₁Star / (ΞR * α₂Star)) (β₁ / (Ξ₁ * β₂)) := rfl

@[simp]
theorem etaC1_apply (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) :
    etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ = min (α₁Star / (ΞR * α₂Star)) (β₁ / (Ξ₁ * β₂)) := rfl

/-- High-SNR SINR ceiling $\eta_{2,\mathrm{C}} = \min\{\alpha_2^* / \alpha_1^*,\,
\beta_2 / \beta_1\}$ for C-DFNOMA far user $D_2$. -/
@[expose] def etaC2 (α₁Star α₂Star β₁ β₂ : ℝ) : ℝ :=
  min (α₂Star / α₁Star) (β₂ / β₁)

theorem etaC2_def (α₁Star α₂Star β₁ β₂ : ℝ) :
    etaC2 α₁Star α₂Star β₁ β₂ = min (α₂Star / α₁Star) (β₂ / β₁) := rfl

@[simp]
theorem etaC2_apply (α₁Star α₂Star β₁ β₂ : ℝ) :
    etaC2 α₁Star α₂Star β₁ β₂ = min (α₂Star / α₁Star) (β₂ / β₁) := rfl

/-- Active upper integration limit for R-DFNOMA user $D_1$: equals `etaR1` when $\Xi_1 > 0$, and
$\alpha_1 / \alpha_2$ when $\Xi_1 = 0$ (perfect SIC at $D_1$). -/
@[expose] def ecUpperR1 (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) : ℝ :=
  if Ξ₁ = 0 then α₁ / α₂ else etaR1 α₁ α₂ β₁ β₂ Ξ₁

theorem ecUpperR1_def (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) :
    ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁ = if Ξ₁ = 0 then α₁ / α₂ else etaR1 α₁ α₂ β₁ β₂ Ξ₁ := rfl

@[simp]
theorem ecUpperR1_apply (α₁ α₂ β₁ β₂ Ξ₁ : ℝ) :
    ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁ = if Ξ₁ = 0 then α₁ / α₂ else etaR1 α₁ α₂ β₁ β₂ Ξ₁ := rfl

theorem ecUpperR1_of_pos {α₁ α₂ β₁ β₂ Ξ₁ : ℝ} (hΞ₁ : 0 < Ξ₁) :
    ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁ = etaR1 α₁ α₂ β₁ β₂ Ξ₁ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hΞ₁.ne'

/-- Active upper integration limit for R-DFNOMA user $D_2$: equals `etaR2` when $\Xi_r > 0$, and
$\beta_2 / \beta_1$ when $\Xi_r = 0$ (perfect SIC at $R$). -/
@[expose] def ecUpperR2 (α₁ α₂ β₁ β₂ ΞR : ℝ) : ℝ :=
  if ΞR = 0 then β₂ / β₁ else etaR2 α₁ α₂ β₁ β₂ ΞR

theorem ecUpperR2_def (α₁ α₂ β₁ β₂ ΞR : ℝ) :
    ecUpperR2 α₁ α₂ β₁ β₂ ΞR = if ΞR = 0 then β₂ / β₁ else etaR2 α₁ α₂ β₁ β₂ ΞR := rfl

@[simp]
theorem ecUpperR2_apply (α₁ α₂ β₁ β₂ ΞR : ℝ) :
    ecUpperR2 α₁ α₂ β₁ β₂ ΞR = if ΞR = 0 then β₂ / β₁ else etaR2 α₁ α₂ β₁ β₂ ΞR := rfl

theorem ecUpperR2_of_pos {α₁ α₂ β₁ β₂ ΞR : ℝ} (hΞR : 0 < ΞR) :
    ecUpperR2 α₁ α₂ β₁ β₂ ΞR = etaR2 α₁ α₂ β₁ β₂ ΞR :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hΞR.ne'

/-- Active upper integration limit for C-DFNOMA user $D_1$ when at least one node experiences
imperfect SIC ($\Xi_r > 0$ or $\Xi_1 > 0$). -/
@[expose] def ecUpperC1 (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) : ℝ :=
  if ΞR = 0 then β₁ / (Ξ₁ * β₂)
  else if Ξ₁ = 0 then α₁Star / (ΞR * α₂Star)
  else etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁

theorem ecUpperC1_def (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) :
    ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ =
      if ΞR = 0 then β₁ / (Ξ₁ * β₂)
      else if Ξ₁ = 0 then α₁Star / (ΞR * α₂Star)
      else etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ := rfl

@[simp]
theorem ecUpperC1_apply (α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ) :
    ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ =
      if ΞR = 0 then β₁ / (Ξ₁ * β₂)
      else if Ξ₁ = 0 then α₁Star / (ΞR * α₂Star)
      else etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ := rfl

theorem ecUpperC1_of_pos {α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ} (hΞR : 0 < ΞR) (hΞ₁ : 0 < Ξ₁) :
    ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ = etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ := by
  simp [ecUpperC1_apply, hΞR.ne', hΞ₁.ne']

theorem etaR1_pos {α₁ α₂ β₁ β₂ Ξ₁ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 < Ξ₁) :
    0 < etaR1 α₁ α₂ β₁ β₂ Ξ₁ :=
  lt_min (div_pos hα₁ hα₂) (div_pos hβ₁ (mul_pos hΞ₁ hβ₂))

theorem etaR2_pos {α₁ α₂ β₁ β₂ ΞR : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞR : 0 < ΞR) :
    0 < etaR2 α₁ α₂ β₁ β₂ ΞR :=
  lt_min (div_pos hα₂ (mul_pos hΞR hα₁)) (div_pos hβ₂ hβ₁)

theorem etaC1_pos {α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ}
    (hα₁ : 0 < α₁Star) (hα₂ : 0 < α₂Star) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞR : 0 < ΞR) (hΞ₁ : 0 < Ξ₁) :
    0 < etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ :=
  lt_min (div_pos hα₁ (mul_pos hΞR hα₂)) (div_pos hβ₁ (mul_pos hΞ₁ hβ₂))

theorem etaC2_pos {α₁Star α₂Star β₁ β₂ : ℝ}
    (hα₁ : 0 < α₁Star) (hα₂ : 0 < α₂Star) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    0 < etaC2 α₁Star α₂Star β₁ β₂ :=
  lt_min (div_pos hα₂ hα₁) (div_pos hβ₂ hβ₁)

theorem ecUpperR1_pos {α₁ α₂ β₁ β₂ Ξ₁ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 ≤ Ξ₁) :
    0 < ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁ := by
  by_cases h0 : Ξ₁ = 0
  · simp [ecUpperR1_apply, h0, div_pos hα₁ hα₂]
  · rw [ecUpperR1_of_pos (lt_of_le_of_ne hΞ₁ (Ne.symm h0))]
    exact etaR1_pos hα₁ hα₂ hβ₁ hβ₂ (lt_of_le_of_ne hΞ₁ (Ne.symm h0))

theorem ecUpperR2_pos {α₁ α₂ β₁ β₂ ΞR : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞR : 0 ≤ ΞR) :
    0 < ecUpperR2 α₁ α₂ β₁ β₂ ΞR := by
  by_cases h0 : ΞR = 0
  · simp [ecUpperR2_apply, h0, div_pos hβ₂ hβ₁]
  · rw [ecUpperR2_of_pos (lt_of_le_of_ne hΞR (Ne.symm h0))]
    exact etaR2_pos hα₁ hα₂ hβ₁ hβ₂ (lt_of_le_of_ne hΞR (Ne.symm h0))

theorem ecUpperC1_pos {α₁Star α₂Star β₁ β₂ ΞR Ξ₁ : ℝ}
    (hα₁ : 0 < α₁Star) (hα₂ : 0 < α₂Star) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞR : 0 ≤ ΞR) (hΞ₁ : 0 ≤ Ξ₁) (hpos : 0 < ΞR ∨ 0 < Ξ₁) :
    0 < ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁ := by
  by_cases h0R : ΞR = 0
  · have h1 : 0 < Ξ₁ := hpos.resolve_left (by linarith)
    simp [ecUpperC1_apply, h0R, div_pos hβ₁ (mul_pos h1 hβ₂)]
  · by_cases h01 : Ξ₁ = 0
    · have hR : 0 < ΞR := lt_of_le_of_ne hΞR (Ne.symm h0R)
      simp [ecUpperC1_apply, h0R, h01, div_pos hα₁ (mul_pos hR hα₂)]
    · have hR : 0 < ΞR := lt_of_le_of_ne hΞR (Ne.symm h0R)
      have h1 : 0 < Ξ₁ := lt_of_le_of_ne hΞ₁ (Ne.symm h01)
      rw [ecUpperC1_of_pos hR h1]
      exact etaC1_pos hα₁ hα₂ hβ₁ hβ₂ hR h1

private lemma sub_mul_pos_of_lt_ecUpperR1 {α₁ α₂ β₁ β₂ Ξ₁ z : ℝ}
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 ≤ Ξ₁)
    (hz : z < ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁) :
    0 < α₁ - α₂ * z ∧ 0 < β₁ - β₂ * Ξ₁ * z := by
  by_cases h0 : Ξ₁ = 0
  · rw [ecUpperR1_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, lt_div_iff₀ hα₂] at hz
    refine ⟨by linarith, ?_⟩
    simp [h0, hβ₁]
  · have hΞ₁p : 0 < Ξ₁ := lt_of_le_of_ne hΞ₁ (Ne.symm h0)
    rw [ecUpperR1_of_pos hΞ₁p, etaR1_apply, lt_min_iff, lt_div_iff₀ hα₂,
      lt_div_iff₀ (mul_pos hΞ₁p hβ₂)] at hz
    exact ⟨by linarith, by nlinarith⟩

private lemma sub_mul_pos_of_lt_ecUpperR2 {α₁ α₂ β₁ β₂ ΞR z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hΞR : 0 ≤ ΞR)
    (hz : z < ecUpperR2 α₁ α₂ β₁ β₂ ΞR) :
    0 < α₂ - α₁ * ΞR * z ∧ 0 < β₂ - β₁ * z := by
  by_cases h0 : ΞR = 0
  · rw [ecUpperR2_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, lt_div_iff₀ hβ₁] at hz
    refine ⟨?_, by linarith⟩
    simp [h0, hα₂]
  · have hΞRp : 0 < ΞR := lt_of_le_of_ne hΞR (Ne.symm h0)
    rw [ecUpperR2_of_pos hΞRp, etaR2_apply, lt_min_iff,
      lt_div_iff₀ (mul_pos hΞRp hα₁), lt_div_iff₀ hβ₁] at hz
    exact ⟨by nlinarith, by linarith⟩

private lemma sub_mul_pos_of_lt_ecUpperC1 {α₁Star α₂Star β₁ β₂ ΞR Ξ₁ z : ℝ}
    (hα₁ : 0 < α₁Star) (hα₂ : 0 < α₂Star) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞR : 0 ≤ ΞR) (hΞ₁ : 0 ≤ Ξ₁) (hpos : 0 < ΞR ∨ 0 < Ξ₁)
    (hz : z < ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁) :
    0 < α₁Star - α₂Star * ΞR * z ∧ 0 < β₁ - β₂ * Ξ₁ * z := by
  by_cases h0R : ΞR = 0
  · have h1 : 0 < Ξ₁ := hpos.resolve_left (by linarith)
    rw [ecUpperC1_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0R h,
      lt_div_iff₀ (mul_pos h1 hβ₂)] at hz
    refine ⟨?_, by nlinarith⟩
    simp [h0R, hα₁]
  · by_cases h01 : Ξ₁ = 0
    · have hR : 0 < ΞR := lt_of_le_of_ne hΞR (Ne.symm h0R)
      rw [ecUpperC1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0R,
        ite_eq_left_iff.mpr fun h ↦ absurd h01 h, lt_div_iff₀ (mul_pos hR hα₂)] at hz
      refine ⟨by nlinarith, ?_⟩
      simp [h01, hβ₁]
    · have hR : 0 < ΞR := lt_of_le_of_ne hΞR (Ne.symm h0R)
      have h1 : 0 < Ξ₁ := lt_of_le_of_ne hΞ₁ (Ne.symm h01)
      rw [ecUpperC1_of_pos hR h1, etaC1_apply, lt_min_iff,
        lt_div_iff₀ (mul_pos hR hα₂), lt_div_iff₀ (mul_pos h1 hβ₂)] at hz
      exact ⟨by nlinarith, by nlinarith⟩

/-- High-SNR limit of the generic fractional-linear SINR $\frac{\rho a \gamma}{\rho b \gamma + 1}$:
as $\rho \to \infty$, it converges to $a / b$ whenever $b > 0$ and $\gamma > 0$. -/
theorem tendsto_sinrFrac_mul_atTop {a b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    Tendsto (fun ρ : ℝ ↦ sinrFrac (ρ * a) (ρ * b) γ) atTop (𝓝 (a / b)) := by
  have hlim :
      Tendsto (fun ρ : ℝ ↦ (a * γ) / (b * γ + ρ⁻¹)) atTop (𝓝 ((a * γ) / (b * γ + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero)
      (by simp [hb.ne', hγ.ne'])
  rw [add_zero, mul_div_mul_right _ _ hγ.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [sinrFrac_apply]
  have hden : ρ * b * γ + 1 ≠ 0 := by positivity
  have hden' : b * γ + ρ⁻¹ ≠ 0 := by positivity
  field_simp

/-- High-SNR convergence of R-DFNOMA user $D_1$'s bottleneck SINR
$\min\{\mathrm{SINR}_1^{(s,r)}, \mathrm{SINR}_1^{(r,1)}\} \to \eta_1$ as
$\rho_s, \rho_r \to \infty$. -/
theorem tendsto_min_sinrR1_of_tendsto {ι : Type*} {l : Filter ι} {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop)
    {α₁ α₂ β₁ β₂ Ξ₁ γSr γR1 : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hΞ₁ : 0 < Ξ₁) (hγSr : 0 < γSr) (hγR1 : 0 < γR1) :
    Tendsto (fun n ↦ min (sinrR1Sr (ρS n) α₁ α₂ γSr) (sinrR1R1 (ρR n) β₁ β₂ Ξ₁ γR1))
      l (𝓝 (etaR1 α₁ α₂ β₁ β₂ Ξ₁)) :=
  (((tendsto_sinrFrac_mul_atTop hα₂ hγSr).comp hρS).congr fun _ ↦ by
    rw [Function.comp_apply, sinrFrac_apply, sinrR1Sr_apply]).min
    (((tendsto_sinrFrac_mul_atTop (mul_pos hΞ₁ hβ₂) hγR1).comp hρR).congr fun _ ↦ by
      rw [Function.comp_apply, sinrFrac_apply, sinrR1R1_apply]; ring)

theorem tendsto_min_sinrR1_atTop {α₁ α₂ β₁ β₂ Ξ₁ γSr γR1 : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hΞ₁ : 0 < Ξ₁) (hγSr : 0 < γSr) (hγR1 : 0 < γR1) :
    Tendsto (fun ρ : ℝ ↦ min (sinrR1Sr ρ α₁ α₂ γSr) (sinrR1R1 ρ β₁ β₂ Ξ₁ γR1))
      atTop (𝓝 (etaR1 α₁ α₂ β₁ β₂ Ξ₁)) :=
  tendsto_min_sinrR1_of_tendsto tendsto_id tendsto_id hα₂ hβ₂ hΞ₁ hγSr hγR1

/-- High-SNR convergence of R-DFNOMA user $D_2$'s bottleneck SINR
$\min\{\mathrm{SINR}_2^{(s,r)}, \mathrm{SINR}_2^{(r,2)}\} \to \eta_2$ as
$\rho_s, \rho_r \to \infty$. -/
theorem tendsto_min_sinrR2_of_tendsto {ι : Type*} {l : Filter ι} {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop)
    {α₁ α₂ β₁ β₂ ΞR γSr γR2 : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hΞR : 0 < ΞR) (hγSr : 0 < γSr) (hγR2 : 0 < γR2) :
    Tendsto (fun n ↦ min (sinrR2Sr (ρS n) α₁ α₂ ΞR γSr) (sinrR2R2 (ρR n) β₁ β₂ γR2))
      l (𝓝 (etaR2 α₁ α₂ β₁ β₂ ΞR)) :=
  (((tendsto_sinrFrac_mul_atTop (mul_pos hΞR hα₁) hγSr).comp hρS).congr fun _ ↦ by
    rw [Function.comp_apply, sinrFrac_apply, sinrR2Sr_apply]; ring).min
    (((tendsto_sinrFrac_mul_atTop hβ₁ hγR2).comp hρR).congr fun _ ↦ by
      rw [Function.comp_apply, sinrFrac_apply, sinrR2R2_apply])

theorem tendsto_min_sinrR2_atTop {α₁ α₂ β₁ β₂ ΞR γSr γR2 : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hΞR : 0 < ΞR) (hγSr : 0 < γSr) (hγR2 : 0 < γR2) :
    Tendsto (fun ρ : ℝ ↦ min (sinrR2Sr ρ α₁ α₂ ΞR γSr) (sinrR2R2 ρ β₁ β₂ γR2))
      atTop (𝓝 (etaR2 α₁ α₂ β₁ β₂ ΞR)) :=
  tendsto_min_sinrR2_of_tendsto tendsto_id tendsto_id hα₁ hβ₁ hΞR hγSr hγR2

theorem tendsto_min_sinrC1_of_tendsto {ι : Type*} {l : Filter ι} {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop)
    {α₁Star α₂Star β₁ β₂ ΞR Ξ₁ γSr γR1 : ℝ}
    (hα₂ : 0 < α₂Star) (hβ₂ : 0 < β₂) (hΞR : 0 < ΞR) (hΞ₁ : 0 < Ξ₁)
    (hγSr : 0 < γSr) (hγR1 : 0 < γR1) :
    Tendsto (fun n ↦ min (sinrC1Sr (ρS n) α₁Star α₂Star ΞR γSr) (sinrR1R1 (ρR n) β₁ β₂ Ξ₁ γR1))
      l (𝓝 (etaC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁)) :=
  (((tendsto_sinrFrac_mul_atTop (mul_pos hΞR hα₂) hγSr).comp hρS).congr fun _ ↦ by
    rw [Function.comp_apply, sinrFrac_apply, sinrC1Sr_apply]; ring).min
    (((tendsto_sinrFrac_mul_atTop (mul_pos hΞ₁ hβ₂) hγR1).comp hρR).congr fun _ ↦ by
      rw [Function.comp_apply, sinrFrac_apply, sinrR1R1_apply]; ring)

theorem tendsto_min_sinrC2_of_tendsto {ι : Type*} {l : Filter ι} {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop)
    {α₁Star α₂Star β₁ β₂ γSr γR2 : ℝ}
    (hα₁ : 0 < α₁Star) (hβ₁ : 0 < β₁) (hγSr : 0 < γSr) (hγR2 : 0 < γR2) :
    Tendsto (fun n ↦ min (sinrC2Sr (ρS n) α₁Star α₂Star γSr) (sinrR2R2 (ρR n) β₁ β₂ γR2))
      l (𝓝 (etaC2 α₁Star α₂Star β₁ β₂)) :=
  (((tendsto_sinrFrac_mul_atTop hα₁ hγSr).comp hρS).congr fun _ ↦ by
    rw [Function.comp_apply, sinrFrac_apply, sinrC2Sr_apply]).min
    (((tendsto_sinrFrac_mul_atTop hβ₁ hγR2).comp hρR).congr fun _ ↦ by
      rw [Function.comp_apply, sinrFrac_apply, sinrR2R2_apply])

/-! ### 3. Ergodic capacities, strict finite-SNR upper bounds, and high-SNR asymptotics -/

/-- Ergodic capacity $C_1 = \mathbb{E}[R_1]$ of R-DFNOMA near user $D_1$. -/
@[expose]
def ergodicCapacityR1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) : ℝ :=
  ∫ ω, achievableRate1 (sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω))
    (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P

theorem ergodicCapacityR1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR1 P proc p =
      ∫ ω, achievableRate1 (sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω))
        (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P := rfl

@[simp]
theorem ergodicCapacityR1_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR1 P proc p =
      ∫ ω, achievableRate1 (sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω))
        (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P := rfl

/-- Ergodic capacity $C_2 = \mathbb{E}[R_2]$ of R-DFNOMA far user $D_2$. -/
@[expose]
def ergodicCapacityR2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) : ℝ :=
  ∫ ω, achievableRate2 (sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω))
    (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P

theorem ergodicCapacityR2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR2 P proc p =
      ∫ ω, achievableRate2 (sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω))
        (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P := rfl

@[simp]
theorem ergodicCapacityR2_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR2 P proc p =
      ∫ ω, achievableRate2 (sinrR2Sr g.ρS p.α₁ p.α₂ p.ΞR (proc.γSr ω))
        (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P := rfl

/-- Ergodic capacity $C_{1,\mathrm{C}}$ of C-DFNOMA near user $D_1$. -/
@[expose]
def ergodicCapacityC1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) : ℝ :=
  ∫ ω, achievableRate1 (sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω))
    (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P

theorem ergodicCapacityC1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC1 P proc p =
      ∫ ω, achievableRate1 (sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω))
        (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P := rfl

@[simp]
theorem ergodicCapacityC1_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC1 P proc p =
      ∫ ω, achievableRate1 (sinrC1Sr g.ρS p.α₁Star p.α₂Star p.ΞR (proc.γSr ω))
        (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P := rfl

/-- Ergodic capacity $C_{2,\mathrm{C}}$ of C-DFNOMA far user $D_2$. -/
@[expose]
def ergodicCapacityC2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) : ℝ :=
  ∫ ω, achievableRate2 (sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω))
    (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P

theorem ergodicCapacityC2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC2 P proc p =
      ∫ ω, achievableRate2 (sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω))
        (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P := rfl

@[simp]
theorem ergodicCapacityC2_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC2 P proc p =
      ∫ ω, achievableRate2 (sinrC2Sr g.ρS p.α₁Star p.α₂Star (proc.γSr ω))
        (sinrR2R2 g.ρR p.β₁ p.β₂ (proc.γR2 ω)) ∂P := rfl

private lemma ae_pos_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ}
    (hX : HasLaw X (expMeasure r) P) : ∀ᵐ ω ∂P, 0 < X ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX

private lemma rateR1_eq (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ γSr γR1 : ℝ) :
    achievableRate1 (sinrR1Sr ρS α₁ α₂ γSr) (sinrR1R1 ρR β₁ β₂ Ξ₁ γR1) =
      achievableRate (sinrFrac (ρS * α₁) (ρS * α₂) γSr)
        (sinrFrac (ρR * β₁) (ρR * (β₂ * Ξ₁)) γR1) := by
  rw [achievableRate1_apply, ← achievableRate_apply, sinrR1Sr_apply, sinrFrac_apply,
    sinrR1R1_apply, sinrFrac_apply]
  ring_nf

private lemma rateR2_eq (ρS ρR α₁ α₂ β₁ β₂ ΞR γSr γR2 : ℝ) :
    achievableRate2 (sinrR2Sr ρS α₁ α₂ ΞR γSr) (sinrR2R2 ρR β₁ β₂ γR2) =
      achievableRate (sinrFrac (ρS * α₂) (ρS * (α₁ * ΞR)) γSr)
        (sinrFrac (ρR * β₂) (ρR * β₁) γR2) := by
  rw [achievableRate2_apply, ← achievableRate_apply, sinrR2Sr_apply, sinrFrac_apply,
    sinrR2R2_apply, sinrFrac_apply]
  ring_nf

private lemma rateC1_eq (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ γSr γR1 : ℝ) :
    achievableRate1 (sinrC1Sr ρS α₁Star α₂Star ΞR γSr) (sinrR1R1 ρR β₁ β₂ Ξ₁ γR1) =
      achievableRate (sinrFrac (ρS * α₁Star) (ρS * (α₂Star * ΞR)) γSr)
        (sinrFrac (ρR * β₁) (ρR * (β₂ * Ξ₁)) γR1) := by
  rw [achievableRate1_apply, ← achievableRate_apply, sinrC1Sr_apply, sinrFrac_apply,
    sinrR1R1_apply, sinrFrac_apply]
  ring_nf

private lemma rateC2_eq (ρS ρR α₁Star α₂Star β₁ β₂ γSr γR2 : ℝ) :
    achievableRate2 (sinrC2Sr ρS α₁Star α₂Star γSr) (sinrR2R2 ρR β₁ β₂ γR2) =
      achievableRate (sinrFrac (ρS * α₂Star) (ρS * α₁Star) γSr)
        (sinrFrac (ρR * β₂) (ρR * β₁) γR2) := by
  rw [achievableRate2_apply, ← achievableRate_apply, sinrC2Sr_apply, sinrFrac_apply,
    sinrR2R2_apply, sinrFrac_apply]

private lemma measurable_sinrFrac_fun (a b : ℝ) : Measurable (sinrFrac a b) := by
  have h : sinrFrac a b = fun x : ℝ ↦ (a * x) / (b * x + 1) := by ext x; exact sinrFrac_apply a b x
  rw [h]; fun_prop

private lemma aemeasurable_achievableRate_sinrFrac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (a₁ b₁ a₂ b₂ : ℝ) :
    AEMeasurable (fun ω ↦ achievableRate (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))) P := by
  have hlog : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + x)) := by simp only [Real.logb]; fun_prop
  have hm1 := hlog.comp_aemeasurable ((measurable_sinrFrac_fun a₁ b₁).comp_aemeasurable hX₁)
  have hm2 := hlog.comp_aemeasurable ((measurable_sinrFrac_fun a₂ b₂).comp_aemeasurable hX₂)
  have hrate :
      (fun ω ↦ achievableRate (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))) =
      fun ω ↦ (1 / 2) * min (Real.logb 2 (1 + sinrFrac a₁ b₁ (X₁ ω)))
        (Real.logb 2 (1 + sinrFrac a₂ b₂ (X₂ ω))) := by
    ext ω; exact achievableRate_apply _ _
  rw [hrate]; exact (hm1.min hm2).const_mul (1 / 2)

private lemma integrable_achievableRate_sinrFrac_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX₁_nn : 0 ≤ᵐ[P] X₁) (hX₂_nn : 0 ≤ᵐ[P] X₂)
    {a₁ b₁ a₂ b₂ M : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hM : ∀ᵐ ω ∂P, min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≤ M) :
    Integrable (fun ω ↦ achievableRate (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))) P := by
  refine (integrable_const ((1 / 2) * Real.logb 2 (1 + M))).mono'
    (aemeasurable_achievableRate_sinrFrac hX₁ hX₂ a₁ b₁ a₂ b₂).aestronglyMeasurable ?_
  filter_upwards [hX₁_nn, hX₂_nn, hM] with ω h1 h2 hle
  have hs1 := sinrFrac_nonneg ha₁ hb₁ h1
  have hs2 := sinrFrac_nonneg ha₂ hb₂ h2
  rw [Real.norm_of_nonneg (achievableRate_nonneg hs1 hs2)]
  exact achievableRate_le_of_min_le hs1 hs2 hle

private lemma integral_lt_const_of_ae_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ}
    (hf : Integrable f P) (hae : ∀ᵐ ω ∂P, f ω < C) :
    ∫ ω, f ω ∂P < C := by
  have hle : f ≤ᵐ[P] fun _ ↦ C := hae.mono fun _ h ↦ h.le
  refine lt_of_le_of_ne (by simpa using integral_mono_ae hf (integrable_const C) hle) fun heq ↦ ?_
  have hae_eq : f =ᵐ[P] fun _ ↦ C :=
    (integral_eq_iff_of_ae_le hf (integrable_const C) hle).mp (by simpa using heq)
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [hae, hae_eq] with ω hlt heqω; exact absurd heqω hlt.ne
  exact absurd (ae_iff.mp hfalse) (by simp)

private lemma integral_achievableRate_sinrFrac_lt_highSNR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX₁_pos : ∀ᵐ ω ∂P, 0 < X₁ ω) (hX₂_pos : ∀ᵐ ω ∂P, 0 < X₂ ω)
    {ρS ρR c₁ d₁ c₂ d₂ : ℝ} (hρS : 0 < ρS) (hρR : 0 < ρR)
    (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂) :
    ∫ ω, achievableRate
        (sinrFrac (ρS * c₁) (ρS * d₁) (X₁ ω))
        (sinrFrac (ρR * c₂) (ρR * d₂) (X₂ ω)) ∂P <
      (1 / 2) * Real.logb 2 (1 + min (c₁ / d₁) (c₂ / d₂)) := by
  have hlt_min : ∀ᵐ ω ∂P,
      min (sinrFrac (ρS * c₁) (ρS * d₁) (X₁ ω)) (sinrFrac (ρR * c₂) (ρR * d₂) (X₂ ω)) <
        min (c₁ / d₁) (c₂ / d₂) := by
    filter_upwards [hX₁_pos, hX₂_pos] with ω h1 h2
    have hs1 : sinrFrac (ρS * c₁) (ρS * d₁) (X₁ ω) < c₁ / d₁ := by
      rw [← mul_div_mul_left c₁ d₁ hρS.ne']
      exact sinrFrac_lt_div (mul_pos hρS hc₁) (mul_pos hρS hd₁) h1.le
    have hs2 : sinrFrac (ρR * c₂) (ρR * d₂) (X₂ ω) < c₂ / d₂ := by
      rw [← mul_div_mul_left c₂ d₂ hρR.ne']
      exact sinrFrac_lt_div (mul_pos hρR hc₂) (mul_pos hρR hd₂) h2.le
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) hs1) (lt_of_le_of_lt (min_le_right _ _) hs2)
  have hint := integrable_achievableRate_sinrFrac_of_le hX₁ hX₂
    (hX₁_pos.mono fun _ h ↦ h.le) (hX₂_pos.mono fun _ h ↦ h.le)
    (mul_nonneg hρS.le hc₁.le) (mul_nonneg hρS.le hd₁.le)
    (mul_nonneg hρR.le hc₂.le) (mul_nonneg hρR.le hd₂.le)
    (hlt_min.mono fun _ h ↦ h.le)
  have hae_lt : ∀ᵐ ω ∂P,
      achievableRate (sinrFrac (ρS * c₁) (ρS * d₁) (X₁ ω))
        (sinrFrac (ρR * c₂) (ρR * d₂) (X₂ ω)) <
      (1 / 2) * Real.logb 2 (1 + min (c₁ / d₁) (c₂ / d₂)) := by
    filter_upwards [hX₁_pos, hX₂_pos, hlt_min] with ω h1 h2 hmin
    exact achievableRate_lt_of_min_lt
      (sinrFrac_nonneg (mul_nonneg hρS.le hc₁.le) (mul_nonneg hρS.le hd₁.le) h1.le)
      (sinrFrac_nonneg (mul_nonneg hρR.le hc₂.le) (mul_nonneg hρR.le hd₂.le) h2.le) hmin
  exact integral_lt_const_of_ae_lt hint hae_lt

/-- At any finite SNR, R-DFNOMA near user $D_1$'s ergodic capacity is strictly below the high-SNR
ceiling rate $\frac{1}{2}\log_2(1 + \eta_1)$ whenever $\Xi_1 > 0$. -/
theorem ergodicCapacityR1_lt_highSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) (hΞ₁ : 0 < p.Ξ₁) :
    ergodicCapacityR1 P proc p <
      (1 / 2) * Real.logb 2 (1 + etaR1 p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁) := by
  rw [ergodicCapacityR1_apply, etaR1_apply]; simp_rw [rateR1_eq, mul_comm p.β₂ p.Ξ₁]
  exact integral_achievableRate_sinrFrac_lt_highSNR proc.law_γSr.aemeasurable
    proc.law_γR1.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR1)
    g.hρS g.hρR p.hα₁ p.hα₂ p.hβ₁ (mul_pos hΞ₁ p.hβ₂)

/-- At any finite SNR, R-DFNOMA far user $D_2$'s ergodic capacity is strictly below the high-SNR
ceiling rate $\frac{1}{2}\log_2(1 + \eta_2)$ whenever $\Xi_r > 0$. -/
theorem ergodicCapacityR2_lt_highSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) (hΞR : 0 < p.ΞR) :
    ergodicCapacityR2 P proc p <
      (1 / 2) * Real.logb 2 (1 + etaR2 p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR) := by
  rw [ergodicCapacityR2_apply, etaR2_apply]; simp_rw [rateR2_eq, mul_comm p.α₁ p.ΞR]
  exact integral_achievableRate_sinrFrac_lt_highSNR proc.law_γSr.aemeasurable
    proc.law_γR2.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR2)
    g.hρS g.hρR p.hα₂ (mul_pos hΞR p.hα₁) p.hβ₂ p.hβ₁

/-- At any finite SNR, C-DFNOMA near user $D_1$'s ergodic capacity is strictly below the high-SNR
ceiling rate $\frac{1}{2}\log_2(1 + \eta_{1,\mathrm{C}})$ whenever $\Xi_r > 0$ and $\Xi_1 > 0$. -/
theorem ergodicCapacityC1_lt_highSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation)
    (hΞR : 0 < p.ΞR) (hΞ₁ : 0 < p.Ξ₁) :
    ergodicCapacityC1 P proc p <
      (1 / 2) * Real.logb 2 (1 + etaC1 p.α₁Star p.α₂Star p.β₁ p.β₂ p.ΞR p.Ξ₁) := by
  rw [ergodicCapacityC1_apply, etaC1_apply]
  simp_rw [rateC1_eq, mul_comm p.α₂Star p.ΞR, mul_comm p.β₂ p.Ξ₁]
  exact integral_achievableRate_sinrFrac_lt_highSNR proc.law_γSr.aemeasurable
    proc.law_γR1.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR1)
    g.hρS g.hρR p.hα₁Star (mul_pos hΞR p.hα₂Star) p.hβ₁ (mul_pos hΞ₁ (cdf_hβ₂ p))

/-- At any finite SNR, C-DFNOMA far user $D_2$'s ergodic capacity is strictly below the high-SNR
ceiling rate $\frac{1}{2}\log_2(1 + \eta_{2,\mathrm{C}})$. -/
theorem ergodicCapacityC2_lt_highSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC2 P proc p <
      (1 / 2) * Real.logb 2 (1 + etaC2 p.α₁Star p.α₂Star p.β₁ p.β₂) := by
  rw [ergodicCapacityC2_apply, etaC2_apply]; simp_rw [rateC2_eq]
  exact integral_achievableRate_sinrFrac_lt_highSNR proc.law_γSr.aemeasurable
    proc.law_γR2.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR2)
    g.hρS g.hρR p.hα₂Star p.hα₁Star (cdf_hβ₂ p) p.hβ₁

private lemma tendsto_integral_achievableRate_sinrFrac_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX₁_pos : ∀ᵐ ω ∂P, 0 < X₁ ω) (hX₂_pos : ∀ᵐ ω ∂P, 0 < X₂ ω)
    {c₁ d₁ c₂ d₂ : ℝ} (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hc₂ : 0 < c₂) (hd₂ : 0 < d₂)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop) :
    Tendsto (fun n ↦ ∫ ω, achievableRate
        (sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω))
        (sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω)) ∂P)
      l (𝓝 ((1 / 2) * Real.logb 2 (1 + min (c₁ / d₁) (c₂ / d₂)))) := by
  let η : ℝ := min (c₁ / d₁) (c₂ / d₂)
  let B : ℝ := (1 / 2) * Real.logb 2 (1 + η)
  have hη : 0 < η := lt_min (div_pos hc₁ hd₁) (div_pos hc₂ hd₂)
  have hmeas : ∀ᶠ n in l, AEStronglyMeasurable
      (fun ω ↦ achievableRate (sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω))
        (sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω))) P :=
    Eventually.of_forall fun _ ↦
      (aemeasurable_achievableRate_sinrFrac hX₁ hX₂ _ _ _ _).aestronglyMeasurable
  have hbound : ∀ᶠ n in l, ∀ᵐ ω ∂P,
      ‖achievableRate (sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω))
        (sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω))‖ ≤ B := by
    filter_upwards [hρS (eventually_gt_atTop (0 : ℝ)), hρR (eventually_gt_atTop (0 : ℝ))] with
      n hSn hRn
    filter_upwards [hX₁_pos, hX₂_pos] with ω h1 h2
    have hs1_nn := sinrFrac_nonneg (mul_nonneg hSn.le hc₁.le) (mul_nonneg hSn.le hd₁.le) h1.le
    have hs2_nn := sinrFrac_nonneg (mul_nonneg hRn.le hc₂.le) (mul_nonneg hRn.le hd₂.le) h2.le
    have hs1_lt : sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω) < c₁ / d₁ := by
      rw [← mul_div_mul_left c₁ d₁ hSn.ne']
      exact sinrFrac_lt_div (mul_pos hSn hc₁) (mul_pos hSn hd₁) h1.le
    have hs2_lt : sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω) < c₂ / d₂ := by
      rw [← mul_div_mul_left c₂ d₂ hRn.ne']
      exact sinrFrac_lt_div (mul_pos hRn hc₂) (mul_pos hRn hd₂) h2.le
    rw [Real.norm_of_nonneg (achievableRate_nonneg hs1_nn hs2_nn)]
    exact achievableRate_le_of_min_le hs1_nn hs2_nn
      (lt_min (lt_of_le_of_lt (min_le_left _ _) hs1_lt)
        (lt_of_le_of_lt (min_le_right _ _) hs2_lt)).le
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ achievableRate (sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω))
        (sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω))) l (𝓝 B) := by
    filter_upwards [hX₁_pos, hX₂_pos] with ω h1 h2
    have hmin_lim : Tendsto
        (fun n ↦ min (sinrFrac (ρS n * c₁) (ρS n * d₁) (X₁ ω))
          (sinrFrac (ρR n * c₂) (ρR n * d₂) (X₂ ω))) l (𝓝 η) :=
      ((tendsto_sinrFrac_mul_atTop hd₁ h1).comp hρS).min
        ((tendsto_sinrFrac_mul_atTop hd₂ h2).comp hρR)
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 / 2) * Real.logb 2 (1 + x)) η :=
      ContinuousAt.mul continuousAt_const
        ((Real.continuousAt_logb (by linarith)).comp (continuousAt_const.add continuousAt_id))
    refine (hcont.tendsto.comp hmin_lim).congr' ?_
    filter_upwards [hρS (eventually_gt_atTop (0 : ℝ)), hρR (eventually_gt_atTop (0 : ℝ))] with
      n hSn hRn
    exact (achievableRate_eq_half_logb_one_add_min
      (sinrFrac_nonneg (mul_nonneg hSn.le hc₁.le) (mul_nonneg hSn.le hd₁.le) h1.le)
      (sinrFrac_nonneg (mul_nonneg hRn.le hc₂.le) (mul_nonneg hRn.le hd₂.le) h2.le)).symm
  simpa only [integral_const, probReal_univ, one_smul] using
    tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ B)
      hmeas hbound (integrable_const B) hlim

/-- High-SNR asymptotic convergence of R-DFNOMA near user $D_1$'s ergodic capacity:
as $\rho_s, \rho_r \to \infty$, $C_1 \to \frac{1}{2}\log_2(1 + \eta_1)$ whenever $\Xi_1 > 0$. -/
theorem tendsto_ergodicCapacityR1_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) (hΞ₁ : 0 < p.Ξ₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop) :
    Tendsto (fun n ↦ ∫ ω, achievableRate1 (sinrR1Sr (ρS n) p.α₁ p.α₂ (proc.γSr ω))
      (sinrR1R1 (ρR n) p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P)
      l (𝓝 ((1 / 2) * Real.logb 2 (1 + etaR1 p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁))) := by
  simp_rw [rateR1_eq, mul_comm p.β₂ p.Ξ₁]; rw [etaR1_apply]
  exact tendsto_integral_achievableRate_sinrFrac_of_tendsto proc.law_γSr.aemeasurable
    proc.law_γR1.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR1)
    p.hα₁ p.hα₂ p.hβ₁ (mul_pos hΞ₁ p.hβ₂) hρS hρR

theorem tendsto_ergodicCapacityR1_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) (hΞ₁ : 0 < p.Ξ₁) :
    Tendsto (fun ρ : ℝ ↦ ∫ ω, achievableRate1 (sinrR1Sr ρ p.α₁ p.α₂ (proc.γSr ω))
      (sinrR1R1 ρ p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P)
      atTop (𝓝 ((1 / 2) * Real.logb 2 (1 + etaR1 p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁))) :=
  tendsto_ergodicCapacityR1_of_tendsto proc p hΞ₁ tendsto_id tendsto_id

/-- High-SNR asymptotic convergence of R-DFNOMA far user $D_2$'s ergodic capacity:
as $\rho_s, \rho_r \to \infty$, $C_2 \to \frac{1}{2}\log_2(1 + \eta_2)$ whenever $\Xi_r > 0$. -/
theorem tendsto_ergodicCapacityR2_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) (hΞR : 0 < p.ΞR)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop) :
    Tendsto (fun n ↦ ∫ ω, achievableRate2 (sinrR2Sr (ρS n) p.α₁ p.α₂ p.ΞR (proc.γSr ω))
      (sinrR2R2 (ρR n) p.β₁ p.β₂ (proc.γR2 ω)) ∂P)
      l (𝓝 ((1 / 2) * Real.logb 2 (1 + etaR2 p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR))) := by
  simp_rw [rateR2_eq, mul_comm p.α₁ p.ΞR]; rw [etaR2_apply]
  exact tendsto_integral_achievableRate_sinrFrac_of_tendsto proc.law_γSr.aemeasurable
    proc.law_γR2.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR2)
    p.hα₂ (mul_pos hΞR p.hα₁) p.hβ₂ p.hβ₁ hρS hρR

theorem tendsto_ergodicCapacityR2_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : RDFPowerAllocation) (hΞR : 0 < p.ΞR) :
    Tendsto (fun ρ : ℝ ↦ ∫ ω, achievableRate2 (sinrR2Sr ρ p.α₁ p.α₂ p.ΞR (proc.γSr ω))
      (sinrR2R2 ρ p.β₁ p.β₂ (proc.γR2 ω)) ∂P)
      atTop (𝓝 ((1 / 2) * Real.logb 2 (1 + etaR2 p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR))) :=
  tendsto_ergodicCapacityR2_of_tendsto proc p hΞR tendsto_id tendsto_id

theorem tendsto_ergodicCapacityC1_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : CDFPowerAllocation) (hΞR : 0 < p.ΞR) (hΞ₁ : 0 < p.Ξ₁)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop) :
    Tendsto (fun n ↦ ∫ ω, achievableRate1 (sinrC1Sr (ρS n) p.α₁Star p.α₂Star p.ΞR (proc.γSr ω))
      (sinrR1R1 (ρR n) p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) ∂P)
      l (𝓝 ((1 / 2) * Real.logb 2 (1 + etaC1 p.α₁Star p.α₂Star p.β₁ p.β₂ p.ΞR p.Ξ₁))) := by
  simp_rw [rateC1_eq, mul_comm p.α₂Star p.ΞR, mul_comm p.β₂ p.Ξ₁]; rw [etaC1_apply]
  exact tendsto_integral_achievableRate_sinrFrac_of_tendsto proc.law_γSr.aemeasurable
    proc.law_γR1.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR1)
    p.hα₁Star (mul_pos hΞR p.hα₂Star) p.hβ₁ (mul_pos hΞ₁ (cdf_hβ₂ p)) hρS hρR

theorem tendsto_ergodicCapacityC2_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    (p : CDFPowerAllocation)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρS ρR : ι → ℝ}
    (hρS : Tendsto ρS l atTop) (hρR : Tendsto ρR l atTop) :
    Tendsto (fun n ↦ ∫ ω, achievableRate2 (sinrC2Sr (ρS n) p.α₁Star p.α₂Star (proc.γSr ω))
      (sinrR2R2 (ρR n) p.β₁ p.β₂ (proc.γR2 ω)) ∂P)
      l (𝓝 ((1 / 2) * Real.logb 2 (1 + etaC2 p.α₁Star p.α₂Star p.β₁ p.β₂))) := by
  simp_rw [rateC2_eq]; rw [etaC2_apply]
  exact tendsto_integral_achievableRate_sinrFrac_of_tendsto proc.law_γSr.aemeasurable
    proc.law_γR2.aemeasurable (ae_pos_exp proc.law_γSr) (ae_pos_exp proc.law_γR2)
    p.hα₂Star p.hα₁Star (cdf_hβ₂ p) p.hβ₁ hρS hρR

/-! ### 4. Layer-cake tail-integral representation of $\mathbb{E}[\log(1 + Z)]$ -/

/-- Layer-cake and exponential substitution identity for $\mathbb{E}[\log(1 + Z)]$:
$\mathbb{E}[\log(1 + Z)] = \int_0^\infty \frac{\mathbb{P}(Z > t)}{1 + t}\,dt$. -/
theorem integral_log_one_add_eq_integral_Ioi_measureReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_int : Integrable (fun ω ↦ Real.log (1 + Z ω)) P) :
    ∫ ω, Real.log (1 + Z ω) ∂P = ∫ t in Ioi (0 : ℝ), P.real {ω | t < Z ω} / (1 + t) := by
  have hlog_nn : 0 ≤ᵐ[P] fun ω ↦ Real.log (1 + Z ω) := by
    filter_upwards [hZ_nn] with ω hω
    simp only [Pi.zero_apply] at hω
    exact Real.log_nonneg (by linarith)
  rw [hZ_int.integral_eq_integral_meas_lt hlog_nn]
  have hevent : ∀ u : ℝ,
      P.real {ω | u < Real.log (1 + Z ω)} = P.real {ω | Real.exp u - 1 < Z ω} := by
    intro u
    refine measureReal_congr ?_
    filter_upwards [hZ_nn] with ω hω
    simp only [Pi.zero_apply] at hω
    have hpos : 0 < 1 + Z ω := by linarith
    exact ⟨fun h ↦ by linarith [(Real.lt_log_iff_exp_lt hpos).mp h],
      fun h ↦ (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)⟩
  have himg : (fun u : ℝ ↦ Real.exp u - 1) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      linarith [Real.one_lt_exp_iff.mpr hu]
    · intro ht
      refine ⟨Real.log (1 + t), Real.log_pos (by linarith), ?_⟩
      rw [Real.exp_log (by linarith)]
      ring
  have hcov :
      ∫ t in Ioi (0 : ℝ), P.real {ω | t < Z ω} / (1 + t) =
      ∫ u in Ioi (0 : ℝ), P.real {ω | Real.exp u - 1 < Z ω} := by
    conv_lhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((Real.hasDerivAt_exp u).sub_const 1).hasDerivWithinAt)
      (fun u _ v _ huv ↦ Real.exp_injective (by linarith))]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos u)]
    have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hadd : 1 + (Real.exp u - 1) = Real.exp u := by ring
    rw [hadd, mul_div_cancel₀ _ hexp]
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hevent u

/-- Truncated layer-cake representation on $(0, M)$ when $\mathbb{P}(Z > t) = 0$ for all
$t \ge M$. -/
theorem integral_log_one_add_eq_integral_Ioo_measureReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {M : ℝ}
    (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_int : Integrable (fun ω ↦ Real.log (1 + Z ω)) P)
    (hZ_zero : ∀ t, M ≤ t → P.real {ω | t < Z ω} = 0) :
    ∫ ω, Real.log (1 + Z ω) ∂P = ∫ t in Ioo (0 : ℝ) M, P.real {ω | t < Z ω} / (1 + t) := by
  rw [integral_log_one_add_eq_integral_Ioi_measureReal_lt hZ_nn hZ_int]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self ?_
  rintro t ⟨ht0, hnot⟩
  have hle : M ≤ t := by
    by_contra hlt
    push Not at hlt
    exact hnot ⟨ht0, hlt⟩
  rw [hZ_zero t hle, zero_div]

private lemma integrable_log_one_add_min_sinrFrac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX₁_nn : 0 ≤ᵐ[P] X₁) (hX₂_nn : 0 ≤ᵐ[P] X₂)
    {a₁ b₁ a₂ b₂ M : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hM : ∀ᵐ ω ∂P, min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) ≤ M) :
    Integrable (fun ω ↦ Real.log (1 + min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)))) P := by
  have hrate := integrable_achievableRate_sinrFrac_of_le hX₁ hX₂ hX₁_nn hX₂_nn ha₁ hb₁ ha₂ hb₂ hM
  have heq :
      (fun ω ↦ Real.log (1 + min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)))) =ᵐ[P]
      fun ω ↦ (2 * Real.log 2) *
        achievableRate (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω)) := by
    filter_upwards [hX₁_nn, hX₂_nn] with ω h1 h2
    rw [achievableRate_eq_half_log_div_log_two
      (sinrFrac_nonneg ha₁ hb₁ h1) (sinrFrac_nonneg ha₂ hb₂ h2)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  exact (hrate.const_mul (2 * Real.log 2)).congr heq.symm

private lemma integral_achievableRate_sinrFrac_eq_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hindep : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (expMeasure σ₁Sq⁻¹) P) (hX₂ : HasLaw X₂ (expMeasure σ₂Sq⁻¹) P)
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq)
    {ρS ρR c₁ d₁ c₂ d₂ M : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR)
    (hc₁ : 0 < c₁) (hd₁ : 0 ≤ d₁) (hc₂ : 0 < c₂) (hd₂ : 0 ≤ d₂)
    (hM_ub : ∀ z, M ≤ z → (0 < d₁ ∧ c₁ / d₁ ≤ z) ∨ (0 < d₂ ∧ c₂ / d₂ ≤ z))
    (hM_lt : ∀ z, z < M → 0 < c₁ - d₁ * z ∧ 0 < c₂ - d₂ * z) :
    ∫ ω, achievableRate
        (sinrFrac (ρS * c₁) (ρS * d₁) (X₁ ω))
        (sinrFrac (ρR * c₂) (ρR * d₂) (X₂ ω)) ∂P =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 M,
          Real.exp (-z / ((c₁ - d₁ * z) * ρS * σ₁Sq) -
            z / ((c₂ - d₂ * z) * ρR * σ₂Sq)) / (1 + z) := by
  let a₁ := ρS * c₁; let b₁ := ρS * d₁; let a₂ := ρR * c₂; let b₂ := ρR * d₂
  let Z : Ω → ℝ := fun ω ↦ min (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))
  have hae1 := ae_pos_exp hX₁; have hae2 := ae_pos_exp hX₂
  have hZ_nn : 0 ≤ᵐ[P] Z := by
    filter_upwards [hae1, hae2] with ω h1 h2
    exact le_min (sinrFrac_nonneg (mul_nonneg hρS.le hc₁.le) (mul_nonneg hρS.le hd₁) h1.le)
      (sinrFrac_nonneg (mul_nonneg hρR.le hc₂.le) (mul_nonneg hρR.le hd₂) h2.le)
  have hZ_le : ∀ᵐ ω ∂P, Z ω ≤ M := by
    filter_upwards [hae1, hae2] with ω h1 h2
    by_contra hnot; push Not at hnot
    rcases hM_ub (Z ω) hnot.le with ⟨hd₁p, hz1⟩ | ⟨hd₂p, hz2⟩
    · have hs1 : sinrFrac a₁ b₁ (X₁ ω) < c₁ / d₁ := by
        rw [← mul_div_mul_left c₁ d₁ hρS.ne']
        exact sinrFrac_lt_div (mul_pos hρS hc₁) (mul_pos hρS hd₁p) h1.le
      exact not_lt.mpr hz1 (lt_of_le_of_lt (min_le_left _ _) hs1)
    · have hs2 : sinrFrac a₂ b₂ (X₂ ω) < c₂ / d₂ := by
        rw [← mul_div_mul_left c₂ d₂ hρR.ne']
        exact sinrFrac_lt_div (mul_pos hρR hc₂) (mul_pos hρR hd₂p) h2.le
      exact not_lt.mpr hz2 (lt_of_le_of_lt (min_le_right _ _) hs2)
  have hZ_int := integrable_log_one_add_min_sinrFrac hX₁.aemeasurable hX₂.aemeasurable
    (hae1.mono fun _ h ↦ h.le) (hae2.mono fun _ h ↦ h.le)
    (mul_nonneg hρS.le hc₁.le) (mul_nonneg hρS.le hd₁)
    (mul_nonneg hρR.le hc₂.le) (mul_nonneg hρR.le hd₂) hZ_le
  have hZ_zero : ∀ z, M ≤ z → P.real {ω | z < Z ω} = 0 := by
    intro z hz
    rcases hM_ub z hz with ⟨hd₁p, hz1⟩ | ⟨hd₂p, hz2⟩
    · refine tailProb_min_sinrFrac_eq_zero_of_ge hX₁ hX₂
        (mul_pos hρS hc₁) (mul_pos hρR hc₂) (Or.inl ⟨mul_pos hρS hd₁p, ?_⟩)
      rwa [mul_div_mul_left c₁ d₁ hρS.ne']
    · refine tailProb_min_sinrFrac_eq_zero_of_ge hX₁ hX₂
        (mul_pos hρS hc₁) (mul_pos hρR hc₂) (Or.inr ⟨mul_pos hρR hd₂p, ?_⟩)
      rwa [mul_div_mul_left c₂ d₂ hρR.ne']
  have hrate_eq :
      (fun ω ↦ achievableRate (sinrFrac a₁ b₁ (X₁ ω)) (sinrFrac a₂ b₂ (X₂ ω))) =ᵐ[P]
      fun ω ↦ (1 / (2 * Real.log 2)) * Real.log (1 + Z ω) := by
    filter_upwards [hae1, hae2] with ω h1 h2
    rw [achievableRate_eq_half_log_div_log_two
      (sinrFrac_nonneg (mul_nonneg hρS.le hc₁.le) (mul_nonneg hρS.le hd₁) h1.le)
      (sinrFrac_nonneg (mul_nonneg hρR.le hc₂.le) (mul_nonneg hρR.le hd₂) h2.le)]
    dsimp [Z]; ring
  rw [integral_congr_ae hrate_eq, integral_const_mul,
    integral_log_one_add_eq_integral_Ioo_measureReal_lt hZ_nn hZ_int hZ_zero]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have ⟨hab1, hab2⟩ := hM_lt z hz.2
  have hab1' : 0 < a₁ - b₁ * z := by
    have heq : a₁ - b₁ * z = ρS * (c₁ - d₁ * z) := by dsimp [a₁, b₁]; ring
    rw [heq]; exact mul_pos hρS hab1
  have hab2' : 0 < a₂ - b₂ * z := by
    have heq : a₂ - b₂ * z = ρR * (c₂ - d₂ * z) := by dsimp [a₂, b₂]; ring
    rw [heq]; exact mul_pos hρR hab2
  congr 1
  rw [tailProb_min_sinrFrac hindep hX₁ hX₂ hσ₁ hσ₂
    (mul_nonneg hρS.le hd₁) (mul_nonneg hρR.le hd₂) hz.1.le hab1' hab2']
  have heq1 : (a₁ - b₁ * z) * σ₁Sq = (c₁ - d₁ * z) * ρS * σ₁Sq := by dsimp [a₁, b₁]; ring
  have heq2 : (a₂ - b₂ * z) * σ₂Sq = (c₂ - d₂ * z) * ρR * σ₂Sq := by dsimp [a₂, b₂]; ring
  rw [heq1, heq2]

/-! ### 5. Exact single-integral representations of ergodic capacity -/

/-- Closed-form single-integral representation of R-DFNOMA near user $D_1$'s ergodic capacity:
$C_1 = \frac{1}{2 \ln 2} \int_0^{\eta_1}
\frac{\exp\left(-\frac{z}{(\alpha_1 - \alpha_2 z)\rho_s \sigma_{s,r}^2}
- \frac{z}{(\beta_1 - \beta_2 \Xi_1 z)\rho_r \sigma_{r,1}^2}\right)}{1 + z}\,dz$
(with upper limit $\alpha_1 / \alpha_2$ when $\Xi_1 = 0$). -/
@[expose] def ecIntegralR1 (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∫ z in Ioo 0 (ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁),
      Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) -
        z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z)

theorem ecIntegralR1_def (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ) :
    ecIntegralR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁),
          Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) -
            z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

@[simp]
theorem ecIntegralR1_apply (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ) :
    ecIntegralR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁),
          Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) -
            z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

/-- Closed-form single-integral representation of R-DFNOMA far user $D_2$'s ergodic capacity:
$C_2 = \frac{1}{2 \ln 2} \int_0^{\eta_2}
\frac{\exp\left(-\frac{z}{(\alpha_2 - \alpha_1 \Xi_r z)\rho_s \sigma_{s,r}^2}
- \frac{z}{(\beta_2 - \beta_1 z)\rho_r \sigma_{r,2}^2}\right)}{1 + z}\,dz$
(with upper limit $\beta_2 / \beta_1$ when $\Xi_r = 0$). -/
@[expose] def ecIntegralR2 (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∫ z in Ioo 0 (ecUpperR2 α₁ α₂ β₁ β₂ ΞR),
      Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) -
        z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z)

theorem ecIntegralR2_def (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ) :
    ecIntegralR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperR2 α₁ α₂ β₁ β₂ ΞR),
          Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) -
            z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

@[simp]
theorem ecIntegralR2_apply (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ) :
    ecIntegralR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperR2 α₁ α₂ β₁ β₂ ΞR),
          Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) -
            z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

/-- Closed-form single-integral representation of C-DFNOMA near user $D_1$'s ergodic capacity
when at least one node experiences imperfect SIC ($\Xi_r > 0$ or $\Xi_1 > 0$). -/
@[expose] def ecIntegralC1 (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∫ z in Ioo 0 (ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁),
      Real.exp (-z / ((α₁Star - α₂Star * ΞR * z) * ρS * σSqSr) -
        z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z)

theorem ecIntegralC1_def (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 : ℝ) :
    ecIntegralC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁),
          Real.exp (-z / ((α₁Star - α₂Star * ΞR * z) * ρS * σSqSr) -
            z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

@[simp]
theorem ecIntegralC1_apply (ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 : ℝ) :
    ecIntegralC1 ρS ρR α₁Star α₂Star β₁ β₂ ΞR Ξ₁ σSqSr σSqR1 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (ecUpperC1 α₁Star α₂Star β₁ β₂ ΞR Ξ₁),
          Real.exp (-z / ((α₁Star - α₂Star * ΞR * z) * ρS * σSqSr) -
            z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

/-- Closed-form single-integral representation of C-DFNOMA far user $D_2$'s ergodic capacity. -/
@[expose] def ecIntegralC2 (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    ∫ z in Ioo 0 (etaC2 α₁Star α₂Star β₁ β₂),
      Real.exp (-z / ((α₂Star - α₁Star * z) * ρS * σSqSr) -
        z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z)

theorem ecIntegralC2_def (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) :
    ecIntegralC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (etaC2 α₁Star α₂Star β₁ β₂),
          Real.exp (-z / ((α₂Star - α₁Star * z) * ρS * σSqSr) -
            z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

@[simp]
theorem ecIntegralC2_apply (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) :
    ecIntegralC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 =
      (1 / (2 * Real.log 2)) *
        ∫ z in Ioo 0 (etaC2 α₁Star α₂Star β₁ β₂),
          Real.exp (-z / ((α₂Star - α₁Star * z) * ρS * σSqSr) -
            z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

/-- Exact single-integral representation of R-DFNOMA near user $D_1$'s ergodic capacity. -/
theorem ergodicCapacityR1_eq_ecIntegralR1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR1 P proc p =
      ecIntegralR1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1 := by
  rw [ergodicCapacityR1_apply, ecIntegralR1_apply]; simp_rw [rateR1_eq]
  refine integral_achievableRate_sinrFrac_eq_Ioo proc.indep_γSr_γR1 proc.law_γSr proc.law_γR1
    g.σSqSr_pos g.σSqR1_pos g.hρS g.hρR p.hα₁ p.hα₂.le p.hβ₁
    (mul_nonneg p.hβ₂.le p.hΞ₁_nonneg) ?_
    (fun z hz ↦ sub_mul_pos_of_lt_ecUpperR1 p.hα₂ p.hβ₁ p.hβ₂ p.hΞ₁_nonneg hz)
  intro z hz
  by_cases h0 : p.Ξ₁ = 0
  · rw [ecUpperR1_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hz
    exact Or.inl ⟨p.hα₂, hz⟩
  · have hΞ₁p : 0 < p.Ξ₁ := lt_of_le_of_ne p.hΞ₁_nonneg (Ne.symm h0)
    rw [ecUpperR1_of_pos hΞ₁p, etaR1_apply, min_le_iff] at hz
    rcases hz with hz1 | hz2
    · exact Or.inl ⟨p.hα₂, hz1⟩
    · refine Or.inr ⟨mul_pos p.hβ₂ hΞ₁p, ?_⟩
      rwa [mul_comm p.Ξ₁ p.β₂] at hz2

/-- Exact single-integral representation of R-DFNOMA far user $D_2$'s ergodic capacity. -/
theorem ergodicCapacityR2_eq_ecIntegralR2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : RDFPowerAllocation) :
    ergodicCapacityR2 P proc p =
      ecIntegralR2 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR g.σSqSr g.σSqR2 := by
  rw [ergodicCapacityR2_apply, ecIntegralR2_apply]; simp_rw [rateR2_eq]
  refine integral_achievableRate_sinrFrac_eq_Ioo proc.indep_γSr_γR2 proc.law_γSr proc.law_γR2
    g.σSqSr_pos g.σSqR2_pos g.hρS g.hρR p.hα₂ (mul_nonneg p.hα₁.le p.hΞR_nonneg)
    p.hβ₂ p.hβ₁.le ?_
    (fun z hz ↦ sub_mul_pos_of_lt_ecUpperR2 p.hα₁ p.hα₂ p.hβ₁ p.hΞR_nonneg hz)
  intro z hz
  by_cases h0 : p.ΞR = 0
  · rw [ecUpperR2_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hz
    exact Or.inr ⟨p.hβ₁, hz⟩
  · have hΞRp : 0 < p.ΞR := lt_of_le_of_ne p.hΞR_nonneg (Ne.symm h0)
    rw [ecUpperR2_of_pos hΞRp, etaR2_apply, min_le_iff] at hz
    rcases hz with hz1 | hz2
    · refine Or.inl ⟨mul_pos p.hα₁ hΞRp, ?_⟩
      rwa [mul_comm p.ΞR p.α₁] at hz1
    · exact Or.inr ⟨p.hβ₁, hz2⟩

/-- Exact single-integral representation of C-DFNOMA near user $D_1$'s ergodic capacity
when at least one node experiences imperfect SIC ($\Xi_r > 0$ or $\Xi_1 > 0$). -/
theorem ergodicCapacityC1_eq_ecIntegralC1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) (hpos : 0 < p.ΞR ∨ 0 < p.Ξ₁) :
    ergodicCapacityC1 P proc p =
      ecIntegralC1 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ p.ΞR p.Ξ₁ g.σSqSr g.σSqR1 := by
  rw [ergodicCapacityC1_apply, ecIntegralC1_apply]; simp_rw [rateC1_eq]
  refine integral_achievableRate_sinrFrac_eq_Ioo proc.indep_γSr_γR1 proc.law_γSr proc.law_γR1
    g.σSqSr_pos g.σSqR1_pos g.hρS g.hρR p.hα₁Star
    (mul_nonneg p.hα₂Star.le p.hΞR_nonneg) p.hβ₁ (mul_nonneg (cdf_hβ₂ p).le p.hΞ₁_nonneg) ?_
    (fun z hz ↦ sub_mul_pos_of_lt_ecUpperC1 p.hα₁Star p.hα₂Star p.hβ₁ (cdf_hβ₂ p)
      p.hΞR_nonneg p.hΞ₁_nonneg hpos hz)
  intro z hz
  by_cases h0R : p.ΞR = 0
  · have h1p : 0 < p.Ξ₁ := hpos.resolve_left (by linarith)
    rw [ecUpperC1_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0R h] at hz
    refine Or.inr ⟨mul_pos (cdf_hβ₂ p) h1p, ?_⟩
    rwa [mul_comm p.Ξ₁ p.β₂] at hz
  · have hRp : 0 < p.ΞR := lt_of_le_of_ne p.hΞR_nonneg (Ne.symm h0R)
    by_cases h01 : p.Ξ₁ = 0
    · rw [ecUpperC1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0R,
        ite_eq_left_iff.mpr fun h ↦ absurd h01 h] at hz
      refine Or.inl ⟨mul_pos p.hα₂Star hRp, ?_⟩
      rwa [mul_comm p.ΞR p.α₂Star] at hz
    · have h1p : 0 < p.Ξ₁ := lt_of_le_of_ne p.hΞ₁_nonneg (Ne.symm h01)
      rw [ecUpperC1_of_pos hRp h1p, etaC1_apply, min_le_iff] at hz
      rcases hz with hz1 | hz2
      · refine Or.inl ⟨mul_pos p.hα₂Star hRp, ?_⟩
        rwa [mul_comm p.ΞR p.α₂Star] at hz1
      · refine Or.inr ⟨mul_pos (cdf_hβ₂ p) h1p, ?_⟩
        rwa [mul_comm p.Ξ₁ p.β₂] at hz2

/-- Exact single-integral representation of C-DFNOMA far user $D_2$'s ergodic capacity. -/
theorem ergodicCapacityC2_eq_ecIntegralC2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : RelayLinkGeometry}
    (proc : RelayFadingProcess Ω P g) (p : CDFPowerAllocation) :
    ergodicCapacityC2 P proc p =
      ecIntegralC2 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ g.σSqSr g.σSqR2 := by
  rw [ergodicCapacityC2_apply, ecIntegralC2_apply]; simp_rw [rateC2_eq]
  refine integral_achievableRate_sinrFrac_eq_Ioo proc.indep_γSr_γR2 proc.law_γSr proc.law_γR2
    g.σSqSr_pos g.σSqR2_pos g.hρS g.hρR p.hα₂Star p.hα₁Star.le (cdf_hβ₂ p) p.hβ₁.le ?_ ?_
  · intro z hz
    rw [etaC2_apply, min_le_iff] at hz
    rcases hz with hz1 | hz2
    · exact Or.inl ⟨p.hα₁Star, hz1⟩
    · exact Or.inr ⟨p.hβ₁, hz2⟩
  · intro z hz
    rw [etaC2_apply, lt_min_iff, lt_div_iff₀ p.hα₁Star, lt_div_iff₀ p.hβ₁] at hz
    exact ⟨by linarith, by linarith⟩

/-! ### 6. Positivity, SNR monotonicity, and imperfect-SIC antitonicity -/

private lemma integrableOn_ecIntegrand_Ioo {f₁ f₂ : ℝ → ℝ} {M : ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_pos : ∀ z ∈ Ioo 0 M, 0 < f₁ z) (hf₂_pos : ∀ z ∈ Ioo 0 M, 0 < f₂ z) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z / f₁ z - z / f₂ z) / (1 + z)) (Ioo 0 M) volume := by
  by_cases hM : 0 < M
  · have hmeas : Measurable (fun z : ℝ ↦ Real.exp (-z / f₁ z - z / f₂ z) / (1 + z)) := by fun_prop
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h1, one_mul]
    have hnonpos : -z / f₁ z - z / f₂ z ≤ 0 := by
      have h1' : 0 ≤ z / f₁ z := div_nonneg hz.1.le (hf₁_pos z hz).le
      have h2' : 0 ≤ z / f₂ z := div_nonneg hz.1.le (hf₂_pos z hz).le
      rw [neg_div]; linarith
    linarith [Real.exp_le_one_iff.mpr hnonpos, hz.1]
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty

private lemma setIntegral_exp_div_one_add_pos {f₁ f₂ : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_pos : ∀ z ∈ Ioo 0 M, 0 < f₁ z) (hf₂_pos : ∀ z ∈ Ioo 0 M, 0 < f₂ z) :
    0 < ∫ z in Ioo 0 M, Real.exp (-z / f₁ z - z / f₂ z) / (1 + z) := by
  have hint := integrableOn_ecIntegrand_Ioo hf₁_meas hf₂_meas hf₁_pos hf₂_pos
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 M)]
      fun z : ℝ ↦ Real.exp (-z / f₁ z - z / f₂ z) / (1 + z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hM])
    (measure_mono fun z hz ↦ ⟨?_, hz⟩)
  rw [Function.mem_support]
  have h1 : 0 < 1 + z := by linarith [hz.1]
  positivity

private lemma setIntegral_ecIntegrand_mono {f₁a f₂a f₁b f₂b : ℝ → ℝ} {Ma Mb : ℝ}
    (hf₁a_meas : Measurable f₁a) (hf₂a_meas : Measurable f₂a)
    (hf₁a_pos : ∀ z ∈ Ioo 0 Ma, 0 < f₁a z) (hf₂a_pos : ∀ z ∈ Ioo 0 Ma, 0 < f₂a z)
    (hf₁b_meas : Measurable f₁b) (hf₂b_meas : Measurable f₂b)
    (hf₁b_pos : ∀ z ∈ Ioo 0 Mb, 0 < f₁b z) (hf₂b_pos : ∀ z ∈ Ioo 0 Mb, 0 < f₂b z)
    (hM : Mb ≤ Ma)
    (hf₁_le : ∀ z ∈ Ioo 0 Mb, f₁b z ≤ f₁a z)
    (hf₂_le : ∀ z ∈ Ioo 0 Mb, f₂b z ≤ f₂a z) :
    ∫ z in Ioo 0 Mb, Real.exp (-z / f₁b z - z / f₂b z) / (1 + z) ≤
      ∫ z in Ioo 0 Ma, Real.exp (-z / f₁a z - z / f₂a z) / (1 + z) := by
  have hint_a := integrableOn_ecIntegrand_Ioo hf₁a_meas hf₂a_meas hf₁a_pos hf₂a_pos
  have hint_b := integrableOn_ecIntegrand_Ioo hf₁b_meas hf₂b_meas hf₁b_pos hf₂b_pos
  refine le_trans ?_
    (setIntegral_mono_set hint_a ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hM)))
  · refine setIntegral_mono_on hint_b (hint_a.mono_set (Ioo_subset_Ioo_right hM))
      measurableSet_Ioo fun z hz ↦ ?_
    have hterm1 := div_le_div_of_nonneg_left hz.1.le (hf₁b_pos z hz) (hf₁_le z hz)
    have hterm2 := div_le_div_of_nonneg_left hz.1.le (hf₂b_pos z hz) (hf₂_le z hz)
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith [hz.1])
    simp only [neg_div]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    positivity

private lemma setIntegral_ecR1_mono
    {ρSa ρRa α₁a α₂a β₁a β₂a Ξ₁a σSqSra σSqR1a ρSb ρRb α₁b α₂b β₁b β₂b Ξ₁b σSqSrb σSqR1b : ℝ}
    (hρSa : 0 < ρSa) (hρRa : 0 < ρRa) (hα₂a : 0 < α₂a) (hβ₁a : 0 < β₁a) (hβ₂a : 0 < β₂a)
    (hΞ₁a : 0 ≤ Ξ₁a) (hσSra : 0 < σSqSra) (hσR1a : 0 < σSqR1a)
    (hρSb : 0 < ρSb) (hρRb : 0 < ρRb) (hα₂b : 0 < α₂b) (hβ₁b : 0 < β₁b) (hβ₂b : 0 < β₂b)
    (hΞ₁b : 0 ≤ Ξ₁b) (hσSrb : 0 < σSqSrb) (hσR1b : 0 < σSqR1b)
    (hU : ecUpperR1 α₁b α₂b β₁b β₂b Ξ₁b ≤ ecUpperR1 α₁a α₂a β₁a β₂a Ξ₁a)
    (h1_le : ∀ z ∈ Ioo 0 (ecUpperR1 α₁b α₂b β₁b β₂b Ξ₁b),
      (α₁b - α₂b * z) * ρSb * σSqSrb ≤ (α₁a - α₂a * z) * ρSa * σSqSra)
    (h2_le : ∀ z ∈ Ioo 0 (ecUpperR1 α₁b α₂b β₁b β₂b Ξ₁b),
      (β₁b - β₂b * Ξ₁b * z) * ρRb * σSqR1b ≤ (β₁a - β₂a * Ξ₁a * z) * ρRa * σSqR1a) :
    ecIntegralR1 ρSb ρRb α₁b α₂b β₁b β₂b Ξ₁b σSqSrb σSqR1b ≤
      ecIntegralR1 ρSa ρRa α₁a α₂a β₁a β₂a Ξ₁a σSqSra σSqR1a := by
  rw [ecIntegralR1_apply, ecIntegralR1_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_le_mul_of_nonneg_left (setIntegral_ecIntegrand_mono
    (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂a hβ₁a hβ₂a hΞ₁a hz.2).1 hρSa)
      hσSra)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂a hβ₁a hβ₂a hΞ₁a hz.2).2 hρRa)
      hσR1a)
    (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂b hβ₁b hβ₂b hΞ₁b hz.2).1 hρSb)
      hσSrb)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂b hβ₁b hβ₂b hΞ₁b hz.2).2 hρRb)
      hσR1b)
    hU h1_le h2_le) (by positivity)

private lemma setIntegral_ecR2_mono
    {ρSa ρRa α₁a α₂a β₁a β₂a ΞRa σSqSra σSqR2a ρSb ρRb α₁b α₂b β₁b β₂b ΞRb σSqSrb σSqR2b : ℝ}
    (hρSa : 0 < ρSa) (hρRa : 0 < ρRa) (hα₁a : 0 < α₁a) (hα₂a : 0 < α₂a) (hβ₁a : 0 < β₁a)
    (hΞRa : 0 ≤ ΞRa) (hσSra : 0 < σSqSra) (hσR2a : 0 < σSqR2a)
    (hρSb : 0 < ρSb) (hρRb : 0 < ρRb) (hα₁b : 0 < α₁b) (hα₂b : 0 < α₂b) (hβ₁b : 0 < β₁b)
    (hΞRb : 0 ≤ ΞRb) (hσSrb : 0 < σSqSrb) (hσR2b : 0 < σSqR2b)
    (hU : ecUpperR2 α₁b α₂b β₁b β₂b ΞRb ≤ ecUpperR2 α₁a α₂a β₁a β₂a ΞRa)
    (h1_le : ∀ z ∈ Ioo 0 (ecUpperR2 α₁b α₂b β₁b β₂b ΞRb),
      (α₂b - α₁b * ΞRb * z) * ρSb * σSqSrb ≤ (α₂a - α₁a * ΞRa * z) * ρSa * σSqSra)
    (h2_le : ∀ z ∈ Ioo 0 (ecUpperR2 α₁b α₂b β₁b β₂b ΞRb),
      (β₂b - β₁b * z) * ρRb * σSqR2b ≤ (β₂a - β₁a * z) * ρRa * σSqR2a) :
    ecIntegralR2 ρSb ρRb α₁b α₂b β₁b β₂b ΞRb σSqSrb σSqR2b ≤
      ecIntegralR2 ρSa ρRa α₁a α₂a β₁a β₂a ΞRa σSqSra σSqR2a := by
  rw [ecIntegralR2_apply, ecIntegralR2_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_le_mul_of_nonneg_left (setIntegral_ecIntegrand_mono
    (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁a hα₂a hβ₁a hΞRa hz.2).1 hρSa)
      hσSra)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁a hα₂a hβ₁a hΞRa hz.2).2 hρRa)
      hσR2a)
    (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁b hα₂b hβ₁b hΞRb hz.2).1 hρSb)
      hσSrb)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁b hα₂b hβ₁b hΞRb hz.2).2 hρRb)
      hσR2b)
    hU h1_le h2_le) (by positivity)

/-- Strict positivity of R-DFNOMA near user $D_1$'s ergodic capacity integral `ecIntegralR1`. -/
theorem ecIntegralR1_pos {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 ≤ Ξ₁) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    0 < ecIntegralR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 := by
  rw [ecIntegralR1_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_pos (by positivity) (setIntegral_exp_div_one_add_pos
    (ecUpperR1_pos hα₁ hα₂ hβ₁ hβ₂ hΞ₁) (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂ hβ₁ hβ₂ hΞ₁ hz.2).1 hρS) hσSr)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR1 hα₂ hβ₁ hβ₂ hΞ₁ hz.2).2 hρR) hσR1))

/-- Strict positivity of R-DFNOMA far user $D_2$'s ergodic capacity integral `ecIntegralR2`. -/
theorem ecIntegralR2_pos {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞR : 0 ≤ ΞR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    0 < ecIntegralR2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 := by
  rw [ecIntegralR2_apply]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_pos (by positivity) (setIntegral_exp_div_one_add_pos
    (ecUpperR2_pos hα₁ hα₂ hβ₁ hβ₂ hΞR) (by fun_prop) (by fun_prop)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁ hα₂ hβ₁ hΞR hz.2).1 hρS) hσSr)
    (fun z hz ↦ mul_pos (mul_pos (sub_mul_pos_of_lt_ecUpperR2 hα₁ hα₂ hβ₁ hΞR hz.2).2 hρR) hσR2))

/-- Monotonicity of `ecIntegralR1` with respect to source and relay SNRs $\rho_s, \rho_r$. -/
theorem ecIntegralR1_mono_snr {ρS₁ ρS₂ ρR₁ ρR₂ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ}
    (hρS₁ : 0 < ρS₁) (hρS : ρS₁ ≤ ρS₂) (hρR₁ : 0 < ρR₁) (hρR : ρR₁ ≤ ρR₂)
    (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁ : 0 ≤ Ξ₁)
    (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    ecIntegralR1 ρS₁ ρR₁ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 ≤
      ecIntegralR1 ρS₂ ρR₂ α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 :=
  setIntegral_ecR1_mono (lt_of_lt_of_le hρS₁ hρS) (lt_of_lt_of_le hρR₁ hρR)
    hα₂ hβ₁ hβ₂ hΞ₁ hσSr hσR1 hρS₁ hρR₁ hα₂ hβ₁ hβ₂ hΞ₁ hσSr hσR1 le_rfl
    (fun _ hz ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρS
      (sub_mul_pos_of_lt_ecUpperR1 hα₂ hβ₁ hβ₂ hΞ₁ hz.2).1.le) hσSr.le)
    (fun _ hz ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρR
      (sub_mul_pos_of_lt_ecUpperR1 hα₂ hβ₁ hβ₂ hΞ₁ hz.2).2.le) hσR1.le)

/-- Monotonicity of `ecIntegralR2` with respect to source and relay SNRs $\rho_s, \rho_r$. -/
theorem ecIntegralR2_mono_snr {ρS₁ ρS₂ ρR₁ ρR₂ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ}
    (hρS₁ : 0 < ρS₁) (hρS : ρS₁ ≤ ρS₂) (hρR₁ : 0 < ρR₁) (hρR : ρR₁ ≤ ρR₂)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hΞR : 0 ≤ ΞR)
    (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    ecIntegralR2 ρS₁ ρR₁ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 ≤
      ecIntegralR2 ρS₂ ρR₂ α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 :=
  setIntegral_ecR2_mono (lt_of_lt_of_le hρS₁ hρS) (lt_of_lt_of_le hρR₁ hρR)
    hα₁ hα₂ hβ₁ hΞR hσSr hσR2 hρS₁ hρR₁ hα₁ hα₂ hβ₁ hΞR hσSr hσR2 le_rfl
    (fun _ hz ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρS
      (sub_mul_pos_of_lt_ecUpperR2 hα₁ hα₂ hβ₁ hΞR hz.2).1.le) hσSr.le)
    (fun _ hz ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρR
      (sub_mul_pos_of_lt_ecUpperR2 hα₁ hα₂ hβ₁ hΞR hz.2).2.le) hσR2.le)

private lemma ecUpperR1_antitone_sic {α₁ α₂ β₁ β₂ Ξ₁a Ξ₁b : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁a : 0 ≤ Ξ₁a) (hΞ : Ξ₁a ≤ Ξ₁b) :
    ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁b ≤ ecUpperR1 α₁ α₂ β₁ β₂ Ξ₁a := by
  by_cases h0a : Ξ₁a = 0
  · rw [ecUpperR1_apply α₁ α₂ β₁ β₂ Ξ₁a, ite_eq_left_iff.mpr fun h ↦ absurd h0a h]
    by_cases h0b : Ξ₁b = 0
    · simp [ecUpperR1_apply, h0b]
    · rw [ecUpperR1_of_pos (lt_of_le_of_ne (le_trans hΞ₁a hΞ) (Ne.symm h0b)), etaR1_apply]
      exact min_le_left _ _
  · have hap : 0 < Ξ₁a := lt_of_le_of_ne hΞ₁a (Ne.symm h0a)
    rw [ecUpperR1_of_pos (lt_of_lt_of_le hap hΞ), ecUpperR1_of_pos hap, etaR1_apply, etaR1_apply]
    exact min_le_min le_rfl
      (div_le_div_of_nonneg_left hβ₁.le (mul_pos hap hβ₂) (mul_le_mul_of_nonneg_right hΞ hβ₂.le))

private lemma ecUpperR2_antitone_sic {α₁ α₂ β₁ β₂ ΞRa ΞRb : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΞRa : 0 ≤ ΞRa) (hΞ : ΞRa ≤ ΞRb) :
    ecUpperR2 α₁ α₂ β₁ β₂ ΞRb ≤ ecUpperR2 α₁ α₂ β₁ β₂ ΞRa := by
  by_cases h0a : ΞRa = 0
  · rw [ecUpperR2_apply α₁ α₂ β₁ β₂ ΞRa, ite_eq_left_iff.mpr fun h ↦ absurd h0a h]
    by_cases h0b : ΞRb = 0
    · simp [ecUpperR2_apply, h0b]
    · rw [ecUpperR2_of_pos (lt_of_le_of_ne (le_trans hΞRa hΞ) (Ne.symm h0b)), etaR2_apply]
      exact min_le_right _ _
  · have hap : 0 < ΞRa := lt_of_le_of_ne hΞRa (Ne.symm h0a)
    rw [ecUpperR2_of_pos (lt_of_lt_of_le hap hΞ), ecUpperR2_of_pos hap, etaR2_apply, etaR2_apply]
    exact min_le_min
      (div_le_div_of_nonneg_left hα₂.le (mul_pos hap hα₁) (mul_le_mul_of_nonneg_right hΞ hα₁.le))
      le_rfl

/-- Antitonicity of `ecIntegralR1` with respect to the destination imperfect-SIC factor $\Xi_1$:
larger $\Xi_1$ yields lower or equal ergodic capacity. -/
theorem ecIntegralR1_antitone_sic {ρS ρR α₁ α₂ β₁ β₂ Ξ₁a Ξ₁b σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hΞ₁a : 0 ≤ Ξ₁a) (hΞ : Ξ₁a ≤ Ξ₁b)
    (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    ecIntegralR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁b σSqSr σSqR1 ≤
      ecIntegralR1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁a σSqSr σSqR1 :=
  setIntegral_ecR1_mono hρS hρR hα₂ hβ₁ hβ₂ hΞ₁a hσSr hσR1
    hρS hρR hα₂ hβ₁ hβ₂ (le_trans hΞ₁a hΞ) hσSr hσR1
    (ecUpperR1_antitone_sic hβ₁ hβ₂ hΞ₁a hΞ) (fun _ _ ↦ le_rfl)
    (fun z hz ↦ by
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ hβ₂.le) hz.1.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρR.le) hσR1.le)

/-- Antitonicity of `ecIntegralR2` with respect to the relay imperfect-SIC factor $\Xi_r$:
larger $\Xi_r$ yields lower or equal ergodic capacity. -/
theorem ecIntegralR2_antitone_sic {ρS ρR α₁ α₂ β₁ β₂ ΞRa ΞRb σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₁ : 0 < β₁) (hΞRa : 0 ≤ ΞRa) (hΞ : ΞRa ≤ ΞRb)
    (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    ecIntegralR2 ρS ρR α₁ α₂ β₁ β₂ ΞRb σSqSr σSqR2 ≤
      ecIntegralR2 ρS ρR α₁ α₂ β₁ β₂ ΞRa σSqSr σSqR2 :=
  setIntegral_ecR2_mono hρS hρR hα₁ hα₂ hβ₁ hΞRa hσSr hσR2
    hρS hρR hα₁ hα₂ hβ₁ (le_trans hΞRa hΞ) hσSr hσR2
    (ecUpperR2_antitone_sic hα₁ hα₂ hΞRa hΞ)
    (fun z hz ↦ by
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ hα₁.le) hz.1.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρS.le) hσSr.le)
    (fun _ _ ↦ le_rfl)

end Papers.arxiv_2004_12353

end
