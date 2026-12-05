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

public import Papers.arxiv_2004_12353.BitErrorProbability
public import Papers.arxiv_2004_12353.ErgodicCapacity
public import Papers.arxiv_2004_12353.OutageProbability
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# User Fairness Indices and Scheme Comparisons for R-DFNOMA vs. C-DFNOMA

This module formalizes Section III.D and the analytical fairness and minimax dominance results of
Section IV of Ferdi Kara and Hakan Kaya, *Improved User Fairness in Decode-Forward Relaying
Non-orthogonal Multiple Access Schemes with Imperfect SIC* (`arXiv:2004.12353v1`), covering:

1. **Proportional fairness (PF) indices across all three KPIs**:
   $PF_c = C_1 / C_2$, $PF_o = P_1(\mathrm{out}) / P_2(\mathrm{out})$, and
   $PF_e = P_1(e) / P_2(e)$ (Eqs. (43)–(45)), reciprocal invariance under user exchange
   ($\kappa \leftrightarrow 1/\kappa$), and the symmetric fairness gap $\max\{\kappa, 1/\kappa\}$.
2. **Minimax worst-user performance metrics and scheme comparison objectives**:
   $C^{(m)} = \min\{C_1, C_2\}$,
   $P^{(m)}(\mathrm{out}) = \max\{P_1(\mathrm{out}), P_2(\mathrm{out})\}$,
   and $P^{(m)}(e) = \max\{P_1(e), P_2(e)\}$ together with the cross-scheme minimax objectives
   (Eqs. (46)–(47)).
3. **Analytical fairness and dominance theorems (Section IV)**:
   * **High-SNR capacity fairness and minimax equivalence**: under symmetric power allocation
     ($\beta_1 = \alpha_2, \beta_2 = \alpha_1$) and symmetric imperfect SIC ($\Xi_r = \Xi_1 = \Xi$),
     R-DFNOMA achieves exact high-SNR ceiling equality $\eta_1 = \eta_2$ ($PF_c \to 1$), whereas
     C-DFNOMA has $\eta_{1,\mathrm{C}} \ne \eta_{2,\mathrm{C}}$ whenever
     $\Xi \ne (\alpha_2/\alpha_1)^2$, while both schemes share the exact same minimax ceiling
     $\min\{\eta_1, \eta_2\} = \min\{\eta_{1,\mathrm{C}}, \eta_{2,\mathrm{C}}\}$.
   * **Finite-SNR outage ordering, worst-user dominance, and fairness superiority**: when
     $d_{s,r} > d_{r,1} = d_{r,2}$ ($\sigma_{s,r}^2 < \sigma_r^2$),
     $P_2^{(C)}(\mathrm{out}) < P_1^{(R)}(\mathrm{out}) < P_2^{(R)}(\mathrm{out}) <
     P_1^{(C)}(\mathrm{out})$, yielding strict worst-user outage reduction
     $P^{(R)}(\mathrm{out}) < P^{(C)}(\mathrm{out})$ and $PF_o^{(R)} < 1 < PF_o^{(C)}$.
   * **Finite-SNR ergodic capacity ordering and worst-user dominance**:
     $C_1^{(C)} < C_2^{(R)} < C_1^{(R)} < C_2^{(C)}$, establishing $1 < PF_c^{(R)}$,
     $PF_c^{(C)} < 1$, and strict worst-user capacity improvement
     $\min\{C_1^{(C)}, C_2^{(C)}\} < \min\{C_1^{(R)}, C_2^{(R)}\}$ at every finite SNR.
   * **Symmetric QPSK BEP fairness**: exact user BEP equality $P_{1,\mathrm{R}}^{(e2e)} =
     P_{2,\mathrm{R}}^{(e2e)}$ ($PF_e^{(R)} = 1$) across all SNRs under symmetric hop conditions.
4. **Non-vacuity parameter witness**: concrete instantiation on the paper's benchmark topology
   ($\mu = 10, \tau = 2, d_{s,r} = 5, d_{r,1} = d_{r,2} = 2, \alpha_1 = 4/5, \beta_1 = 1/5,
   \Xi = 1/10, \rho = 100$) jointly satisfying all theorem hypotheses.

## Main declarations

* `Papers.arxiv_2004_12353.pfIndex`, `Papers.arxiv_2004_12353.pfCapacity`,
  `Papers.arxiv_2004_12353.pfOutage`, `Papers.arxiv_2004_12353.pfError`,
  `Papers.arxiv_2004_12353.fairnessGap`: proportional fairness ratios and reciprocal gap.
* `Papers.arxiv_2004_12353.worstUserCapacity`, `Papers.arxiv_2004_12353.worstUserOutage`,
  `Papers.arxiv_2004_12353.worstUserError`, `Papers.arxiv_2004_12353.bestWorstUserCapacity`,
  `Papers.arxiv_2004_12353.bestWorstUserOutage`,
  `Papers.arxiv_2004_12353.bestWorstUserError`: minimax worst-user KPIs and scheme objectives.
* `Papers.arxiv_2004_12353.etaR1_eq_etaR2_of_symmetric_alloc`,
  `Papers.arxiv_2004_12353.pfCapacity_highSnr_R_eq_one`,
  `Papers.arxiv_2004_12353.min_etaR_eq_min_etaC`,
  `Papers.arxiv_2004_12353.outageFormula_chain_R_vs_C`,
  `Papers.arxiv_2004_12353.worstUserOutage_R_lt_worstUserOutage_C`,
  `Papers.arxiv_2004_12353.ecIntegral_chain_R_vs_C`,
  `Papers.arxiv_2004_12353.worstUserCapacity_C_lt_worstUserCapacity_R`,
  `Papers.arxiv_2004_12353.qpskE2eBepR1_eq_qpskE2eBepR2`,
  `Papers.arxiv_2004_12353.nonVacuity_paperBenchmarkWitness`: analytical fairness and
  dominance theorems and concrete benchmark witness.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section III.D, Eqs. (43)–(45) (`kara_draft.tex:794-806`): `pfIndex`, `pfCapacity`, `pfOutage`,
  `pfError`, `pfIndex_swap`, `fairnessGap`.
* Section IV.B, Eqs. (46)–(47) (`kara_draft.tex:868-888`): `worstUserCapacity`,
  `worstUserOutage`, `worstUserError`, `bestWorstUserCapacity`, `bestWorstUserOutage`,
  `bestWorstUserError`, `etaR1_eq_etaR2_of_symmetric_alloc`, `min_etaR_eq_min_etaC`,
  `outageFormula_chain_R_vs_C`, `ecIntegral_chain_R_vs_C`.
* Section IV.C (`kara_draft.tex:908`): `qpskE2eBepR1_eq_qpskE2eBepR2`, `pfError_qpsk_R_eq_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2004_12353

/-! ### 1. Proportional fairness (PF) indices (Section III.D, Eqs. (43)–(45)) -/

/-- Generic two-user proportional fairness (PF) index $\kappa = M_1 / M_2$ comparing near user
$D_1$'s performance metric $M_1$ against far user $D_2$'s metric $M_2$
(Section III.D, `kara_draft.tex:794-806`). -/
def pfIndex (m₁ m₂ : ℝ) : ℝ :=
  m₁ / m₂

/-- Unfolding formula for `pfIndex`. -/
theorem pfIndex_def (m₁ m₂ : ℝ) : pfIndex m₁ m₂ = m₁ / m₂ := by
  unfold pfIndex; rfl

/-- Evaluation lemma for `pfIndex`. -/
@[simp]
theorem pfIndex_apply (m₁ m₂ : ℝ) : pfIndex m₁ m₂ = m₁ / m₂ := by
  unfold pfIndex; rfl

/-- Proportional fairness index for ergodic capacity $PF_c = C_1 / C_2$
(Eq. (43), `kara_draft.tex:795`). -/
def pfCapacity (c₁ c₂ : ℝ) : ℝ :=
  pfIndex c₁ c₂

/-- Unfolding formula for `pfCapacity`. -/
theorem pfCapacity_def (c₁ c₂ : ℝ) : pfCapacity c₁ c₂ = c₁ / c₂ := by
  unfold pfCapacity pfIndex; rfl

/-- Evaluation lemma for `pfCapacity`. -/
@[simp]
theorem pfCapacity_apply (c₁ c₂ : ℝ) : pfCapacity c₁ c₂ = c₁ / c₂ := by
  unfold pfCapacity pfIndex; rfl

/-- Proportional fairness index for outage probability
$PF_o = P_1(\mathrm{out}) / P_2(\mathrm{out})$ (Eq. (44), `kara_draft.tex:799`). -/
def pfOutage (pOut₁ pOut₂ : ℝ) : ℝ :=
  pfIndex pOut₁ pOut₂

/-- Unfolding formula for `pfOutage`. -/
theorem pfOutage_def (pOut₁ pOut₂ : ℝ) : pfOutage pOut₁ pOut₂ = pOut₁ / pOut₂ := by
  unfold pfOutage pfIndex; rfl

/-- Evaluation lemma for `pfOutage`. -/
@[simp]
theorem pfOutage_apply (pOut₁ pOut₂ : ℝ) : pfOutage pOut₁ pOut₂ = pOut₁ / pOut₂ := by
  unfold pfOutage pfIndex; rfl

/-- Proportional fairness index for error probability $PF_e = P_1(e) / P_2(e)$
(Eq. (45), `kara_draft.tex:803`). -/
def pfError (pErr₁ pErr₂ : ℝ) : ℝ :=
  pfIndex pErr₁ pErr₂

/-- Unfolding formula for `pfError`. -/
theorem pfError_def (pErr₁ pErr₂ : ℝ) : pfError pErr₁ pErr₂ = pErr₁ / pErr₂ := by
  unfold pfError pfIndex; rfl

/-- Evaluation lemma for `pfError`. -/
@[simp]
theorem pfError_apply (pErr₁ pErr₂ : ℝ) : pfError pErr₁ pErr₂ = pErr₁ / pErr₂ := by
  unfold pfError pfIndex; rfl

/-- Equal nonzero user metrics yield optimal proportional fairness index `1`. -/
theorem pfIndex_self_eq_one {m : ℝ} (hm : m ≠ 0) : pfIndex m m = 1 :=
  div_self hm

/-- Reciprocal symmetry under user exchange (`kara_draft.tex:805`: $\kappa$ and $1/\kappa$ carry
the same fairness disparity with opposite user ordering). -/
theorem pfIndex_swap (m₁ m₂ : ℝ) : pfIndex m₂ m₁ = (pfIndex m₁ m₂)⁻¹ := by
  rw [pfIndex_apply, pfIndex_apply, inv_div]

/-- Characterization of unit proportional fairness $PF = 1 \iff M_1 = M_2$ for $M_2 \ne 0$. -/
theorem pfIndex_eq_one_iff {m₁ m₂ : ℝ} (hm₂ : m₂ ≠ 0) : pfIndex m₁ m₂ = 1 ↔ m₁ = m₂ :=
  div_eq_one_iff_eq hm₂

/-- Positivity of `pfIndex` for strictly positive user metrics. -/
theorem pfIndex_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : 0 < pfIndex m₁ m₂ :=
  div_pos hm₁ hm₂

/-- `1 < pfIndex m₁ m₂ ↔ m₂ < m₁` when `0 < m₂`. -/
theorem pfIndex_gt_one_iff {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) : 1 < pfIndex m₁ m₂ ↔ m₂ < m₁ :=
  one_lt_div hm₂

/-- `pfIndex m₁ m₂ < 1 ↔ m₁ < m₂` when `0 < m₂`. -/
theorem pfIndex_lt_one_iff {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) : pfIndex m₁ m₂ < 1 ↔ m₁ < m₂ :=
  div_lt_one hm₂

/-- Order-invariant proportional fairness disparity $\max\{M_1 / M_2, M_2 / M_1\} \ge 1$,
measuring how far the PF index lies from the ideal value `1` regardless of which user performs
better (`kara_draft.tex:805`, footnote 4). -/
def fairnessGap (m₁ m₂ : ℝ) : ℝ :=
  max (pfIndex m₁ m₂) (pfIndex m₂ m₁)

/-- Unfolding formula for `fairnessGap`. -/
theorem fairnessGap_def (m₁ m₂ : ℝ) :
    fairnessGap m₁ m₂ = max (pfIndex m₁ m₂) (pfIndex m₂ m₁) := by
  unfold fairnessGap; rfl

/-- Evaluation lemma for `fairnessGap`. -/
@[simp]
theorem fairnessGap_apply (m₁ m₂ : ℝ) :
    fairnessGap m₁ m₂ = max (pfIndex m₁ m₂) (pfIndex m₂ m₁) := by
  unfold fairnessGap; rfl

/-- `fairnessGap` is symmetric in the two users' metrics. -/
theorem fairnessGap_comm (m₁ m₂ : ℝ) : fairnessGap m₁ m₂ = fairnessGap m₂ m₁ := by
  rw [fairnessGap_apply, fairnessGap_apply, max_comm]

/-- `fairnessGap` is at least `1` for any two strictly positive user metrics. -/
theorem one_le_fairnessGap {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    1 ≤ fairnessGap m₁ m₂ := by
  rw [fairnessGap_apply, pfIndex_apply, pfIndex_apply]
  rcases le_total m₁ m₂ with hle | hge
  · exact le_max_of_le_right ((one_le_div hm₁).mpr hle)
  · exact le_max_of_le_left ((one_le_div hm₂).mpr hge)

/-- `fairnessGap m₁ m₂ = 1 ↔ m₁ = m₂` for strictly positive user metrics. -/
theorem fairnessGap_eq_one_iff {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    fairnessGap m₁ m₂ = 1 ↔ m₁ = m₂ := by
  constructor
  · intro heq
    have h1 : pfIndex m₁ m₂ ≤ 1 := by
      rw [← heq, fairnessGap_apply]
      exact le_max_left _ _
    have h2 : pfIndex m₂ m₁ ≤ 1 := by
      rw [← heq, fairnessGap_apply]
      exact le_max_right _ _
    rw [pfIndex_apply, div_le_one hm₂] at h1
    rw [pfIndex_apply, div_le_one hm₁] at h2
    exact le_antisymm h1 h2
  · rintro rfl
    rw [fairnessGap_apply, pfIndex_self_eq_one hm₁.ne', max_self]

/-! ### 2. Minimax worst-user metrics and scheme comparison objectives (Eqs. (46)–(47)) -/

/-- Worst-user (bottleneck) ergodic capacity $C^{(m)} = \min\{C_1, C_2\}$ for scheme $m$
(Eq. (46), `kara_draft.tex:874`). -/
def worstUserCapacity (c₁ c₂ : ℝ) : ℝ :=
  min c₁ c₂

/-- Unfolding formula for `worstUserCapacity`. -/
theorem worstUserCapacity_def (c₁ c₂ : ℝ) : worstUserCapacity c₁ c₂ = min c₁ c₂ := by
  unfold worstUserCapacity; rfl

/-- Evaluation lemma for `worstUserCapacity`. -/
@[simp]
theorem worstUserCapacity_apply (c₁ c₂ : ℝ) : worstUserCapacity c₁ c₂ = min c₁ c₂ := by
  unfold worstUserCapacity; rfl

/-- Worst-user outage probability
$P^{(m)}(\mathrm{out}) = \max\{P_1(\mathrm{out}), P_2(\mathrm{out})\}$
for scheme $m$ (Eq. (46), `kara_draft.tex:875`). -/
def worstUserOutage (pOut₁ pOut₂ : ℝ) : ℝ :=
  max pOut₁ pOut₂

/-- Unfolding formula for `worstUserOutage`. -/
theorem worstUserOutage_def (pOut₁ pOut₂ : ℝ) :
    worstUserOutage pOut₁ pOut₂ = max pOut₁ pOut₂ := by
  unfold worstUserOutage; rfl

/-- Evaluation lemma for `worstUserOutage`. -/
@[simp]
theorem worstUserOutage_apply (pOut₁ pOut₂ : ℝ) :
    worstUserOutage pOut₁ pOut₂ = max pOut₁ pOut₂ := by
  unfold worstUserOutage; rfl

/-- Worst-user error probability $P^{(m)}(e) = \max\{P_1(e), P_2(e)\}$ for scheme $m$
(Eq. (46), `kara_draft.tex:876`). -/
def worstUserError (pErr₁ pErr₂ : ℝ) : ℝ :=
  max pErr₁ pErr₂

/-- Unfolding formula for `worstUserError`. -/
theorem worstUserError_def (pErr₁ pErr₂ : ℝ) : worstUserError pErr₁ pErr₂ = max pErr₁ pErr₂ := by
  unfold worstUserError; rfl

/-- Evaluation lemma for `worstUserError`. -/
@[simp]
theorem worstUserError_apply (pErr₁ pErr₂ : ℝ) : worstUserError pErr₁ pErr₂ = max pErr₁ pErr₂ := by
  unfold worstUserError; rfl

/-- Cross-scheme minimax capacity objective $\max\{C^{(C\text{-DFNOMA})}, C^{(R\text{-DFNOMA})}\}$
(Eq. (47), `kara_draft.tex:882`). -/
def bestWorstUserCapacity (cC cR : ℝ) : ℝ :=
  max cC cR

/-- Unfolding formula for `bestWorstUserCapacity`. -/
theorem bestWorstUserCapacity_def (cC cR : ℝ) : bestWorstUserCapacity cC cR = max cC cR := by
  unfold bestWorstUserCapacity; rfl

/-- Evaluation lemma for `bestWorstUserCapacity`. -/
@[simp]
theorem bestWorstUserCapacity_apply (cC cR : ℝ) : bestWorstUserCapacity cC cR = max cC cR := by
  unfold bestWorstUserCapacity; rfl

/-- Cross-scheme minimax outage objective
$\min\{P^{(C\text{-DFNOMA})}(\mathrm{out}), P^{(R\text{-DFNOMA})}(\mathrm{out})\}$
(Eq. (47), `kara_draft.tex:883`). -/
def bestWorstUserOutage (pOutC pOutR : ℝ) : ℝ :=
  min pOutC pOutR

/-- Unfolding formula for `bestWorstUserOutage`. -/
theorem bestWorstUserOutage_def (pOutC pOutR : ℝ) :
    bestWorstUserOutage pOutC pOutR = min pOutC pOutR := by
  unfold bestWorstUserOutage; rfl

/-- Evaluation lemma for `bestWorstUserOutage`. -/
@[simp]
theorem bestWorstUserOutage_apply (pOutC pOutR : ℝ) :
    bestWorstUserOutage pOutC pOutR = min pOutC pOutR := by
  unfold bestWorstUserOutage; rfl

/-- Cross-scheme minimax error objective
$\min\{P^{(C\text{-DFNOMA})}(e), P^{(R\text{-DFNOMA})}(e)\}$
(Eq. (47), `kara_draft.tex:884`). -/
def bestWorstUserError (pErrC pErrR : ℝ) : ℝ :=
  min pErrC pErrR

/-- Unfolding formula for `bestWorstUserError`. -/
theorem bestWorstUserError_def (pErrC pErrR : ℝ) :
    bestWorstUserError pErrC pErrR = min pErrC pErrR := by
  unfold bestWorstUserError; rfl

/-- Evaluation lemma for `bestWorstUserError`. -/
@[simp]
theorem bestWorstUserError_apply (pErrC pErrR : ℝ) :
    bestWorstUserError pErrC pErrR = min pErrC pErrR := by
  unfold bestWorstUserError; rfl

/-! ### 3. High-SNR capacity fairness and minimax equivalence (Section IV.B) -/

/-- Under symmetric power allocation ($\beta_1 = \alpha_2, \beta_2 = \alpha_1$) and symmetric
imperfect SIC ($\Xi_r = \Xi_1 = \Xi$), both R-DFNOMA users have the exact same high-SNR SINR
ceiling: $\eta_1 = \eta_2 = \min\{\alpha_1 / \alpha_2, \alpha_2 / (\Xi \alpha_1)\}$
(`kara_draft.tex:824, 868`). -/
theorem etaR1_eq_etaR2_of_symmetric_alloc (α₁ α₂ Ξ : ℝ) :
    etaR1 α₁ α₂ α₂ α₁ Ξ = etaR2 α₁ α₂ α₂ α₁ Ξ := by
  rw [etaR1_apply, etaR2_apply, min_comm]

/-- Consequently, R-DFNOMA achieves exact asymptotic proportional fairness $PF_c = 1$ in the
high-SNR limit under symmetric allocation and symmetric imperfect SIC (`kara_draft.tex:868`:
"$PF_c \to 1$"). -/
theorem pfCapacity_highSnr_R_eq_one {α₁ α₂ Ξ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΞ : 0 < Ξ) :
    pfCapacity
        ((1 / 2) * Real.logb 2 (1 + etaR1 α₁ α₂ α₂ α₁ Ξ))
        ((1 / 2) * Real.logb 2 (1 + etaR2 α₁ α₂ α₂ α₁ Ξ)) = 1 := by
  rw [etaR1_eq_etaR2_of_symmetric_alloc]
  refine pfIndex_self_eq_one ?_
  have hη : 0 < etaR2 α₁ α₂ α₂ α₁ Ξ := by
    rw [etaR2_apply]
    exact lt_min (div_pos hα₂ (mul_pos hΞ hα₁)) (div_pos hα₁ hα₂)
  have hlog : 0 < Real.logb 2 (1 + etaR2 α₁ α₂ α₂ α₁ Ξ) :=
    Real.logb_pos (by norm_num) (by linarith)
  positivity

/-- Under complementary Phase-1 allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$ and
$\beta_1 = \alpha_2, \beta_2 = \alpha_1$, C-DFNOMA near user $D_1$'s high-SNR SINR ceiling is
$\eta_{1,\mathrm{C}} = \alpha_2 / (\Xi \alpha_1)$. -/
theorem etaC1_eq_of_symmetric_alloc (α₁ α₂ Ξ : ℝ) :
    etaC1 α₂ α₁ α₂ α₁ Ξ Ξ = α₂ / (Ξ * α₁) := by
  rw [etaC1_apply, min_self]

/-- Under complementary Phase-1 allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$ and
$\beta_1 = \alpha_2, \beta_2 = \alpha_1$, C-DFNOMA far user $D_2$'s high-SNR SINR ceiling is
$\eta_{2,\mathrm{C}} = \alpha_1 / \alpha_2$. -/
theorem etaC2_eq_of_symmetric_alloc (α₁ α₂ : ℝ) :
    etaC2 α₂ α₁ α₂ α₁ = α₁ / α₂ := by
  rw [etaC2_apply, min_self]

/-- Under symmetric allocation, C-DFNOMA's high-SNR SINR ceilings are strictly unequal whenever
$\Xi \ne (\alpha_2 / \alpha_1)^2$. -/
theorem etaC1_ne_etaC2_of_symmetric_alloc {α₁ α₂ Ξ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΞ : 0 < Ξ) (hne : Ξ ≠ (α₂ / α₁) ^ 2) :
    etaC1 α₂ α₁ α₂ α₁ Ξ Ξ ≠ etaC2 α₂ α₁ α₂ α₁ := by
  rw [etaC1_eq_of_symmetric_alloc, etaC2_eq_of_symmetric_alloc]
  intro heq
  apply hne
  have hcross : α₂ * α₂ = α₁ * (Ξ * α₁) :=
    (div_eq_div_iff (mul_pos hΞ hα₁).ne' hα₂.ne').mp heq
  field_simp [hα₁.ne']
  linarith

/-- Consequently, C-DFNOMA cannot achieve $PF_c = 1$ in the high-SNR limit whenever
$\Xi \ne (\alpha_2 / \alpha_1)^2$ (`kara_draft.tex:868`: "whereas it cannot be achieved in
C-DFNOMA"). -/
theorem pfCapacity_highSnr_C_ne_one {α₁ α₂ Ξ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΞ : 0 < Ξ) (hne : Ξ ≠ (α₂ / α₁) ^ 2) :
    pfCapacity
        ((1 / 2) * Real.logb 2 (1 + etaC1 α₂ α₁ α₂ α₁ Ξ Ξ))
        ((1 / 2) * Real.logb 2 (1 + etaC2 α₂ α₁ α₂ α₁)) ≠ 1 := by
  have hpos₂ : 0 < (1 / 2) * Real.logb 2 (1 + etaC2 α₂ α₁ α₂ α₁) := by
    rw [etaC2_eq_of_symmetric_alloc]
    have hlog : 0 < Real.logb 2 (1 + α₁ / α₂) :=
      Real.logb_pos (by norm_num) (by linarith [div_pos hα₁ hα₂])
    positivity
  rw [pfCapacity_apply, ne_eq, div_eq_one_iff_eq hpos₂.ne']
  intro heq
  have hlog_eq :
      Real.logb 2 (1 + etaC1 α₂ α₁ α₂ α₁ Ξ Ξ) =
        Real.logb 2 (1 + etaC2 α₂ α₁ α₂ α₁) := by linarith
  have hη₁ : 0 < 1 + etaC1 α₂ α₁ α₂ α₁ Ξ Ξ := by
    rw [etaC1_eq_of_symmetric_alloc]
    linarith [div_pos hα₂ (mul_pos hΞ hα₁)]
  have hη₂ : 0 < 1 + etaC2 α₂ α₁ α₂ α₁ := by
    rw [etaC2_eq_of_symmetric_alloc]
    linarith [div_pos hα₁ hα₂]
  have h1_eq : 1 + etaC1 α₂ α₁ α₂ α₁ Ξ Ξ = 1 + etaC2 α₂ α₁ α₂ α₁ :=
    (Real.logb_injOn_pos (by norm_num) hη₁ hη₂) hlog_eq
  exact etaC1_ne_etaC2_of_symmetric_alloc hα₁ hα₂ hΞ hne (by linarith)

/-- Exact minimax high-SNR SINR ceiling equality between R-DFNOMA and C-DFNOMA under
complementary Phase-1 power allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$:
$\min\{\eta_1, \eta_2\} = \min\{\eta_{1,\mathrm{C}}, \eta_{2,\mathrm{C}}\}$
(Eqs. (46)–(47), `kara_draft.tex:887`: "C-DFNOMA and R-DFNOMA has the same performance in
terms of theoretical Shannon rate where minimum of users' rates are the same in C-DFNOMA and
R-DFNOMA"). -/
theorem min_etaR_eq_min_etaC (α₁ α₂ β₁ β₂ ΞR Ξ₁ : ℝ) :
    min (etaR1 α₁ α₂ β₁ β₂ Ξ₁) (etaR2 α₁ α₂ β₁ β₂ ΞR) =
      min (etaC1 α₂ α₁ β₁ β₂ ΞR Ξ₁) (etaC2 α₂ α₁ β₁ β₂) := by
  rw [etaR1_apply, etaR2_apply, etaC1_apply, etaC2_apply]
  ac_rfl

/-- Exact minimax high-SNR capacity equality
$C^{(R\text{-DFNOMA})}_{\infty} = C^{(C\text{-DFNOMA})}_{\infty}$
under complementary Phase-1 power allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$
and positive physical parameters. -/
theorem worstUserCapacity_highSnr_R_eq_C {α₁ α₂ β₁ β₂ ΞR Ξ₁ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hΞR : 0 < ΞR) (hΞ₁ : 0 < Ξ₁) :
    worstUserCapacity
        ((1 / 2) * Real.logb 2 (1 + etaR1 α₁ α₂ β₁ β₂ Ξ₁))
        ((1 / 2) * Real.logb 2 (1 + etaR2 α₁ α₂ β₁ β₂ ΞR)) =
      worstUserCapacity
        ((1 / 2) * Real.logb 2 (1 + etaC1 α₂ α₁ β₁ β₂ ΞR Ξ₁))
        ((1 / 2) * Real.logb 2 (1 + etaC2 α₂ α₁ β₁ β₂)) := by
  rw [worstUserCapacity_apply, worstUserCapacity_apply,
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  have hr1 : 0 < 1 + etaR1 α₁ α₂ β₁ β₂ Ξ₁ := by
    rw [etaR1_apply]
    linarith [lt_min (div_pos hα₁ hα₂) (div_pos hβ₁ (mul_pos hΞ₁ hβ₂))]
  have hr2 : 0 < 1 + etaR2 α₁ α₂ β₁ β₂ ΞR := by
    rw [etaR2_apply]
    linarith [lt_min (div_pos hα₂ (mul_pos hΞR hα₁)) (div_pos hβ₂ hβ₁)]
  have hc1 : 0 < 1 + etaC1 α₂ α₁ β₁ β₂ ΞR Ξ₁ := by
    rw [etaC1_apply]
    linarith [lt_min (div_pos hα₂ (mul_pos hΞR hα₁)) (div_pos hβ₁ (mul_pos hΞ₁ hβ₂))]
  have hc2 : 0 < 1 + etaC2 α₂ α₁ β₁ β₂ := by
    rw [etaC2_apply]
    linarith [lt_min (div_pos hα₁ hα₂) (div_pos hβ₂ hβ₁)]
  have hmono : MonotoneOn (Real.logb 2) (Ioi 0) :=
    fun _ hx _ _ hxy ↦ Real.logb_le_logb_of_le (by norm_num) hx hxy
  rw [← hmono.map_min hr1 hr2, ← hmono.map_min hc1 hc2]
  congr 1
  have hmin_add : ∀ x y : ℝ, min (1 + x) (1 + y) = 1 + min x y := fun x y ↦ by
    rcases le_total x y with hle | hge
    · rw [min_eq_left hle, min_eq_left (by linarith)]
    · rw [min_eq_right hge, min_eq_right (by linarith)]
  rw [hmin_add, hmin_add, min_etaR_eq_min_etaC]

/-! ### 4. Finite-SNR outage ordering, worst-user dominance, and fairness (Section IV.B) -/

private lemma sic_denom_lt_direct_denom {α₁ α₂ Ξ z : ℝ}
    (hα : α₂ < α₁) (hΞ : 0 ≤ Ξ) (hz : 0 ≤ z) (hz_ub : z < (α₁ - α₂) / α₂)
    (hα₂ : 0 < α₂) :
    α₂ - α₁ * Ξ * z < α₁ - α₂ * z := by
  have h1 : z * α₂ < α₁ - α₂ := (lt_div_iff₀ hα₂).mp hz_ub
  have h2 : 0 ≤ α₁ * Ξ * z := mul_nonneg (mul_nonneg (by linarith) hΞ) hz
  linarith

private lemma neg_div_sub_neg_div_lt {x A B C D : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hBA : B < A)
    (hC : 0 < C) (hCD : C < D) :
    -x / (B * C) - x / (A * D) < -x / (A * C) - x / (B * D) := by
  have hinv_AB : A⁻¹ < B⁻¹ := inv_strictAnti₀ hB hBA
  have hinv_CD : D⁻¹ < C⁻¹ := inv_strictAnti₀ hC hCD
  have hdiff : 0 < x * (B⁻¹ - A⁻¹) * (C⁻¹ - D⁻¹) :=
    mul_pos (mul_pos hx (sub_pos.mpr hinv_AB)) (sub_pos.mpr hinv_CD)
  have e1 : -x / (B * C) = -(x * B⁻¹ * C⁻¹) := by
    rw [neg_div, div_eq_mul_inv, mul_inv]; ring
  have e2 : x / (A * D) = x * A⁻¹ * D⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]; ring
  have e3 : -x / (A * C) = -(x * A⁻¹ * C⁻¹) := by
    rw [neg_div, div_eq_mul_inv, mul_inv]; ring
  have e4 : x / (B * D) = x * B⁻¹ * D⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [e1, e2, e3, e4]
  linarith

/-- Strict four-way finite-SNR outage ordering
$P_2^{(C)}(\mathrm{out}) < P_1^{(R)}(\mathrm{out}) <
P_2^{(R)}(\mathrm{out}) < P_1^{(C)}(\mathrm{out})$
under symmetric relay link gains ($\sigma_{r,1}^2 = \sigma_{r,2}^2 = \sigma_r^2 > \sigma_{s,r}^2$,
matching $d_{s,r} = 5 > 2 = d_{r,1} = d_{r,2}$ in Section IV.B),
equal SNRs ($\rho_s = \rho_r = \rho$),
symmetric allocation ($\beta_1 = \alpha_2, \beta_2 = \alpha_1$), complementary C-DFNOMA Phase-1
allocation ($\alpha_1^* = \alpha_2, \alpha_2^* = \alpha_1$), symmetric SIC ($\Xi_r = \Xi_1 = \Xi$),
and common target SINR $\phi > 0$ (`kara_draft.tex:868, 887`). -/
theorem outageFormula_chain_R_vs_C {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_nn : 0 ≤ Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hφ_pos : 0 < φ) (hφ_hi : φ < α₁ / α₂)
    (hφ_lo : Ξ = 0 ∨ φ < α₂ / (α₁ * Ξ))
    (hdenom_lt : α₂ - α₁ * Ξ * φ < α₁ - α₂ * φ) :
    outageFormulaC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR φ <
      outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ ∧
    outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ <
      outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ ∧
    outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ <
      outageFormulaC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR φ := by
  rw [hβ₁, hβ₂]
  have hα₁ : 0 < α₁ := lt_trans hα₂ hα
  have hσR : 0 < σSqR := lt_trans hσSr hσ_ord
  have hB : 0 < α₂ - α₁ * Ξ * φ := by
    rcases eq_or_lt_of_le hΞ_nn with rfl | hΞp
    · simp [hα₂]
    · rcases hφ_lo with rfl | hlt
      · exact absurd rfl hΞp.ne'
      · have := (lt_div_iff₀ (mul_pos hα₁ hΞp)).mp hlt
        linarith
  have hC2 :
      outageFormulaC2 ρ ρ α₂ α₁ α₂ α₁ σSqSr σSqR φ =
        1 - Real.exp (-φ / ((α₁ - α₂ * φ) * ρ * σSqSr) -
          φ / ((α₁ - α₂ * φ) * ρ * σSqR)) :=
    outageFormulaC2_of_lt hφ_hi hφ_hi
  have hR1 :
      outageFormulaR1 ρ ρ α₁ α₂ α₂ α₁ Ξ σSqSr σSqR φ =
        1 - Real.exp (-φ / ((α₁ - α₂ * φ) * ρ * σSqSr) -
          φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqR)) :=
    outageFormulaR1_of_lt hφ_hi hφ_lo
  have hR2 :
      outageFormulaR2 ρ ρ α₁ α₂ α₂ α₁ Ξ σSqSr σSqR φ =
        1 - Real.exp (-φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqSr) -
          φ / ((α₁ - α₂ * φ) * ρ * σSqR)) :=
    outageFormulaR2_of_lt hφ_lo hφ_hi
  have hC1 :
      outageFormulaC1 ρ ρ α₂ α₁ α₂ α₁ Ξ Ξ σSqSr σSqR φ =
        1 - Real.exp (-φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqSr) -
          φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqR)) :=
    outageFormulaC1_of_lt hφ_lo hφ_lo
  rw [hC2, hR1, hR2, hC1]
  have h1 :
      φ / ((α₁ - α₂ * φ) * ρ * σSqR) <
        φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqR) :=
    div_lt_div_of_pos_left hφ_pos (by positivity)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdenom_lt hρ) hσR)
  have h2 :
      -φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqSr) - φ / ((α₁ - α₂ * φ) * ρ * σSqR) <
        -φ / ((α₁ - α₂ * φ) * ρ * σSqSr) - φ / ((α₂ - α₁ * Ξ * φ) * ρ * σSqR) := by
    rw [mul_assoc _ ρ σSqSr, mul_assoc _ ρ σSqR, mul_assoc _ ρ σSqSr, mul_assoc _ ρ σSqR]
    exact neg_div_sub_neg_div_lt hφ_pos hB hdenom_lt
      (mul_pos hρ hσSr) (mul_lt_mul_of_pos_left hσ_ord hρ)
  refine ⟨?_, ?_, ?_⟩
  · exact sub_lt_sub_left (Real.exp_lt_exp.mpr (sub_lt_sub_left h1 _)) 1
  · exact sub_lt_sub_left (Real.exp_lt_exp.mpr h2) 1
  · exact sub_lt_sub_left (Real.exp_lt_exp.mpr (sub_lt_sub_left h1 _)) 1

/-- Strict worst-user outage dominance $P^{(R\text{-DFNOMA})}(\mathrm{out}) <
P^{(C\text{-DFNOMA})}(\mathrm{out})$ (`kara_draft.tex:887`: "$D_2$ has the maximum outage
probability in R-DFNOMA whereas $D_1$ has the maximum in C-DFNOMA and $D_2$ in R-DFNOMA has lower
OP than $D_1$ in C-DFNOMA"). -/
theorem worstUserOutage_R_lt_worstUserOutage_C {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_nn : 0 ≤ Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hφ_pos : 0 < φ) (hφ_hi : φ < α₁ / α₂)
    (hφ_lo : Ξ = 0 ∨ φ < α₂ / (α₁ * Ξ))
    (hdenom_lt : α₂ - α₁ * Ξ * φ < α₁ - α₂ * φ) :
    worstUserOutage
        (outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ)
        (outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ) <
      worstUserOutage
        (outageFormulaC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR φ)
        (outageFormulaC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR φ) := by
  obtain ⟨hc2_r1, hr1_r2, hr2_c1⟩ :=
    outageFormula_chain_R_vs_C hρ hα₂ hα hβ₁ hβ₂ hΞ_nn hσSr hσ_ord hφ_pos hφ_hi hφ_lo hdenom_lt
  rw [worstUserOutage_apply, worstUserOutage_apply,
    max_eq_right hr1_r2.le, max_eq_left (by linarith)]
  exact hr2_c1

/-- Opposite outage fairness regimes $PF_o^{(R)} < 1 < PF_o^{(C)}$: in R-DFNOMA near user $D_1$
has lower outage probability than far user $D_2$, whereas in C-DFNOMA far user $D_2$ has lower
outage probability than near user $D_1$ (`kara_draft.tex:868`). -/
theorem pfOutage_R_lt_one_lt_pfOutage_C {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_nn : 0 ≤ Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hφ_pos : 0 < φ) (hφ_hi : φ < α₁ / α₂)
    (hφ_lo : Ξ = 0 ∨ φ < α₂ / (α₁ * Ξ))
    (hdenom_lt : α₂ - α₁ * Ξ * φ < α₁ - α₂ * φ) :
    pfOutage
        (outageFormulaR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ)
        (outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ) < 1 ∧
      1 < pfOutage
        (outageFormulaC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR φ)
        (outageFormulaC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR φ) := by
  obtain ⟨hc2_r1, hr1_r2, hr2_c1⟩ :=
    outageFormula_chain_R_vs_C hρ hα₂ hα hβ₁ hβ₂ hΞ_nn hσSr hσ_ord hφ_pos hφ_hi hφ_lo hdenom_lt
  have hσR : 0 < σSqR := lt_trans hσSr hσ_ord
  have hpos_C2 : 0 < outageFormulaC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR φ := by
    rw [hβ₁, hβ₂, outageFormulaC2_of_lt hφ_hi hφ_hi]
    have hA : 0 < α₁ - α₂ * φ := by
      have := (lt_div_iff₀ hα₂).mp hφ_hi
      linarith
    have hd₁ : 0 < (α₁ - α₂ * φ) * ρ * σSqSr := by positivity
    have hd₂ : 0 < (α₁ - α₂ * φ) * ρ * σSqR := by positivity
    have hexp :
        -φ / ((α₁ - α₂ * φ) * ρ * σSqSr) - φ / ((α₁ - α₂ * φ) * ρ * σSqR) < 0 := by
      have ht₁ : 0 < φ / ((α₁ - α₂ * φ) * ρ * σSqSr) := div_pos hφ_pos hd₁
      have ht₂ : 0 < φ / ((α₁ - α₂ * φ) * ρ * σSqR) := div_pos hφ_pos hd₂
      linarith [neg_div ((α₁ - α₂ * φ) * ρ * σSqSr) φ]
    linarith [Real.exp_lt_one_iff.mpr hexp]
  have hpos_R2 : 0 < outageFormulaR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR φ := by
    linarith
  rw [pfOutage_apply, pfOutage_apply, div_lt_one hpos_R2, one_lt_div hpos_C2]
  exact ⟨hr1_r2, by linarith⟩

/-! ### 5. Finite-SNR ergodic capacity ordering and worst-user dominance (Section IV.B) -/

private lemma ecIntegrand_pos_on_Ioo {f₁ f₂ : ℝ → ℝ} {M : ℝ}
    (hf₁ : ∀ z ∈ Ioo 0 M, 0 < f₁ z) (hf₂ : ∀ z ∈ Ioo 0 M, 0 < f₂ z) :
    ∀ z ∈ Ioo 0 M, 0 < Real.exp (-z / f₁ z - z / f₂ z) / (1 + z) := by
  intro z hz
  have h1 : 0 < 1 + z := by linarith [hz.1]
  have _ := hf₁ z hz
  have _ := hf₂ z hz
  positivity

private lemma ecIntegrand_integrableOn_Ioo {f₁ f₂ : ℝ → ℝ} {M : ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁ : ∀ z ∈ Ioo 0 M, 0 < f₁ z) (hf₂ : ∀ z ∈ Ioo 0 M, 0 < f₂ z) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z / f₁ z - z / f₂ z) / (1 + z)) (Ioo 0 M) volume := by
  by_cases hM : 0 < M
  · have hmeas : Measurable (fun z : ℝ ↦ Real.exp (-z / f₁ z - z / f₂ z) / (1 + z)) := by fun_prop
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h1, one_mul]
    have hnonpos : -z / f₁ z - z / f₂ z ≤ 0 := by
      have ht₁ : 0 ≤ z / f₁ z := div_nonneg hz.1.le (hf₁ z hz).le
      have ht₂ : 0 ≤ z / f₂ z := div_nonneg hz.1.le (hf₂ z hz).le
      rw [neg_div]; linarith
    linarith [Real.exp_le_one_iff.mpr hnonpos, hz.1]
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty

private lemma setIntegral_lt_of_pointwise_lt_Ioo {g₁ g₂ : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hg₁ : IntegrableOn g₁ (Ioo 0 M) volume) (hg₂ : IntegrableOn g₂ (Ioo 0 M) volume)
    (hlt : ∀ z ∈ Ioo 0 M, g₁ z < g₂ z) :
    ∫ z in Ioo 0 M, g₁ z < ∫ z in Ioo 0 M, g₂ z := by
  have hsub : 0 < ∫ z in Ioo 0 M, (g₂ z - g₁ z) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (f := fun z ↦ g₂ z - g₁ z)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          exact sub_nonneg.mpr (hlt z hz).le)
      (hg₂.sub hg₁)]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hM])
      (measure_mono fun z hz ↦ ⟨?_, hz⟩)
    rw [Function.mem_support]
    exact sub_ne_zero.mpr (hlt z hz).ne'
  rw [integral_sub hg₂ hg₁] at hsub
  linarith

private lemma setIntegral_le_of_subset_nonneg_Ioo {g : ℝ → ℝ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (hg_int : IntegrableOn g (Ioo 0 M₂) volume) (hg_nn : ∀ z ∈ Ioo 0 M₂, 0 ≤ g z) :
    ∫ z in Ioo 0 M₁, g z ≤ ∫ z in Ioo 0 M₂, g z :=
  setIntegral_mono_set hg_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz; exact hg_nn z hz)
    (Eventually.of_forall (Ioo_subset_Ioo_right hM))

/-- Strict four-way finite-SNR ergodic capacity ordering
$C_1^{(C)} < C_2^{(R)} < C_1^{(R)} < C_2^{(C)}$ under symmetric relay channel variances
($\sigma_{r,1}^2 = \sigma_{r,2}^2 = \sigma_r^2 > \sigma_{s,r}^2$),
equal SNRs ($\rho_s = \rho_r = \rho$),
symmetric allocation ($\beta_1 = \alpha_2, \beta_2 = \alpha_1$), complementary C-DFNOMA Phase-1
allocation ($\alpha_1^* = \alpha_2, \alpha_2^* = \alpha_1$), and symmetric imperfect SIC
($\Xi_r = \Xi_1 = \Xi \in (0, 1]$) with $\alpha_2^2 / (\alpha_1(\alpha_1 - \alpha_2)) \le \Xi$
(`kara_draft.tex:868`). -/
theorem ecIntegral_chain_R_vs_C {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_pos : 0 < Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hΞ_regime : α₂ ^ 2 / (α₁ * (α₁ - α₂)) ≤ Ξ) :
    ecIntegralC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR <
      ecIntegralR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR ∧
    ecIntegralR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR <
      ecIntegralR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR ∧
    ecIntegralR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR <
      ecIntegralC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR := by
  rw [hβ₁, hβ₂]
  have hα₁ : 0 < α₁ := lt_trans hα₂ hα
  have hσR : 0 < σSqR := lt_trans hσSr hσ_ord
  set U : ℝ := α₂ / (Ξ * α₁)
  have hU_pos : 0 < U := div_pos hα₂ (mul_pos hΞ_pos hα₁)
  have hU_le_sub : U ≤ (α₁ - α₂) / α₂ := by
    rw [div_le_div_iff₀ (mul_pos hΞ_pos hα₁) hα₂]
    have hmul : α₂ ^ 2 ≤ Ξ * (α₁ * (α₁ - α₂)) :=
      (div_le_iff₀ (mul_pos hα₁ (sub_pos.mpr hα))).mp hΞ_regime
    nlinarith [sq α₂]
  have hsub_le_ratio : (α₁ - α₂) / α₂ ≤ α₁ / α₂ :=
    div_le_div_of_nonneg_right (by linarith) hα₂.le
  have hU_le_ratio : U ≤ α₁ / α₂ := le_trans hU_le_sub hsub_le_ratio
  have hecC1_up : ecUpperC1 α₂ α₁ α₂ α₁ Ξ Ξ = U := by
    rw [ecUpperC1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΞ_pos.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h hΞ_pos.ne', etaC1_apply, min_self]
  have hecR1_up : ecUpperR1 α₁ α₂ α₂ α₁ Ξ = U := by
    rw [ecUpperR1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΞ_pos.ne',
      etaR1_apply, min_eq_right hU_le_ratio]
  have hecR2_up : ecUpperR2 α₁ α₂ α₂ α₁ Ξ = U := by
    rw [ecUpperR2_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΞ_pos.ne',
      etaR2_apply, min_eq_left hU_le_ratio]
  have hetaC2_eq : etaC2 α₂ α₁ α₂ α₁ = α₁ / α₂ := etaC2_eq_of_symmetric_alloc α₁ α₂
  have hA_pos : ∀ z ∈ Ioo 0 (α₁ / α₂), 0 < α₁ - α₂ * z := by
    intro z hz
    have := (lt_div_iff₀ hα₂).mp hz.2
    linarith
  have hB_pos : ∀ z ∈ Ioo 0 U, 0 < α₂ - α₁ * Ξ * z := by
    intro z hz
    have hlt : z < α₂ / (α₁ * Ξ) := by
      simpa only [U, mul_comm Ξ α₁] using hz.2
    have := (lt_div_iff₀ (mul_pos hα₁ hΞ_pos)).mp hlt
    linarith
  have hBA_lt : ∀ z ∈ Ioo 0 U, α₂ - α₁ * Ξ * z < α₁ - α₂ * z := by
    intro z hz
    exact sic_denom_lt_direct_denom hα hΞ_pos.le hz.1.le (lt_of_lt_of_le hz.2 hU_le_sub) hα₂
  let gC1 : ℝ → ℝ := fun z ↦
    Real.exp (-z / ((α₂ - α₁ * Ξ * z) * ρ * σSqSr) - z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR)) / (1 + z)
  let gR2 : ℝ → ℝ := fun z ↦
    Real.exp (-z / ((α₂ - α₁ * Ξ * z) * ρ * σSqSr) - z / ((α₁ - α₂ * z) * ρ * σSqR)) / (1 + z)
  let gR1 : ℝ → ℝ := fun z ↦
    Real.exp (-z / ((α₁ - α₂ * z) * ρ * σSqSr) - z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR)) / (1 + z)
  let gC2 : ℝ → ℝ := fun z ↦
    Real.exp (-z / ((α₁ - α₂ * z) * ρ * σSqSr) - z / ((α₁ - α₂ * z) * ρ * σSqR)) / (1 + z)
  have hint_C1 : IntegrableOn gC1 (Ioo 0 U) volume :=
    ecIntegrand_integrableOn_Ioo (by fun_prop) (by fun_prop)
      (fun z hz ↦ mul_pos (mul_pos (hB_pos z hz) hρ) hσSr)
      (fun z hz ↦ mul_pos (mul_pos (hB_pos z hz) hρ) hσR)
  have hint_R2 : IntegrableOn gR2 (Ioo 0 U) volume :=
    ecIntegrand_integrableOn_Ioo (by fun_prop) (by fun_prop)
      (fun z hz ↦ mul_pos (mul_pos (hB_pos z hz) hρ) hσSr)
      (fun z hz ↦ mul_pos (mul_pos (hA_pos z ⟨hz.1, lt_of_lt_of_le hz.2 hU_le_ratio⟩) hρ) hσR)
  have hint_R1 : IntegrableOn gR1 (Ioo 0 U) volume :=
    ecIntegrand_integrableOn_Ioo (by fun_prop) (by fun_prop)
      (fun z hz ↦ mul_pos (mul_pos (hA_pos z ⟨hz.1, lt_of_lt_of_le hz.2 hU_le_ratio⟩) hρ) hσSr)
      (fun z hz ↦ mul_pos (mul_pos (hB_pos z hz) hρ) hσR)
  have hint_C2_full : IntegrableOn gC2 (Ioo 0 (α₁ / α₂)) volume :=
    ecIntegrand_integrableOn_Ioo (by fun_prop) (by fun_prop)
      (fun z hz ↦ mul_pos (mul_pos (hA_pos z hz) hρ) hσSr)
      (fun z hz ↦ mul_pos (mul_pos (hA_pos z hz) hρ) hσR)
  have hint_C2 : IntegrableOn gC2 (Ioo 0 U) volume :=
    hint_C2_full.mono_set (Ioo_subset_Ioo_right hU_le_ratio)
  have hpt_1 : ∀ z ∈ Ioo 0 U, gC1 z < gR2 z := by
    intro z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have hA := hA_pos z ⟨hz.1, lt_of_lt_of_le hz.2 hU_le_ratio⟩
    have hB := hB_pos z hz
    have hBA := hBA_lt z hz
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) h1
    have hlt : z / ((α₁ - α₂ * z) * ρ * σSqR) < z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR) :=
      div_lt_div_of_pos_left hz.1 (by positivity)
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hBA hρ) hσR)
    exact sub_lt_sub_left hlt _
  have hpt_2 : ∀ z ∈ Ioo 0 U, gR2 z < gR1 z := by
    intro z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have hB := hB_pos z hz
    have hBA := hBA_lt z hz
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) h1
    rw [mul_assoc _ ρ σSqSr, mul_assoc _ ρ σSqR, mul_assoc _ ρ σSqSr, mul_assoc _ ρ σSqR]
    exact neg_div_sub_neg_div_lt hz.1 hB hBA
      (mul_pos hρ hσSr) (mul_lt_mul_of_pos_left hσ_ord hρ)
  have hpt_3 : ∀ z ∈ Ioo 0 U, gR1 z < gC2 z := by
    intro z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have hA := hA_pos z ⟨hz.1, lt_of_lt_of_le hz.2 hU_le_ratio⟩
    have hB := hB_pos z hz
    have hBA := hBA_lt z hz
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) h1
    have hlt : z / ((α₁ - α₂ * z) * ρ * σSqR) < z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR) :=
      div_lt_div_of_pos_left hz.1 (by positivity)
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hBA hρ) hσR)
    exact sub_lt_sub_left hlt _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpre : 0 < 1 / (2 * Real.log 2) := by positivity
  rw [ecIntegralC1_apply, ecIntegralR2_apply, ecIntegralR1_apply, ecIntegralC2_apply,
    hecC1_up, hecR2_up, hecR1_up, hetaC2_eq]
  have hC1_eq :
      (∫ z in Ioo 0 U, Real.exp (-z / ((α₂ - α₁ * Ξ * z) * ρ * σSqSr) -
        z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR)) / (1 + z)) = ∫ z in Ioo 0 U, gC1 z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    dsimp only [gC1]
  have hR2_eq :
      (∫ z in Ioo 0 U, Real.exp (-z / ((α₂ - α₁ * Ξ * z) * ρ * σSqSr) -
        z / ((α₁ - α₂ * z) * ρ * σSqR)) / (1 + z)) = ∫ z in Ioo 0 U, gR2 z := rfl
  have hR1_eq :
      (∫ z in Ioo 0 U, Real.exp (-z / ((α₁ - α₂ * z) * ρ * σSqSr) -
        z / ((α₂ - α₁ * Ξ * z) * ρ * σSqR)) / (1 + z)) = ∫ z in Ioo 0 U, gR1 z := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    dsimp only [gR1]
  have hC2_eq :
      (∫ z in Ioo 0 (α₁ / α₂), Real.exp (-z / ((α₁ - α₂ * z) * ρ * σSqSr) -
        z / ((α₁ - α₂ * z) * ρ * σSqR)) / (1 + z)) = ∫ z in Ioo 0 (α₁ / α₂), gC2 z := rfl
  rw [hC1_eq, hR2_eq, hR1_eq, hC2_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left
      (setIntegral_lt_of_pointwise_lt_Ioo hU_pos hint_C1 hint_R2 hpt_1) hpre
  · exact mul_lt_mul_of_pos_left
      (setIntegral_lt_of_pointwise_lt_Ioo hU_pos hint_R2 hint_R1 hpt_2) hpre
  · refine mul_lt_mul_of_pos_left ?_ hpre
    exact lt_of_lt_of_le
      (setIntegral_lt_of_pointwise_lt_Ioo hU_pos hint_R1 hint_C2 hpt_3)
      (setIntegral_le_of_subset_nonneg_Ioo hU_le_ratio hint_C2_full
        (fun z hz ↦ (ecIntegrand_pos_on_Ioo
          (fun w hw ↦ mul_pos (mul_pos (hA_pos w hw) hρ) hσSr)
          (fun w hw ↦ mul_pos (mul_pos (hA_pos w hw) hρ) hσR) z hz).le))

/-- Strict finite-SNR worst-user ergodic capacity dominance
$C^{(C\text{-DFNOMA})} < C^{(R\text{-DFNOMA})}$ (`kara_draft.tex:868, 871`). -/
theorem worstUserCapacity_C_lt_worstUserCapacity_R {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_pos : 0 < Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hΞ_regime : α₂ ^ 2 / (α₁ * (α₁ - α₂)) ≤ Ξ) :
    worstUserCapacity
        (ecIntegralC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR)
        (ecIntegralC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR) <
      worstUserCapacity
        (ecIntegralR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR)
        (ecIntegralR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR) := by
  obtain ⟨hc1_r2, hr2_r1, hr1_c2⟩ :=
    ecIntegral_chain_R_vs_C hρ hα₂ hα hβ₁ hβ₂ hΞ_pos hσSr hσ_ord hΞ_regime
  rw [worstUserCapacity_apply, worstUserCapacity_apply,
    min_eq_left (by linarith), min_eq_right hr2_r1.le]
  exact hc1_r2

/-- Opposite capacity fairness regimes $PF_c^{(C)} < 1 < PF_c^{(R)}$ at every finite SNR
(`kara_draft.tex:868`). -/
theorem pfCapacity_C_lt_one_lt_pfCapacity_R {ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : β₁ = α₂) (hβ₂ : β₂ = α₁)
    (hΞ_pos : 0 < Ξ) (hσSr : 0 < σSqSr) (hσ_ord : σSqSr < σSqR)
    (hΞ_regime : α₂ ^ 2 / (α₁ * (α₁ - α₂)) ≤ Ξ) :
    pfCapacity
        (ecIntegralC1 ρ ρ α₂ α₁ β₁ β₂ Ξ Ξ σSqSr σSqR)
        (ecIntegralC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR) < 1 ∧
      1 < pfCapacity
        (ecIntegralR1 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR)
        (ecIntegralR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR) := by
  obtain ⟨hc1_r2, hr2_r1, hr1_c2⟩ :=
    ecIntegral_chain_R_vs_C hρ hα₂ hα hβ₁ hβ₂ hΞ_pos hσSr hσ_ord hΞ_regime
  have hα₁ : 0 < α₁ := lt_trans hα₂ hα
  have hσR : 0 < σSqR := lt_trans hσSr hσ_ord
  have hpos_R2 : 0 < ecIntegralR2 ρ ρ α₁ α₂ β₁ β₂ Ξ σSqSr σSqR := by
    rw [hβ₁, hβ₂]
    exact ecIntegralR2_pos hρ hρ hα₁ hα₂ hα₂ hα₁ hΞ_pos.le hσSr hσR
  have hpos_C2 : 0 < ecIntegralC2 ρ ρ α₂ α₁ β₁ β₂ σSqSr σSqR := by
    linarith
  rw [pfCapacity_apply, pfCapacity_apply, div_lt_one hpos_C2, one_lt_div hpos_R2]
  exact ⟨by linarith, hr2_r1⟩

/-! ### 6. Symmetric QPSK BEP fairness (Section IV.B & IV.C) -/

/-- Under symmetric channel variances
($\sigma_{s,r}^2 = \sigma_{r,1}^2 = \sigma_{r,2}^2 = \sigma^2$),
equal transmit SNRs ($\rho_s = \rho_r = \rho$), and symmetric power allocation
($\beta_1 = \alpha_2, \beta_2 = \alpha_1$), both R-DFNOMA users achieve the exact same end-to-end
QPSK average bit error probability at every SNR:
$P_{1,\mathrm{R}}^{(e2e)} = P_{2,\mathrm{R}}^{(e2e)}$ (`kara_draft.tex:868, 908`). -/
theorem qpskE2eBepR1_eq_qpskE2eBepR2 (ρ α₁ α₂ σSq : ℝ) :
    qpskE2eBepR1 ρ ρ α₁ α₂ α₂ α₁ σSq σSq = qpskE2eBepR2 ρ ρ α₁ α₂ α₂ α₁ σSq σSq := by
  simp only [qpskE2eBepR1_apply, qpskE2eBepR2_apply, e2eBep_apply]
  ring

/-- Consequently, R-DFNOMA achieves exact error proportional fairness $PF_e^{(R)} = 1$ identically
across all SNRs under symmetric hop conditions (`kara_draft.tex:908`: "user fairness becomes very
close to 1"). -/
theorem pfError_qpsk_R_eq_one {ρ α₁ α₂ σSq : ℝ}
    (hρ : 0 < ρ) (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hσSq : 0 < σSq) :
    pfError
        (qpskE2eBepR1 ρ ρ α₁ α₂ α₂ α₁ σSq σSq)
        (qpskE2eBepR2 ρ ρ α₁ α₂ α₂ α₁ σSq σSq) = 1 := by
  rw [qpskE2eBepR1_eq_qpskE2eBepR2]
  exact pfIndex_self_eq_one (qpskE2eBepR2_pos hρ hρ hα₂ hα hα₂ hα hσSq hσSq).ne'

/-! ### 7. Concrete non-vacuity parameter witness (Section IV benchmark) -/

/-- Non-vacuity witness instantiating `RelayLinkGeometry`, `RDFPowerAllocation`,
`CDFPowerAllocation`, and `canonicalRelayFadingProcess` on concrete Section IV benchmark
parameters ($\mu = 10, \tau = 2, d_{s,r} = 5, d_{r,1} = d_{r,2} = 2, \alpha_1 = 4/5,
\alpha_2 = 1/5, \beta_1 = 1/5, \beta_2 = 4/5, \Xi_r = \Xi_1 = 1/10, \rho_s = \rho_r = 100$)
and verifying that all hypotheses of the capacity, outage, and fairness theorems hold jointly. -/
theorem nonVacuity_paperBenchmarkWitness :
    ∃ (g : RelayLinkGeometry) (p : RDFPowerAllocation) (φ : ℝ),
      g.ρS = g.ρR ∧ g.σSqR1 = g.σSqR2 ∧ g.σSqSr < g.σSqR1 ∧
      p.β₁ = p.α₂ ∧ p.β₂ = p.α₁ ∧ p.ΞR = p.Ξ₁ ∧ 0 < p.ΞR ∧
      p.α₂ ^ 2 / (p.α₁ * (p.α₁ - p.α₂)) ≤ p.ΞR ∧
      0 < φ ∧ φ < p.α₁ / p.α₂ ∧ φ < p.α₂ / (p.α₁ * p.ΞR) ∧
      p.α₂ - p.α₁ * p.ΞR * φ < p.α₁ - p.α₂ * φ ∧
      worstUserOutage
        (outageFormulaR1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1 φ)
        (outageFormulaR2 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR g.σSqSr g.σSqR2 φ) <
      worstUserOutage
        (outageFormulaC1 g.ρS g.ρR p.toComplementaryCDF.α₁Star p.toComplementaryCDF.α₂Star
          p.toComplementaryCDF.β₁ p.toComplementaryCDF.β₂ p.toComplementaryCDF.ΞR
          p.toComplementaryCDF.Ξ₁ g.σSqSr g.σSqR1 φ)
        (outageFormulaC2 g.ρS g.ρR p.toComplementaryCDF.α₁Star p.toComplementaryCDF.α₂Star
          p.toComplementaryCDF.β₁ p.toComplementaryCDF.β₂ g.σSqSr g.σSqR2 φ) := by
  let g : RelayLinkGeometry :=
    { μ := 10, τ := 2, dSr := 5, dR1 := 2, dR2 := 2, ρS := 100, ρR := 100,
      hμ := by norm_num, hτ := by norm_num, hdSr := by norm_num,
      hdR1 := by norm_num, hdR_le := le_rfl, hρS := by norm_num, hρR := by norm_num }
  let p : RDFPowerAllocation :=
    { α₁ := 4 / 5, α₂ := 1 / 5, β₁ := 1 / 5, β₂ := 4 / 5, ΞR := 1 / 10, Ξ₁ := 1 / 10,
      hα₂ := by norm_num, hα_ord := by norm_num, hα_sum := by norm_num,
      hβ₁ := by norm_num, hβ_ord := by norm_num, hβ_sum := by norm_num,
      hΞR_nonneg := by norm_num, hΞR_le_one := by norm_num,
      hΞ₁_nonneg := by norm_num, hΞ₁_le_one := by norm_num }
  have hσSr : g.σSqSr = 2 / 5 := by
    change pathLossVar g.μ g.τ g.dSr = 2 / 5
    simp only [g, pathLossVar_apply]
    norm_num
  have hσR1 : g.σSqR1 = 5 / 2 := by
    change pathLossVar g.μ g.τ g.dR1 = 5 / 2
    simp only [g, pathLossVar_apply]
    norm_num
  have hσR2 : g.σSqR2 = 5 / 2 := by
    change pathLossVar g.μ g.τ g.dR2 = 5 / 2
    simp only [g, pathLossVar_apply]
    norm_num
  refine ⟨g, p, 1, rfl, by linarith, by linarith, rfl, rfl, rfl, by norm_num [p],
    by norm_num [p], by norm_num, by norm_num [p], by norm_num [p], by norm_num [p], ?_⟩
  change worstUserOutage
      (outageFormulaR1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1 1)
      (outageFormulaR2 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.ΞR g.σSqSr g.σSqR2 1) <
    worstUserOutage
      (outageFormulaC1 g.ρS g.ρR p.α₂ p.α₁ p.β₁ p.β₂ p.ΞR p.Ξ₁ g.σSqSr g.σSqR1 1)
      (outageFormulaC2 g.ρS g.ρR p.α₂ p.α₁ p.β₁ p.β₂ g.σSqSr g.σSqR2 1)
  have hdom := worstUserOutage_R_lt_worstUserOutage_C
    (ρ := 100) (α₁ := 4 / 5) (α₂ := 1 / 5) (β₁ := 1 / 5) (β₂ := 4 / 5)
    (Ξ := 1 / 10) (σSqSr := 2 / 5) (σSqR := 5 / 2) (φ := 1)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) (by norm_num)
  simpa only [g, p, hσSr, hσR1, hσR2] using hdom

end Papers.arxiv_2004_12353

end
