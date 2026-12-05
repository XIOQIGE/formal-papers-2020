module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yida Wang, Shihao Yan, Weiwei Yang, Yueming
   Cai, "Covert Communications with Constrained Age of Information", arXiv:2006.12159 (v1),
   https://arxiv.org/abs/2006.12159. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2006_12159.CovertDetection
public import Papers.arxiv_2006_12159.SystemModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Transmit Probability Design under Average AoI Constraints

This module formalizes Section IV-C, Optimization Problem P1 (Eq. `(24)`),
the transmit power thresholds $\rho_1, \rho_2$, Theorem 4 (Eqs. `(25)`–`(26)`,
`creation1.tex:349-387`, and Table 1 / `Table.eps`), Remark 2 (`creation1.tex:391`), and
the Eq. `(25)` discrepancy with a concrete counterexample from Yida Wang, Shihao Yan, Weiwei Yang,
and Yueming Cai, *Covert Communications with Constrained Age of Information* (`arXiv:2006.12159v1`).

## Main declarations

- `Papers.arxiv_2006_12159.isFeasibleTransmitProb`,
  `Papers.arxiv_2006_12159.isFeasibleTransmitProb_iff`,
  `Papers.arxiv_2006_12159.exists_isFeasibleTransmitProb_iff`,
  `Papers.arxiv_2006_12159.not_exists_isFeasibleTransmitProb_of_le_one`: feasibility of
  Problem P1 (Eq. `(24)`) guarding against Lean's totalized `1 / 0 = 0` at $p = 0$.
- `Papers.arxiv_2006_12159.existsUnique_decodingSuccessProb_eq`,
  `Papers.arxiv_2006_12159.powerThresholdOfTarget`,
  `Papers.arxiv_2006_12159.powerThresholdOfTarget_spec`,
  `Papers.arxiv_2006_12159.powerThresholdOfTarget_strictMono`,
  `Papers.arxiv_2006_12159.powerThresholdOfTarget_le_iff`,
  `Papers.arxiv_2006_12159.lt_powerThresholdOfTarget_iff`: unique transmit power thresholds
  $\rho_1$ (at $1/\delta$) and $\rho_2$ (at $2/\delta$) (`creation1.tex:356`).
- `Papers.arxiv_2006_12159.covertObjectiveLeft`,
  `Papers.arxiv_2006_12159.covertObjectiveLeftDeriv`,
  `Papers.arxiv_2006_12159.hasDerivAt_covertObjectiveLeft`,
  `Papers.arxiv_2006_12159.hasDerivAt_covertObjectiveLeftDeriv`,
  `Papers.arxiv_2006_12159.strictAntiOn_covertObjectiveLeftDeriv`,
  `Papers.arxiv_2006_12159.tendsto_covertObjectiveLeftDeriv_nhdsGT_zero`,
  `Papers.arxiv_2006_12159.interiorOptTransmitProb`,
  `Papers.arxiv_2006_12159.strictMonoOn_expectedMinDetectionError`,
  `Papers.arxiv_2006_12159.strictAntiOn_expectedMinDetectionError`: exact first- and second-order
  calculus and strict unimodality of $\overline{\xi^*}(p)$ on $(0, 1]$.
- `Papers.arxiv_2006_12159.pDagger`, `Papers.arxiv_2006_12159.pDoublePrime`,
  `Papers.arxiv_2006_12159.pDoubleDagger`, `Papers.arxiv_2006_12159.optimalTransmitProb`,
  `Papers.arxiv_2006_12159.theorem4_regime1_pDagger`,
  `Papers.arxiv_2006_12159.theorem4_regime2_pDagger`,
  `Papers.arxiv_2006_12159.theorem4_regime3_pDoubleDagger`,
  `Papers.arxiv_2006_12159.theorem4_optimalTransmitProb`: Theorem 4 (Eqs. `(25)`–`(26)`,
  `creation1.tex:349-387`, Table 1) proving strict global optimality of $p^*$ across all
  three parameter regimes and proving $\xi'' > \xi'$ strictly in Regime 3.
- `Papers.arxiv_2006_12159.remark2_pos_expectedMinDetectionError_iff`,
  `Papers.arxiv_2006_12159.remark2_necessary_of_pos`,
  `Papers.arxiv_2006_12159.remark2_boundary_eq_thresholdOne`: Remark 2 (`creation1.tex:391`).
- `Papers.arxiv_2006_12159.counterexample_theorem4_eq376`: counterexample to Eq. `(25)`
  (`creation1.tex:376`) showing that optimizing `paperFormulaEq12` (the literal Eq. `(21)`
  expression) produces a strictly suboptimal transmit probability $p_{\mathrm{paper}} < 2/5$ whereas
  the true maximizer satisfies $5/12 < p'' < 1/2$.

## Source correspondence

- Sec. IV-C, Problem P1, Eq. `(24)` (`creation1.tex:338-345`): `isFeasibleTransmitProb`,
  `isFeasibleTransmitProb_iff`, `exists_isFeasibleTransmitProb_iff`,
  `not_exists_isFeasibleTransmitProb_of_le_one`.
- Sec. IV-C, Theorem 4, Eqs. `(25)`–`(26)` and Table 1 (`creation1.tex:349-387`):
  `powerThresholdOfTarget`, `pDagger`, `pDoublePrime`, `pDoubleDagger`, `optimalTransmitProb`,
  `theorem4_regime1_pDagger`, `theorem4_regime2_pDagger`, `theorem4_regime3_pDoubleDagger`,
  `theorem4_optimalTransmitProb`.
- Sec. IV-C, Remark 2 (`creation1.tex:391`): `remark2_pos_expectedMinDetectionError_iff`,
  `remark2_necessary_of_pos`, `remark2_boundary_eq_thresholdOne`.

## Implementation notes

In `creation1.tex:375-377`, Eq. `(25)` defines $p''$ as the maximizer of the literal Eq. `(21)`
formula $(1 - p)\theta_1\varphi + p(1 - \varphi)$ on $[1/(q\delta), 1/2)$ instead of the true
expected detection error probability $\overline{\xi^*}(p) = p - (1 - p)(1 - \theta_1)\varphi$.
In addition, `creation1.tex:374` prints `(1/(pq), 1/2)` in prose before writing `[1/(qδ), 1/2)`
in Eq. `(25)`, and `creation1.tex:391` (Remark 2) writes $P_A \ge \rho_1$ for achieving non-zero
expected detection error probability, whereas at the boundary $P_A = \rho_1$ the unique feasible
transmit probability is $p = 1$ with $\overline{\xi^*}(1) = 0$ (strictly positive covertness
requires $P_A > \rho_1$).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2006_12159

/-! ### Feasibility Region of Optimization Problem P1 -/

section ProblemFeasibility

/-- Feasibility predicate for Optimization Problem P1 (Eq. `(24)`, `creation1.tex:338-345`):
$0 < p \le 1$ and $\bar{A} = 1/(pq) \le \delta$, explicitly requiring $0 < p$ to guard against
Lean's totalized division `1 / (0 * q) = 0`. -/
def isFeasibleTransmitProb (q δ p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 1 / (p * q) ≤ δ

/-- Definitional unfolding of `isFeasibleTransmitProb`. -/
theorem isFeasibleTransmitProb_def (q δ p : ℝ) :
    isFeasibleTransmitProb q δ p ↔ 0 < p ∧ p ≤ 1 ∧ 1 / (p * q) ≤ δ :=
  Iff.rfl

/-- For $q > 0$ and $\delta > 0$, Problem P1 feasibility `isFeasibleTransmitProb q δ p` is
equivalent to $1/(q\delta) \le p \le 1$ (`creation1.tex:360`). -/
theorem isFeasibleTransmitProb_iff {q δ p : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    isFeasibleTransmitProb q δ p ↔ 1 / (q * δ) ≤ p ∧ p ≤ 1 := by
  rw [isFeasibleTransmitProb_def]
  constructor
  · rintro ⟨hp0, hp1, hle⟩
    have hpq : 0 < p * q := mul_pos hp0 hq
    rw [div_le_iff₀ hpq] at hle
    refine ⟨?_, hp1⟩
    rw [div_le_iff₀ (mul_pos hq hδ)]
    linarith [show p * (q * δ) = δ * (p * q) by ring]
  · rintro ⟨hlow, hp1⟩
    have hqδ : 0 < q * δ := mul_pos hq hδ
    have hp0 : 0 < p := lt_of_lt_of_le (div_pos one_pos hqδ) hlow
    rw [div_le_iff₀ hqδ] at hlow
    refine ⟨hp0, hp1, ?_⟩
    rw [div_le_iff₀ (mul_pos hp0 hq)]
    linarith [show δ * (p * q) = p * (q * δ) by ring]

/-- For $q > 0$ and $\delta > 0$, Problem P1 has a feasible transmit probability if and only if
$q \ge 1/\delta$ (`creation1.tex:360`). -/
theorem exists_isFeasibleTransmitProb_iff {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    (∃ p : ℝ, isFeasibleTransmitProb q δ p) ↔ 1 / δ ≤ q := by
  simp_rw [isFeasibleTransmitProb_iff hq hδ]
  constructor
  · rintro ⟨p, hlow, hp1⟩
    have h1 : 1 / (q * δ) ≤ 1 := hlow.trans hp1
    rw [div_le_one (mul_pos hq hδ)] at h1
    rw [div_le_iff₀ hδ]
    exact h1
  · intro hqδ
    rw [div_le_iff₀ hδ] at hqδ
    refine ⟨1 / (q * δ), le_rfl, ?_⟩
    rw [div_le_one (mul_pos hq hδ)]
    exact hqδ

/-- When $0 < q < 1$ and $\delta \le 1$, no transmit probability $p \in (0, 1]$ satisfies the
average AoI constraint $1/(pq) \le \delta$ (`creation1.tex:391`). -/
theorem not_exists_isFeasibleTransmitProb_of_le_one {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : δ ≤ 1) :
    ¬ ∃ p : ℝ, isFeasibleTransmitProb q δ p := by
  rintro ⟨p, hp0, hp1, hle⟩
  have hpq_pos : 0 < p * q := mul_pos hp0 hq0
  have hpq_lt : p * q < 1 := by nlinarith
  have hgt : 1 < 1 / (p * q) := (one_lt_div hpq_pos).2 hpq_lt
  linarith

/-- As a subset of $\mathbb{R}$, the feasible region of Problem P1 equals $[1/(q\delta), 1]$. -/
lemma isFeasibleTransmitProb_eq_Icc {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    {p : ℝ | isFeasibleTransmitProb q δ p} = Set.Icc (1 / (q * δ)) 1 := by
  ext p
  exact isFeasibleTransmitProb_iff hq hδ

end ProblemFeasibility

/-! ### Transmit Power Thresholds $\rho_1$ and $\rho_2$ -/

section PowerThresholds

/-- For any target decoding probability $\alpha \in (0, 1)$, there exists a unique transmit power
$P_A > 0$ solving $q(P_A) = \alpha$ (`creation1.tex:356`). -/
theorem existsUnique_decodingSuccessProb_eq {P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! P_A : ℝ, 0 < P_A ∧ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R = α := by
  let qFn : ℝ → ℝ := fun P_A ↦ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  have hlim0 := tendsto_decodingSuccessProb_nhdsWithin_zero hPB hφ hσ hlam_AB hlam_BB hR hdeg
  have hlimTop := tendsto_decodingSuccessProb_atTop (P_B := P_B) (φ := φ) (σ_B_sq := σ_B_sq)
    (lam_AB := lam_AB) (R := R) hlam_BB
  have hev0 : ∀ᶠ P_A in 𝓝[>] (0 : ℝ), qFn P_A < α :=
    (tendsto_order.1 hlim0).2 α hα.1
  have hevTop : ∀ᶠ P_A in atTop, α < qFn P_A :=
    (tendsto_order.1 hlimTop).1 α hα.2
  obtain ⟨a, ha0, ha_lt⟩ := (eventually_nhdsWithin_iff.1 hev0).exists_gt
  obtain ⟨B, hB⟩ := eventually_atTop.1 hevTop
  let b : ℝ := max B (a + 1)
  have hab : a < b := by linarith [le_max_right B (a + 1)]
  have hb_gt : α < qFn b := hB b (le_max_left B (a + 1))
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ ha0.trans_le hx.1
  have hcont : ContinuousOn qFn (Set.Icc a b) :=
    (continuousOn_decodingSuccessProb hPB hφ hlam_AB hlam_BB hR.le).mono hsub
  have hα_mem : α ∈ Set.Ioo (qFn a) (qFn b) := ⟨ha_lt ha0, hb_gt⟩
  obtain ⟨P_A, hPA_mem, hqPA⟩ := intermediate_value_Ioo hab.le hcont hα_mem
  have hmono := strictMonoOn_decodingSuccessProb hPB hφ hσ hlam_AB hlam_BB hR hdeg
  refine ⟨P_A, ⟨ha0.trans hPA_mem.1, hqPA⟩, ?_⟩
  rintro P_A' ⟨hPA'0, hqPA'⟩
  rcases lt_trichotomy P_A' P_A with hlt | rfl | hgt
  · linarith [hmono hPA'0 (ha0.trans hPA_mem.1) hlt]
  · rfl
  · linarith [hmono (ha0.trans hPA_mem.1) hPA'0 hgt]

/-- Unique transmit power threshold $\rho(\alpha) > 0$ solving $q(\rho(\alpha)) = \alpha$
(`creation1.tex:356`, where $\rho_1 = \rho(1/\delta)$ and $\rho_2 = \rho(2/\delta)$). -/
def powerThresholdOfTarget (P_B φ σ_B_sq lam_AB lam_BB R α : ℝ) : ℝ :=
  Classical.epsilon fun P_A : ℝ ↦
    0 < P_A ∧ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R = α

/-- Definitional unfolding of `powerThresholdOfTarget`. -/
theorem powerThresholdOfTarget_def (P_B φ σ_B_sq lam_AB lam_BB R α : ℝ) :
    powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α =
      Classical.epsilon fun P_A : ℝ ↦
        0 < P_A ∧ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R = α :=
  (rfl)

/-- Specification of `powerThresholdOfTarget`: for $\alpha \in (0, 1)$, $\rho(\alpha) > 0$ and
$q(\rho(\alpha)) = \alpha$ (`creation1.tex:356`). -/
theorem powerThresholdOfTarget_spec {P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α ∧
      decodingSuccessProb (powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α)
        P_B φ σ_B_sq lam_AB lam_BB R = α :=
  Classical.epsilon_spec
    (existsUnique_decodingSuccessProb_eq hPB hφ hσ hlam_AB hlam_BB hR hdeg hα).exists

/-- `powerThresholdOfTarget` is strictly increasing in the target probability $\alpha \in (0, 1)$.
-/
theorem powerThresholdOfTarget_strictMono {P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    StrictMonoOn (powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R) (Set.Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 := powerThresholdOfTarget_spec hPB hφ hσ hlam_AB hlam_BB hR hdeg hα₁
  have h2 := powerThresholdOfTarget_spec hPB hφ hσ hlam_AB hlam_BB hR hdeg hα₂
  have hmono := strictMonoOn_decodingSuccessProb hPB hφ hσ hlam_AB hlam_BB hR hdeg
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq, h1.2] at h2
    linarith [h2.2]
  · linarith [hmono h2.1 h1.1 hgt, h1.2, h2.2]

/-- Order equivalence $\rho(\alpha) \le P_A \iff \alpha \le q(P_A)$ for $P_A > 0$ and
$\alpha \in (0, 1)$. -/
theorem powerThresholdOfTarget_le_iff {P_A P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB)
    (hlam_BB : 0 < lam_BB) (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α ≤ P_A ↔
      α ≤ decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R := by
  have hspec := powerThresholdOfTarget_spec hPB hφ hσ hlam_AB hlam_BB hR hdeg hα
  have hmono := strictMonoOn_decodingSuccessProb hPB hφ hσ hlam_AB hlam_BB hR hdeg
  conv_rhs => rw [← hspec.2]
  exact (hmono.le_iff_le hspec.1 hPA).symm

/-- Strict order equivalence $P_A < \rho(\alpha) \iff q(P_A) < \alpha$. -/
theorem lt_powerThresholdOfTarget_iff {P_A P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB)
    (hlam_BB : 0 < lam_BB) (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    P_A < powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α ↔
      decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R < α := by
  rw [← not_le, powerThresholdOfTarget_le_iff hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg hα, not_le]

/-- Strict order equivalence $\rho(\alpha) < P_A \iff \alpha < q(P_A)$. -/
theorem powerThresholdOfTarget_lt_iff {P_A P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB)
    (hlam_BB : 0 < lam_BB) (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α < P_A ↔
      α < decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R := by
  have hspec := powerThresholdOfTarget_spec hPB hφ hσ hlam_AB hlam_BB hR hdeg hα
  have hmono := strictMonoOn_decodingSuccessProb hPB hφ hσ hlam_AB hlam_BB hR hdeg
  conv_rhs => rw [← hspec.2]
  exact (hmono.lt_iff_lt hspec.1 hPA).symm

/-- Order equivalence $P_A \le \rho(\alpha) \iff q(P_A) \le \alpha$. -/
theorem le_powerThresholdOfTarget_iff {P_A P_B φ σ_B_sq lam_AB lam_BB R α : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB)
    (hlam_BB : 0 < lam_BB) (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R α ↔
      decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R ≤ α := by
  rw [← not_lt, powerThresholdOfTarget_lt_iff hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg hα, not_lt]

/-- For $\delta > 2$, the first power threshold $\rho_1 = \rho(1/\delta)$ is strictly less than
the second power threshold $\rho_2 = \rho(2/\delta)$ (`creation1.tex:356`, `Table.eps.png`). -/
theorem powerThresholdOfTarget_inv_lt_two_div {P_B φ σ_B_sq lam_AB lam_BB R δ : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq) (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hδ : 2 < δ) :
    powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) <
      powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) := by
  have hδ0 : 0 < δ := by linarith
  have h1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 (by linarith)⟩
  have h2 : 2 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos two_pos hδ0, (div_lt_one hδ0).2 hδ⟩
  exact powerThresholdOfTarget_strictMono hPB hφ hσ hlam_AB hlam_BB hR hdeg h1 h2
    (div_lt_div_of_pos_right one_lt_two hδ0)

end PowerThresholds

/-! ### Calculus and Strict Unimodality of $\overline{\xi^*}(p)$ -/

section ObjectiveCalculus

/-- Left-branch objective $f_L(\theta_1, p) = p - (1 - p)(1 - \theta_1)
\exp\bigl(-\frac{1}{1-\theta_1}\ln\frac{1-p}{p}\bigr)$ representing $\overline{\xi^*}(p)$ on
$p \in (0, 1/2]$. -/
def covertObjectiveLeft (θ₁ p : ℝ) : ℝ :=
  p - (1 - p) * (1 - θ₁) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p))

/-- Definitional unfolding of `covertObjectiveLeft`. -/
theorem covertObjectiveLeft_def (θ₁ p : ℝ) :
    covertObjectiveLeft θ₁ p =
      p - (1 - p) * (1 - θ₁) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p)) :=
  (rfl)

/-- For $p \le 1/2$, `expectedMinDetectionError` coincides with `covertObjectiveLeft`. -/
lemma expectedMinDetectionError_eq_covertObjectiveLeft {P_A P_B lam_AW lam_BW p : ℝ}
    (hp : p ≤ 1 / 2) :
    expectedMinDetectionError P_A P_B lam_AW lam_BW p =
      covertObjectiveLeft (expDetectionRatio P_A P_B lam_AW lam_BW) p := by
  rw [expectedMinDetectionError_def, covertObjectiveLeft_def, expTailFactor_def]
  rcases lt_or_eq_of_le hp with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (lt_irrefl _)]
    have hlog : Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2)) = 0 := by norm_num
    rw [hlog, mul_zero, Real.exp_zero]
    ring

/-- First derivative $f'_L(\theta_1, p) = 1 - \bigl(\frac{1}{p} - (1 - \theta_1)\bigr)
\exp\bigl(-\frac{1}{1-\theta_1}\ln\frac{1-p}{p}\bigr)$ of `covertObjectiveLeft`. -/
def covertObjectiveLeftDeriv (θ₁ p : ℝ) : ℝ :=
  1 - (1 / p - (1 - θ₁)) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p))

/-- Definitional unfolding of `covertObjectiveLeftDeriv`. -/
theorem covertObjectiveLeftDeriv_def (θ₁ p : ℝ) :
    covertObjectiveLeftDeriv θ₁ p =
      1 - (1 / p - (1 - θ₁)) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p)) :=
  (rfl)

/-- Helper computing the derivative of the odds ratio $(1 - p)/p$ on $p \in (0, 1)$. -/
private lemma hasDerivAt_odds {p : ℝ} (hp0 : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) / x) (-1 / p ^ 2) p := by
  have h := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).div (hasDerivAt_id p) hp0.ne'
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply]
  field_simp [hp0.ne']
  ring

/-- Helper computing the derivative of the tail factor $\varphi(p)$ on $p \in (0, 1)$. -/
private lemma hasDerivAt_tailFactor {θ₁ p : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - x) / x)))
      (Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p)) *
        ((1 / (1 - θ₁)) / (p * (1 - p)))) p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have h1θ : 0 < 1 - θ₁ := sub_pos.2 hθ₁.2
  have hodds_ne : (1 - p) / p ≠ 0 := (div_pos h1p hp0).ne'
  have hlog := (hasDerivAt_odds hp0).log hodds_ne
  have harg := (hasDerivAt_const p (-(1 / (1 - θ₁)))).mul hlog
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp [hp0.ne', h1p.ne', h1θ.ne']
  ring

/-- First derivative of `covertObjectiveLeft` on $p \in (0, 1)$ for $\theta_1 \in (0, 1)$. -/
theorem hasDerivAt_covertObjectiveLeft {θ₁ p : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (covertObjectiveLeft θ₁) (covertObjectiveLeftDeriv θ₁ p) p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have h1θ : 0 < 1 - θ₁ := sub_pos.2 hθ₁.2
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) * (1 - θ₁)) (-(1 - θ₁)) p := by
    have h := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul
      (hasDerivAt_const p (1 - θ₁))
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]
    ring
  have hprod := hlin.mul (hasDerivAt_tailFactor hθ₁ hp)
  have hsub := (hasDerivAt_id p).sub hprod
  have hfn : covertObjectiveLeft θ₁ = fun x : ℝ ↦
      x - (1 - x) * (1 - θ₁) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - x) / x)) :=
    funext fun x ↦ covertObjectiveLeft_def θ₁ x
  rw [hfn, covertObjectiveLeftDeriv_def]
  refine hsub.congr_deriv ?_
  field_simp [hp0.ne', h1p.ne', h1θ.ne']
  ring

/-- Second derivative of `covertObjectiveLeft` on $p \in (0, 1)$ for $\theta_1 \in (0, 1)$,
showing strict concavity on $(0, 1/2]$. -/
theorem hasDerivAt_covertObjectiveLeftDeriv {θ₁ p : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (covertObjectiveLeftDeriv θ₁)
      (-(θ₁ * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p)) /
        ((1 - θ₁) * p ^ 2 * (1 - p)))) p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have h1θ : 0 < 1 - θ₁ := sub_pos.2 hθ₁.2
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x - (1 - θ₁)) (-1 / p ^ 2) p := by
    have h := ((hasDerivAt_const p (1 : ℝ)).div (hasDerivAt_id p) hp0.ne').sub
      (hasDerivAt_const p (1 - θ₁))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hprod := hinv.mul (hasDerivAt_tailFactor hθ₁ hp)
  have hsub := (hasDerivAt_const p (1 : ℝ)).sub hprod
  have hfn : covertObjectiveLeftDeriv θ₁ = fun x : ℝ ↦
      1 - (1 / x - (1 - θ₁)) * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - x) / x)) :=
    funext fun x ↦ covertObjectiveLeftDeriv_def θ₁ x
  rw [hfn]
  refine hsub.congr_deriv ?_
  field_simp [hp0.ne', h1p.ne', h1θ.ne']
  ring

/-- `covertObjectiveLeftDeriv` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_covertObjectiveLeftDeriv {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (covertObjectiveLeftDeriv θ₁) (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro p hp
    exact (hasDerivAt_covertObjectiveLeftDeriv hθ₁ hp).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    rw [(hasDerivAt_covertObjectiveLeftDeriv hθ₁ hp).deriv]
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.2 hp.2
    have h1θ : 0 < 1 - θ₁ := sub_pos.2 hθ₁.2
    have hnum : 0 < θ₁ * Real.exp (-(1 / (1 - θ₁)) * Real.log ((1 - p) / p)) :=
      mul_pos hθ₁.1 (Real.exp_pos _)
    have hden : 0 < (1 - θ₁) * p ^ 2 * (1 - p) := by positivity
    linarith [div_pos hnum hden]

/-- As $p \to 0^+$, the first derivative $f'_L(\theta_1, p)$ converges to $1 > 0$. -/
theorem tendsto_covertObjectiveLeftDeriv_nhdsGT_zero {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (covertObjectiveLeftDeriv θ₁) (𝓝[>] 0) (𝓝 1) := by
  have h1θ : 0 < 1 - θ₁ := sub_pos.2 hθ₁.2
  have ha1 : 0 < 1 / (1 - θ₁) - 1 := by
    rw [sub_pos, one_lt_div h1θ]
    linarith [hθ₁.1]
  have hlogp : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  have hlog1p : Tendsto (fun p : ℝ ↦ Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ Real.log (1 - p)) 0 := by
      refine (Real.continuousAt_log (by norm_num)).comp ?_
      exact continuousAt_const.sub continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun p : ℝ ↦ (1 / (1 - θ₁) - 1) * Real.log p -
      (1 / (1 - θ₁)) * Real.log (1 - p)) (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun p : ℝ ↦ -((1 / (1 - θ₁) - 1) * Real.log p)) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (hlogp.const_mul_atBot ha1)
    have h2 : Tendsto (fun p : ℝ ↦ (1 / (1 - θ₁)) * Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog1p.const_mul (1 / (1 - θ₁))
    have hneg := tendsto_neg_atTop_atBot.comp (h1.atTop_add h2)
    refine hneg.congr fun p ↦ ?_
    simp only [Function.comp_apply]
    ring
  have hexp0 : Tendsto (fun p : ℝ ↦ Real.exp ((1 / (1 - θ₁) - 1) * Real.log p -
      (1 / (1 - θ₁)) * Real.log (1 - p))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hid : Tendsto (fun p : ℝ ↦ 1 - (1 - θ₁) * p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ 1 - (1 - θ₁) * p) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod0 : Tendsto (fun p : ℝ ↦ (1 - (1 - θ₁) * p) *
      Real.exp ((1 / (1 - θ₁) - 1) * Real.log p - (1 / (1 - θ₁)) * Real.log (1 - p)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul hexp0
  have hlim : Tendsto (fun p : ℝ ↦ 1 - (1 - (1 - θ₁) * p) *
      Real.exp ((1 / (1 - θ₁) - 1) * Real.log p - (1 / (1 - θ₁)) * Real.log (1 - p)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with p hp
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  rw [covertObjectiveLeftDeriv_def, Real.log_div h1p.ne' hp0.ne']
  have hp_eq : p = Real.exp (Real.log p) := (Real.exp_log hp0).symm
  congr 1
  calc
    (1 - (1 - θ₁) * p) *
        Real.exp ((1 / (1 - θ₁) - 1) * Real.log p - (1 / (1 - θ₁)) * Real.log (1 - p))
        = (1 - (1 - θ₁) * p) *
            Real.exp (-(1 / (1 - θ₁)) * (Real.log (1 - p) - Real.log p) + -Real.log p) := by
          congr 2
          ring
    _ = (1 - (1 - θ₁) * p) *
          (Real.exp (-(1 / (1 - θ₁)) * (Real.log (1 - p) - Real.log p)) *
            Real.exp (-Real.log p)) := by
          rw [Real.exp_add]
    _ = (1 - (1 - θ₁) * p) *
          (Real.exp (-(1 / (1 - θ₁)) * (Real.log (1 - p) - Real.log p)) * p⁻¹) := by
          rw [Real.exp_neg, ← hp_eq]
    _ = (1 / p - (1 - θ₁)) *
          Real.exp (-(1 / (1 - θ₁)) * (Real.log (1 - p) - Real.log p)) := by
          field_simp [hp0.ne']

/-- At $p = 1/2$, the left-branch derivative equals $-\theta_1 < 0$. -/
theorem covertObjectiveLeftDeriv_half (θ₁ : ℝ) :
    covertObjectiveLeftDeriv θ₁ (1 / 2) = -θ₁ := by
  rw [covertObjectiveLeftDeriv_def]
  have hlog : Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2)) = 0 := by norm_num
  rw [hlog, mul_zero, Real.exp_zero]
  ring

/-- For $\theta_1 \in (0, 1)$, there exists a unique stationary point $p^* \in (0, 1/2)$ where
`covertObjectiveLeftDeriv θ₁ p* = 0`. -/
theorem existsUnique_covertObjectiveLeftDeriv_eq_zero {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ covertObjectiveLeftDeriv θ₁ p = 0 := by
  have hlim0 := tendsto_covertObjectiveLeftDeriv_nhdsGT_zero hθ₁
  have hev0 : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < covertObjectiveLeftDeriv θ₁ p :=
    (tendsto_order.1 hlim0).1 0 zero_lt_one
  have hev_both : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < covertObjectiveLeftDeriv θ₁ p :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hev0
  obtain ⟨a, ha_mem, ha_pos⟩ := hev_both.exists
  have hab : a < 1 / 2 := ha_mem.2
  have hb_neg : covertObjectiveLeftDeriv θ₁ (1 / 2) < 0 := by
    rw [covertObjectiveLeftDeriv_half]
    linarith [hθ₁.1]
  have hsub : Set.Icc a (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
  have hcont : ContinuousOn (covertObjectiveLeftDeriv θ₁) (Set.Icc a (1 / 2)) := fun x hx ↦
    (hasDerivAt_covertObjectiveLeftDeriv hθ₁ (hsub hx)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (covertObjectiveLeftDeriv θ₁ (1 / 2))
      (covertObjectiveLeftDeriv θ₁ a) := ⟨hb_neg, ha_pos⟩
  obtain ⟨p, hp_mem, hp_zero⟩ := intermediate_value_Ioo' hab.le hcont h0_mem
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha_mem.1.trans hp_mem.1, hp_mem.2⟩
  have hanti := strictAntiOn_covertObjectiveLeftDeriv hθ₁
  refine ⟨p, ⟨hp_ioo, hp_zero⟩, ?_⟩
  rintro p' ⟨hp'_ioo, hp'_zero⟩
  have hp_Ioo01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_ioo.1, hp_ioo.2.trans (by norm_num)⟩
  have hp'_Ioo01 : p' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp'_ioo.1, hp'_ioo.2.trans (by norm_num)⟩
  rcases lt_trichotomy p' p with hlt | rfl | hgt
  · linarith [hanti hp'_Ioo01 hp_Ioo01 hlt]
  · rfl
  · linarith [hanti hp_Ioo01 hp'_Ioo01 hgt]

/-- Unique unconstrained stationary point $p^* \in (0, 1/2)$ of $\overline{\xi^*}(p)$ for a given
ratio $\theta_1 \in (0, 1)$. -/
def interiorOptTransmitProb (θ₁ : ℝ) : ℝ :=
  Classical.epsilon fun p : ℝ ↦
    p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ covertObjectiveLeftDeriv θ₁ p = 0

/-- Definitional unfolding of `interiorOptTransmitProb`. -/
theorem interiorOptTransmitProb_def (θ₁ : ℝ) :
    interiorOptTransmitProb θ₁ =
      Classical.epsilon fun p : ℝ ↦
        p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ covertObjectiveLeftDeriv θ₁ p = 0 :=
  (rfl)

/-- Specification of `interiorOptTransmitProb`: $p^* \in (0, 1/2)$ and
$f'_L(\theta_1, p^*) = 0$. -/
theorem interiorOptTransmitProb_spec {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    interiorOptTransmitProb θ₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      covertObjectiveLeftDeriv θ₁ (interiorOptTransmitProb θ₁) = 0 :=
  Classical.epsilon_spec (existsUnique_covertObjectiveLeftDeriv_eq_zero hθ₁).exists

/-- For $0 < p < p^*$, the left-branch derivative is strictly positive. -/
lemma covertObjectiveLeftDeriv_pos_of_lt {θ₁ p : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp0 : 0 < p) (hp : p < interiorOptTransmitProb θ₁) :
    0 < covertObjectiveLeftDeriv θ₁ p := by
  have hspec := interiorOptTransmitProb_spec hθ₁
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp.trans (hspec.1.2.trans (by norm_num))⟩
  have hopt_mem : interiorOptTransmitProb θ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hspec.1.1, hspec.1.2.trans (by norm_num)⟩
  linarith [strictAntiOn_covertObjectiveLeftDeriv hθ₁ hp_mem hopt_mem hp, hspec.2]

/-- For $p^* < p < 1$, the left-branch derivative is strictly negative. -/
lemma covertObjectiveLeftDeriv_neg_of_gt {θ₁ p : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : interiorOptTransmitProb θ₁ < p) (hp1 : p < 1) :
    covertObjectiveLeftDeriv θ₁ p < 0 := by
  have hspec := interiorOptTransmitProb_spec hθ₁
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hspec.1.1.trans hp, hp1⟩
  have hopt_mem : interiorOptTransmitProb θ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hspec.1.1, hspec.1.2.trans (by norm_num)⟩
  linarith [strictAntiOn_covertObjectiveLeftDeriv hθ₁ hopt_mem hp_mem hp, hspec.2]

/-- `covertObjectiveLeft` is strictly increasing on $(0, p^*]$. -/
theorem strictMonoOn_covertObjectiveLeft {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (covertObjectiveLeft θ₁) (Set.Ioc 0 (interiorOptTransmitProb θ₁)) := by
  have hspec := interiorOptTransmitProb_spec hθ₁
  have hopt1 : interiorOptTransmitProb θ₁ < 1 := hspec.1.2.trans (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (interiorOptTransmitProb θ₁)) ?_ ?_
  · intro p hp
    exact (hasDerivAt_covertObjectiveLeft hθ₁ ⟨hp.1, hp.2.trans_lt hopt1⟩).continuousAt
      |>.continuousWithinAt
  · intro p hp
    rw [interior_Ioc] at hp
    rw [(hasDerivAt_covertObjectiveLeft hθ₁ ⟨hp.1, hp.2.trans hopt1⟩).deriv]
    exact covertObjectiveLeftDeriv_pos_of_lt hθ₁ hp.1 hp.2

/-- `covertObjectiveLeft` is strictly decreasing on $[p^*, 1/2]$. -/
theorem strictAntiOn_covertObjectiveLeft {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (covertObjectiveLeft θ₁) (Set.Icc (interiorOptTransmitProb θ₁) (1 / 2)) := by
  have hspec := interiorOptTransmitProb_spec hθ₁
  refine strictAntiOn_of_deriv_neg (convex_Icc (interiorOptTransmitProb θ₁) (1 / 2)) ?_ ?_
  · intro p hp
    exact (hasDerivAt_covertObjectiveLeft hθ₁
      ⟨hspec.1.1.trans_le hp.1, hp.2.trans_lt (by norm_num)⟩).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    rw [(hasDerivAt_covertObjectiveLeft hθ₁
      ⟨hspec.1.1.trans hp.1, hp.2.trans (by norm_num)⟩).deriv]
    exact covertObjectiveLeftDeriv_neg_of_gt hθ₁ hp.1 (hp.2.trans (by norm_num))

/-- `expectedMinDetectionError` is strictly increasing on $(0, p^*]$. -/
theorem strictMonoOn_expectedMinDetectionError {P_A P_B lam_AW lam_BW : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW) :
    StrictMonoOn (expectedMinDetectionError P_A P_B lam_AW lam_BW)
      (Set.Ioc 0 (interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW))) := by
  have hθ₁ := expDetectionRatio_mem_Ioo hPA hPB hlam_AW hlam_BW
  have hspec := interiorOptTransmitProb_spec hθ₁
  intro x hx y hy hxy
  rw [expectedMinDetectionError_eq_covertObjectiveLeft (hx.2.trans hspec.1.2.le),
    expectedMinDetectionError_eq_covertObjectiveLeft (hy.2.trans hspec.1.2.le)]
  exact strictMonoOn_covertObjectiveLeft hθ₁ hx hy hxy

/-- `expectedMinDetectionError` is strictly decreasing on $[p^*, 1]$ across both pieces
$[p^*, 1/2]$ and $[1/2, 1]$. -/
theorem strictAntiOn_expectedMinDetectionError {P_A P_B lam_AW lam_BW : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW) :
    StrictAntiOn (expectedMinDetectionError P_A P_B lam_AW lam_BW)
      (Set.Icc (interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW)) 1) := by
  have hθ₁ := expDetectionRatio_mem_Ioo hPA hPB hlam_AW hlam_BW
  have hspec := interiorOptTransmitProb_spec hθ₁
  set θ₁ := expDetectionRatio P_A P_B lam_AW lam_BW
  set pStar := interiorOptTransmitProb θ₁
  have hright : StrictAntiOn (fun p : ℝ ↦ (1 - p) * θ₁) (Set.Icc (1 / 2) 1) := by
    intro x _ y _ hxy
    dsimp only
    nlinarith [hθ₁.1]
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 2) with hy_le | hy_gt
  · rw [expectedMinDetectionError_eq_covertObjectiveLeft (hxy.le.trans hy_le),
      expectedMinDetectionError_eq_covertObjectiveLeft hy_le]
    exact strictAntiOn_covertObjectiveLeft hθ₁ ⟨hx.1, hxy.le.trans hy_le⟩ ⟨hy.1, hy_le⟩ hxy
  · rcases le_or_gt x (1 / 2) with hx_le | hx_gt
    · have hhalf_ge : expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) ≤
          expectedMinDetectionError P_A P_B lam_AW lam_BW x := by
        rcases eq_or_lt_of_le hx_le with rfl | hx_lt
        · exact le_rfl
        · rw [expectedMinDetectionError_eq_covertObjectiveLeft hx_le,
            expectedMinDetectionError_eq_covertObjectiveLeft le_rfl]
          exact (strictAntiOn_covertObjectiveLeft hθ₁ ⟨hx.1, hx_le⟩
            ⟨hspec.1.2.le, le_rfl⟩ hx_lt).le
      have hy_eq : expectedMinDetectionError P_A P_B lam_AW lam_BW y = (1 - y) * θ₁ := by
        rw [expectedMinDetectionError_def, ite_eq_right (not_lt.2 hy_gt.le)]
      have hhalf_eq : expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) =
          (1 - (1 / 2 : ℝ)) * θ₁ := by
        rw [expectedMinDetectionError_def, ite_eq_right (lt_irrefl _)]
      have hlt_half : expectedMinDetectionError P_A P_B lam_AW lam_BW y <
          expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) := by
        rw [hy_eq, hhalf_eq]
        exact hright ⟨le_rfl, by norm_num⟩ ⟨hy_gt.le, hy.2⟩ hy_gt
      exact hlt_half.trans_le hhalf_ge
    · have hx_eq : expectedMinDetectionError P_A P_B lam_AW lam_BW x = (1 - x) * θ₁ := by
        rw [expectedMinDetectionError_def, ite_eq_right (not_lt.2 hx_gt.le)]
      have hy_eq : expectedMinDetectionError P_A P_B lam_AW lam_BW y = (1 - y) * θ₁ := by
        rw [expectedMinDetectionError_def, ite_eq_right (not_lt.2 hy_gt.le)]
      rw [hx_eq, hy_eq]
      exact hright ⟨hx_gt.le, hx.2⟩ ⟨hy_gt.le, hy.2⟩ hxy

/-- At $p = 1$, $\overline{\xi^*}(1) = 0$. -/
theorem expectedMinDetectionError_one (P_A P_B lam_AW lam_BW : ℝ) :
    expectedMinDetectionError P_A P_B lam_AW lam_BW 1 = 0 := by
  rw [expectedMinDetectionError_def, ite_eq_right (by norm_num)]
  ring

/-- For every $p \in (0, 1)$, $\overline{\xi^*}(p) > 0$. -/
theorem expectedMinDetectionError_pos_of_mem_Ioo {P_A P_B lam_AW lam_BW p : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < expectedMinDetectionError P_A P_B lam_AW lam_BW p := by
  have hθ₁ := expDetectionRatio_mem_Ioo hPA hPB hlam_AW hlam_BW
  have hspec := interiorOptTransmitProb_spec hθ₁
  set pStar := interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW)
  rcases le_or_gt p pStar with hle | hgt
  · have hhalf_pos : 0 < expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) := by
      rw [expectedMinDetectionError_def, ite_eq_right (lt_irrefl _)]
      nlinarith [hθ₁.1]
    have hpStar_gt : expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) <
        expectedMinDetectionError P_A P_B lam_AW lam_BW pStar :=
      strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
        ⟨le_rfl, hspec.1.2.le.trans (by norm_num)⟩ ⟨hspec.1.2.le, by norm_num⟩ hspec.1.2
    have hp_ge : expectedMinDetectionError P_A P_B lam_AW lam_BW (p / 2) <
        expectedMinDetectionError P_A P_B lam_AW lam_BW p :=
      strictMonoOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
        ⟨half_pos hp.1, (half_lt_self hp.1).le.trans hle⟩ ⟨hp.1, hle⟩ (half_lt_self hp.1)
    have hp2_pos : 0 < expectedMinDetectionError P_A P_B lam_AW lam_BW (p / 2) := by
      have hp2_lt : p / 2 < 1 / 2 := by linarith [hp.2]
      rw [expectedMinDetectionError_def, ite_eq_left hp2_lt]
      have h1p2 : 0 < 1 - p / 2 := by linarith [hp.2]
      have h1θ : 0 < 1 - expDetectionRatio P_A P_B lam_AW lam_BW := sub_pos.2 hθ₁.2
      have hratio_gt : 1 < (1 - p / 2) / (p / 2) := by
        rw [one_lt_div (half_pos hp.1)]
        linarith [hp.2]
      have hlog_pos : 0 < Real.log ((1 - p / 2) / (p / 2)) := Real.log_pos hratio_gt
      have hexp_lt : expTailFactor P_A P_B lam_AW lam_BW (p / 2) <
          Real.exp (-Real.log ((1 - p / 2) / (p / 2))) := by
        rw [expTailFactor_def, Real.exp_lt_exp]
        have ha : 1 < 1 / (1 - expDetectionRatio P_A P_B lam_AW lam_BW) :=
          (one_lt_div h1θ).2 (by linarith [hθ₁.1])
        nlinarith
      have hexp_eq : Real.exp (-Real.log ((1 - p / 2) / (p / 2))) = (p / 2) / (1 - p / 2) := by
        rw [Real.exp_neg, Real.exp_log (div_pos h1p2 (half_pos hp.1)), inv_div]
      rw [hexp_eq] at hexp_lt
      have hmul_lt : (1 - p / 2) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) *
          expTailFactor P_A P_B lam_AW lam_BW (p / 2) <
          (1 - p / 2) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) *
            ((p / 2) / (1 - p / 2)) :=
        mul_lt_mul_of_pos_left hexp_lt (mul_pos h1p2 h1θ)
      have hsimpl : (1 - p / 2) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) *
          ((p / 2) / (1 - p / 2)) =
          (p / 2) * (1 - expDetectionRatio P_A P_B lam_AW lam_BW) := by
        rw [mul_right_comm, mul_div_cancel₀ _ h1p2.ne']
      rw [hsimpl] at hmul_lt
      nlinarith [hθ₁.1, half_pos hp.1]
    linarith
  · rw [← expectedMinDetectionError_one P_A P_B lam_AW lam_BW]
    exact strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
      ⟨hgt.le, hp.2.le⟩ ⟨hspec.1.2.le.trans (by norm_num), le_rfl⟩ hp.2

end ObjectiveCalculus

/-! ### Optimal Transmit Probability Design (Theorem 4 & Remark 2) -/

section OptimalDesign

private lemma strictAntiOn_expectedMinDetectionError_of_half_le {P_A P_B lam_AW lam_BW a b : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (ha : 1 / 2 ≤ a) (hb : b ≤ 1) :
    StrictAntiOn (expectedMinDetectionError P_A P_B lam_AW lam_BW) (Set.Icc a b) := by
  have hθ₁ := expDetectionRatio_mem_Ioo hPA hPB hlam_AW hlam_BW
  have hspec := interiorOptTransmitProb_spec hθ₁
  exact (strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW).mono
    fun _ hx ↦ ⟨hspec.1.2.le.trans (ha.trans hx.1), hx.2.trans hb⟩

private lemma isMaxOn_of_strictMaxOn {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hstrict : ∀ x ∈ s, x ≠ x₀ → f x < f x₀) :
    IsMaxOn f s x₀ := by
  rw [isMaxOn_iff]
  intro x hx
  rcases eq_or_ne x x₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict x hx hne).le

/-- Boundary optimal transmit probability $p^\dagger = \frac{1}{q \delta}$ (`creation1.tex:356`). -/
def pDagger (q δ : ℝ) : ℝ :=
  1 / (q * δ)

/-- Definitional unfolding of `pDagger`. -/
theorem pDagger_def (q δ : ℝ) : pDagger q δ = 1 / (q * δ) :=
  (rfl)

/-- Optimal transmit probability $p'' = \arg\max_{1/(q\delta) \le p < 1/2} \overline{\xi^*}(p)$
on the left branch (Eq. `(25)`, `creation1.tex:376`, repaired to maximize the true objective
$\overline{\xi^*}$). By strict unimodality around $p^*$, $p'' = \max(p^\dagger, p^*)$. -/
def pDoublePrime (P_A P_B lam_AW lam_BW q δ : ℝ) : ℝ :=
  max (pDagger q δ) (interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW))

/-- Definitional unfolding of `pDoublePrime`. -/
theorem pDoublePrime_def (P_A P_B lam_AW lam_BW q δ : ℝ) :
    pDoublePrime P_A P_B lam_AW lam_BW q δ =
      max (pDagger q δ) (interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW)) :=
  (rfl)

/-- Comparison rule $p^\ddagger$ between $p' = 1/2$ (with value $\xi'$) and $p''$ (with value
$\xi''$) (Eq. `(26)`, `creation1.tex:380-384`). -/
def pDoubleDagger (P_A P_B lam_AW lam_BW q δ : ℝ) : ℝ :=
  if expectedMinDetectionError P_A P_B lam_AW lam_BW (pDoublePrime P_A P_B lam_AW lam_BW q δ) ≤
      expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) then
    1 / 2
  else
    pDoublePrime P_A P_B lam_AW lam_BW q δ

/-- Definitional unfolding of `pDoubleDagger`. -/
theorem pDoubleDagger_def (P_A P_B lam_AW lam_BW q δ : ℝ) :
    pDoubleDagger P_A P_B lam_AW lam_BW q δ =
      if expectedMinDetectionError P_A P_B lam_AW lam_BW
          (pDoublePrime P_A P_B lam_AW lam_BW q δ) ≤
          expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) then
        1 / 2
      else
        pDoublePrime P_A P_B lam_AW lam_BW q δ :=
  (rfl)

/-- Optimal transmit probability $p^*$ of Problem P1 across the three regimes of Theorem 4
(`creation1.tex:349-356`, `Table.eps.png`). -/
def optimalTransmitProb (P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ) : ℝ :=
  let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  if δ ≤ 2 then
    pDagger q δ
  else if P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) then
    pDagger q δ
  else
    pDoubleDagger P_A P_B lam_AW lam_BW q δ

/-- Definitional unfolding of `optimalTransmitProb`. -/
theorem optimalTransmitProb_def (P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ) :
    optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ =
      let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
      if δ ≤ 2 then
        pDagger q δ
      else if P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) then
        pDagger q δ
      else
        pDoubleDagger P_A P_B lam_AW lam_BW q δ :=
  (rfl)

/-- When $1/(q\delta) < 1/2$, `pDoublePrime` lies in $[1/(q\delta), 1/2)$, strictly maximizes
`expectedMinDetectionError` over $[1/(q\delta), 1/2)$, and achieves strictly larger detection
error probability than $p' = 1/2$ ($\xi' < \xi''$). -/
theorem pDoublePrime_isMaxOn_Ico_half {P_A P_B lam_AW lam_BW q δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hq : 0 < q) (hδ : 0 < δ) (hlow : 1 / (q * δ) < 1 / 2) :
    pDoublePrime P_A P_B lam_AW lam_BW q δ ∈ Set.Ico (1 / (q * δ)) (1 / 2) ∧
      IsMaxOn (expectedMinDetectionError P_A P_B lam_AW lam_BW)
        (Set.Ico (1 / (q * δ)) (1 / 2)) (pDoublePrime P_A P_B lam_AW lam_BW q δ) ∧
      (∀ p ∈ Set.Ico (1 / (q * δ)) (1 / 2), p ≠ pDoublePrime P_A P_B lam_AW lam_BW q δ →
        expectedMinDetectionError P_A P_B lam_AW lam_BW p <
          expectedMinDetectionError P_A P_B lam_AW lam_BW
            (pDoublePrime P_A P_B lam_AW lam_BW q δ)) ∧
      expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) <
        expectedMinDetectionError P_A P_B lam_AW lam_BW
          (pDoublePrime P_A P_B lam_AW lam_BW q δ) := by
  have hθ₁ := expDetectionRatio_mem_Ioo hPA hPB hlam_AW hlam_BW
  have hspec := interiorOptTransmitProb_spec hθ₁
  set pStar := interiorOptTransmitProb (expDetectionRatio P_A P_B lam_AW lam_BW)
  set p2 := pDoublePrime P_A P_B lam_AW lam_BW q δ
  have ha0 : 0 < 1 / (q * δ) := div_pos one_pos (mul_pos hq hδ)
  have hp2_mem : p2 ∈ Set.Ico (1 / (q * δ)) (1 / 2) := by
    dsimp only [p2, pDoublePrime, pDagger]
    exact ⟨le_max_left _ _, max_lt hlow hspec.1.2⟩
  have hstrict_uniq : ∀ p ∈ Set.Ico (1 / (q * δ)) (1 / 2), p ≠ p2 →
      expectedMinDetectionError P_A P_B lam_AW lam_BW p <
        expectedMinDetectionError P_A P_B lam_AW lam_BW p2 := by
    intro p hp hpne
    have hp0 : 0 < p := ha0.trans_le hp.1
    rcases le_total (1 / (q * δ)) pStar with hle | hge
    · have hp2_eq : p2 = pStar := max_eq_right hle
      rw [hp2_eq] at hpne ⊢
      rcases lt_trichotomy p pStar with hlt | rfl | hgt
      · exact strictMonoOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
          ⟨hp0, hlt.le⟩ ⟨hspec.1.1, le_rfl⟩ hlt
      · exact (hpne rfl).elim
      · exact strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
          ⟨le_rfl, hspec.1.2.le.trans (by norm_num)⟩ ⟨hgt.le, hp.2.le.trans (by norm_num)⟩ hgt
    · have hp2_eq : p2 = 1 / (q * δ) := max_eq_left hge
      rw [hp2_eq] at hpne ⊢
      have hgt : 1 / (q * δ) < p := lt_of_le_of_ne hp.1 (Ne.symm hpne)
      exact strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
        ⟨hge, hlow.le.trans (by norm_num)⟩
        ⟨hge.trans hgt.le, hp.2.le.trans (by norm_num)⟩ hgt
  have hhalf_lt : expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) <
      expectedMinDetectionError P_A P_B lam_AW lam_BW p2 := by
    have hp2_ge_pStar : pStar ≤ p2 := le_max_right _ _
    exact strictAntiOn_expectedMinDetectionError hPA hPB hlam_AW hlam_BW
      ⟨hp2_ge_pStar, hp2_mem.2.le.trans (by norm_num)⟩
      ⟨hspec.1.2.le, by norm_num⟩ hp2_mem.2
  exact ⟨hp2_mem, isMaxOn_of_strictMaxOn hstrict_uniq, hstrict_uniq, hhalf_lt⟩

/-- Because $\xi' < \xi''$ strictly whenever $1/(q\delta) < 1/2$, `pDoubleDagger` always selects
$p''$ (`creation1.tex:380-384`). -/
theorem pDoubleDagger_eq_pDoublePrime {P_A P_B lam_AW lam_BW q δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hq : 0 < q) (hδ : 0 < δ) (hlow : 1 / (q * δ) < 1 / 2) :
    pDoubleDagger P_A P_B lam_AW lam_BW q δ = pDoublePrime P_A P_B lam_AW lam_BW q δ := by
  have hlt := (pDoublePrime_isMaxOn_Ico_half hPA hPB hlam_AW hlam_BW hq hδ hlow).2.2.2
  rw [pDoubleDagger_def, ite_eq_right (not_le.2 hlt)]

/-- Feasibility and strict global optimality of a transmit probability `pOpt` for Problem P1
(Eq. `(24)`, `creation1.tex:338-345`). -/
def isUniqueOptimalTransmitProb (P_A P_B lam_AW lam_BW q δ pOpt : ℝ) : Prop :=
  isFeasibleTransmitProb q δ pOpt ∧
    IsMaxOn (expectedMinDetectionError P_A P_B lam_AW lam_BW)
      {p : ℝ | isFeasibleTransmitProb q δ p} pOpt ∧
    (∀ p : ℝ, isFeasibleTransmitProb q δ p → p ≠ pOpt →
      expectedMinDetectionError P_A P_B lam_AW lam_BW p <
        expectedMinDetectionError P_A P_B lam_AW lam_BW pOpt)

/-- Definitional unfolding of `isUniqueOptimalTransmitProb`. -/
theorem isUniqueOptimalTransmitProb_def (P_A P_B lam_AW lam_BW q δ pOpt : ℝ) :
    isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt ↔
      isFeasibleTransmitProb q δ pOpt ∧
        IsMaxOn (expectedMinDetectionError P_A P_B lam_AW lam_BW)
          {p : ℝ | isFeasibleTransmitProb q δ p} pOpt ∧
        (∀ p : ℝ, isFeasibleTransmitProb q δ p → p ≠ pOpt →
          expectedMinDetectionError P_A P_B lam_AW lam_BW p <
            expectedMinDetectionError P_A P_B lam_AW lam_BW pOpt) :=
  Iff.rfl

private lemma isUniqueOptimalTransmitProb_pDagger {P_A P_B lam_AW lam_BW q δ pOpt : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hq0 : 0 < q) (hδ0 : 0 < δ)
    (hpOpt_eq : pOpt = pDagger q δ) (hp_ge_half : 1 / 2 ≤ pDagger q δ)
    (hp_le_one : pDagger q δ ≤ 1) :
    isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt := by
  have hfeas : isFeasibleTransmitProb q δ pOpt := by
    rw [hpOpt_eq, isFeasibleTransmitProb_iff hq0 hδ0]
    exact ⟨le_rfl, hp_le_one⟩
  have hanti := strictAntiOn_expectedMinDetectionError_of_half_le hPA hPB hlam_AW hlam_BW
    hp_ge_half le_rfl
  have hstrict : ∀ p : ℝ, isFeasibleTransmitProb q δ p → p ≠ pOpt →
      expectedMinDetectionError P_A P_B lam_AW lam_BW p <
        expectedMinDetectionError P_A P_B lam_AW lam_BW pOpt := by
    intro p hp hpne
    rw [isFeasibleTransmitProb_iff hq0 hδ0] at hp
    rw [hpOpt_eq] at hpne ⊢
    exact hanti ⟨le_rfl, hp_le_one⟩ hp (lt_of_le_of_ne hp.1 (Ne.symm hpne))
  exact ⟨hfeas, isMaxOn_of_strictMaxOn hstrict, hstrict⟩

/-- **Theorem 4, Regime 1** (`creation1.tex:349-368`, `Table.eps.png`): for $\delta \in (1, 2]$ and
$P_A \ge \rho_1$, $p^* = p^\dagger = 1/(q\delta)$ is the unique global maximizer of Problem P1. -/
theorem theorem4_regime1_pDagger {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hδ1 : 1 < δ) (hδ2 : δ ≤ 2)
    (hPA_ge : powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) ≤ P_A) :
    let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
    let pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
    pOpt = pDagger q δ ∧ isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt := by
  dsimp only
  set q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  set pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
  have hδ0 : 0 < δ := by linarith
  have hq0 : 0 < q := decodingSuccessProb_pos hPA hPB.le hφ hlam_AB hlam_BB hR.le
  have hq1 : q < 1 := decodingSuccessProb_lt_one hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg
  have hα1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 hδ1⟩
  have hq_ge : 1 / δ ≤ q :=
    (powerThresholdOfTarget_le_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα1).1 hPA_ge
  have hpOpt_eq : pOpt = pDagger q δ := by
    dsimp only [pOpt]
    rw [optimalTransmitProb_def]
    dsimp only
    rw [ite_eq_left hδ2]
  have hp_ge_half : 1 / 2 ≤ pDagger q δ := by
    rw [pDagger_def, one_div_le_one_div two_pos (mul_pos hq0 hδ0)]
    nlinarith
  have hp_le_one : pDagger q δ ≤ 1 := by
    rw [pDagger_def, div_le_one (mul_pos hq0 hδ0)]
    rw [div_le_iff₀ hδ0] at hq_ge
    linarith [show q * δ = δ * q by ring]
  exact ⟨hpOpt_eq, isUniqueOptimalTransmitProb_pDagger hPA hPB hlam_AW hlam_BW hq0 hδ0
    hpOpt_eq hp_ge_half hp_le_one⟩

/-- **Theorem 4, Regime 2** (`creation1.tex:349-368`, `Table.eps.png`): for $\delta > 2$ and
$\rho_1 \le P_A \le \rho_2$, $p^* = p^\dagger = 1/(q\delta)$ is the unique global maximizer of
Problem P1. -/
theorem theorem4_regime2_pDagger {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hδ2 : 2 < δ)
    (hPA_ge : powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) ≤ P_A)
    (hPA_le : P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ)) :
    let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
    let pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
    pOpt = pDagger q δ ∧ isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt := by
  dsimp only
  set q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  set pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
  have hδ0 : 0 < δ := by linarith
  have hq0 : 0 < q := decodingSuccessProb_pos hPA hPB.le hφ hlam_AB hlam_BB hR.le
  have hα1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 (by linarith)⟩
  have hα2 : 2 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos two_pos hδ0, (div_lt_one hδ0).2 hδ2⟩
  have hq_ge : 1 / δ ≤ q :=
    (powerThresholdOfTarget_le_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα1).1 hPA_ge
  have hq_le : q ≤ 2 / δ :=
    (le_powerThresholdOfTarget_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα2).1 hPA_le
  have hpOpt_eq : pOpt = pDagger q δ := by
    dsimp only [pOpt]
    rw [optimalTransmitProb_def]
    dsimp only
    rw [ite_eq_right (not_le.2 hδ2), ite_eq_left hPA_le]
  have hp_ge_half : 1 / 2 ≤ pDagger q δ := by
    rw [pDagger_def, one_div_le_one_div two_pos (mul_pos hq0 hδ0)]
    rw [le_div_iff₀ hδ0] at hq_le
    exact hq_le
  have hp_le_one : pDagger q δ ≤ 1 := by
    rw [pDagger_def, div_le_one (mul_pos hq0 hδ0)]
    rw [div_le_iff₀ hδ0] at hq_ge
    linarith [show q * δ = δ * q by ring]
  exact ⟨hpOpt_eq, isUniqueOptimalTransmitProb_pDagger hPA hPB hlam_AW hlam_BW hq0 hδ0
    hpOpt_eq hp_ge_half hp_le_one⟩

/-- **Theorem 4, Regime 3** (Eqs. `(25)`–`(26)`, `creation1.tex:349-387`, Table 1): for
$\delta > 2$ and $P_A > \rho_2$, $p^* = p^\ddagger = p''$ is the unique global maximizer of
Problem P1, and $\xi'' > \xi'$ strictly. -/
theorem theorem4_regime3_pDoubleDagger {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hδ2 : 2 < δ)
    (hPA_gt : powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) < P_A) :
    let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
    let pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
    pOpt = pDoubleDagger P_A P_B lam_AW lam_BW q δ ∧
      pDoubleDagger P_A P_B lam_AW lam_BW q δ = pDoublePrime P_A P_B lam_AW lam_BW q δ ∧
      isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt := by
  dsimp only
  set q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  set pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
  have hδ0 : 0 < δ := by linarith
  have hq0 : 0 < q := decodingSuccessProb_pos hPA hPB.le hφ hlam_AB hlam_BB hR.le
  have hα2 : 2 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos two_pos hδ0, (div_lt_one hδ0).2 hδ2⟩
  have hq_gt : 2 / δ < q :=
    (powerThresholdOfTarget_lt_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα2).1 hPA_gt
  have hlow : 1 / (q * δ) < 1 / 2 := by
    rw [one_div_lt_one_div (mul_pos hq0 hδ0) two_pos]
    rw [div_lt_iff₀ hδ0] at hq_gt
    exact hq_gt
  have hpOpt_eq : pOpt = pDoubleDagger P_A P_B lam_AW lam_BW q δ := by
    dsimp only [pOpt]
    rw [optimalTransmitProb_def]
    dsimp only
    rw [ite_eq_right (not_le.2 hδ2), ite_eq_right (not_le.2 hPA_gt)]
  have hpdd_eq : pDoubleDagger P_A P_B lam_AW lam_BW q δ = pDoublePrime P_A P_B lam_AW lam_BW q δ :=
    pDoubleDagger_eq_pDoublePrime hPA hPB hlam_AW hlam_BW hq0 hδ0 hlow
  have hleft := pDoublePrime_isMaxOn_Ico_half hPA hPB hlam_AW hlam_BW hq0 hδ0 hlow
  have hfeas : isFeasibleTransmitProb q δ pOpt := by
    rw [hpOpt_eq, hpdd_eq, isFeasibleTransmitProb_iff hq0 hδ0]
    exact ⟨hleft.1.1, hleft.1.2.le.trans (by norm_num)⟩
  have hanti := strictAntiOn_expectedMinDetectionError_of_half_le hPA hPB hlam_AW hlam_BW
    le_rfl le_rfl
  have hstrict : ∀ p : ℝ, isFeasibleTransmitProb q δ p → p ≠ pOpt →
      expectedMinDetectionError P_A P_B lam_AW lam_BW p <
        expectedMinDetectionError P_A P_B lam_AW lam_BW pOpt := by
    intro p hp hpne
    rw [isFeasibleTransmitProb_iff hq0 hδ0] at hp
    rw [hpOpt_eq, hpdd_eq] at hpne ⊢
    rcases lt_or_ge p (1 / 2) with hlt_half | hge_half
    · exact hleft.2.2.1 p ⟨hp.1, hlt_half⟩ hpne
    · have hright_le : expectedMinDetectionError P_A P_B lam_AW lam_BW p ≤
          expectedMinDetectionError P_A P_B lam_AW lam_BW (1 / 2) := by
        rcases eq_or_lt_of_le hge_half with rfl | hgt_half
        · exact le_rfl
        · exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hge_half, hp.2⟩ hgt_half).le
      exact hright_le.trans_lt hleft.2.2.2
  exact ⟨hpOpt_eq, hpdd_eq, hfeas, isMaxOn_of_strictMaxOn hstrict, hstrict⟩

/-- **Unified Theorem 4 (Eqs. `(25)`–`(26)`, Table 1)** (`creation1.tex:349-387`): for any
$\delta > 1$ and $P_A \ge \rho_1$, `optimalTransmitProb` is feasible, strictly maximizes
`expectedMinDetectionError` over all feasible transmit probabilities in Problem P1, and satisfies
the three-row table classification of Table 1 (`Table.eps`). -/
theorem theorem4_optimalTransmitProb {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq)
    (hδ1 : 1 < δ)
    (hPA_ge : powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) ≤ P_A) :
    let q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
    let pOpt := optimalTransmitProb P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ
    isUniqueOptimalTransmitProb P_A P_B lam_AW lam_BW q δ pOpt ∧
      (δ ≤ 2 → pOpt = pDagger q δ) ∧
      (2 < δ → P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) →
        pOpt = pDagger q δ) ∧
      (2 < δ → powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) < P_A →
        pOpt = pDoubleDagger P_A P_B lam_AW lam_BW q δ ∧
          pOpt = pDoublePrime P_A P_B lam_AW lam_BW q δ) := by
  dsimp only
  rcases le_or_gt δ 2 with hδ2 | hδ2
  · have h1 := theorem4_regime1_pDagger hPA hPB hφ hσ hlam_AB hlam_BB hlam_AW hlam_BW hR hdeg
      hδ1 hδ2 hPA_ge
    dsimp only at h1
    refine ⟨h1.2, fun _ ↦ h1.1,
      fun hlt ↦ ((not_lt.2 hδ2 : ¬ 2 < δ) hlt).elim,
      fun hlt ↦ ((not_lt.2 hδ2 : ¬ 2 < δ) hlt).elim⟩
  · rcases le_or_gt P_A (powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ)) with
      hPA2 | hPA2
    · have h2 := theorem4_regime2_pDagger hPA hPB hφ hσ hlam_AB hlam_BB hlam_AW hlam_BW hR hdeg
        hδ2 hPA_ge hPA2
      dsimp only at h2
      refine ⟨h2.2,
        fun hle ↦ ((not_le.2 hδ2 : ¬ δ ≤ 2) hle).elim, fun _ _ ↦ h2.1,
        fun _ hgt ↦ ((not_lt.2 hPA2 :
          ¬ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ) < P_A) hgt).elim⟩
    · have h3 := theorem4_regime3_pDoubleDagger hPA hPB hφ hσ hlam_AB hlam_BB hlam_AW hlam_BW hR
        hdeg hδ2 hPA2
      dsimp only at h3
      refine ⟨h3.2.2,
        fun hle ↦ ((not_le.2 hδ2 : ¬ δ ≤ 2) hle).elim,
        fun _ hle ↦ ((not_le.2 hPA2 :
          ¬ P_A ≤ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (2 / δ)) hle).elim,
        fun _ _ ↦ ⟨h3.1, h3.1.trans h3.2.1⟩⟩

/-- **Remark 2 (Necessary and sufficient condition for positive covertness)**
(`creation1.tex:391`): there exists a feasible transmit probability $p$ achieving strictly
positive expected detection error probability $\overline{\xi^*}(p) > 0$ if and only if
$\delta > 1$ and $P_A > \rho_1$. -/
theorem remark2_pos_expectedMinDetectionError_iff
    {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hδ0 : 0 < δ) :
    (1 < δ ∧ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) < P_A) ↔
      ∃ p : ℝ,
        isFeasibleTransmitProb (decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R) δ p ∧
          0 < expectedMinDetectionError P_A P_B lam_AW lam_BW p := by
  set q := decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R
  have hq0 : 0 < q := decodingSuccessProb_pos hPA hPB.le hφ hlam_AB hlam_BB hR.le
  have hq1 : q < 1 := decodingSuccessProb_lt_one hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg
  constructor
  · rintro ⟨hδ1, hPA_gt⟩
    have hα1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 hδ1⟩
    have hq_gt : 1 / δ < q :=
      (powerThresholdOfTarget_lt_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα1).1 hPA_gt
    have hp_lt_one : 1 / (q * δ) < 1 := by
      rw [div_lt_one (mul_pos hq0 hδ0)]
      rw [div_lt_iff₀ hδ0] at hq_gt
      linarith [show q * δ = δ * q by ring]
    refine ⟨1 / (q * δ), ?_, ?_⟩
    · rw [isFeasibleTransmitProb_iff hq0 hδ0]
      exact ⟨le_rfl, hp_lt_one.le⟩
    · exact expectedMinDetectionError_pos_of_mem_Ioo hPA hPB hlam_AW hlam_BW
        ⟨div_pos one_pos (mul_pos hq0 hδ0), hp_lt_one⟩
  · rintro ⟨p, hp_feas, hobj_pos⟩
    have hδ1 : 1 < δ := by
      by_contra! hδ_le
      exact not_exists_isFeasibleTransmitProb_of_le_one hq0 hq1 hδ_le ⟨p, hp_feas⟩
    have hα1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 hδ1⟩
    rw [isFeasibleTransmitProb_iff hq0 hδ0] at hp_feas
    have hp_lt_one : p < 1 := by
      rcases eq_or_lt_of_le hp_feas.2 with rfl | hlt
      · rw [expectedMinDetectionError_one] at hobj_pos
        linarith
      · exact hlt
    have hlow_lt_one : 1 / (q * δ) < 1 := hp_feas.1.trans_lt hp_lt_one
    rw [div_lt_one (mul_pos hq0 hδ0)] at hlow_lt_one
    have hq_gt : 1 / δ < q := by
      rw [div_lt_iff₀ hδ0]
      linarith [show δ * q = q * δ by ring]
    exact ⟨hδ1,
      (powerThresholdOfTarget_lt_iff hPA hPB.le hφ hσ hlam_AB hlam_BB hR hdeg hα1).2 hq_gt⟩

/-- **Remark 2 (Necessity of $\delta > 1$ and $P_A \ge \rho_1$)** (`creation1.tex:391`). -/
theorem remark2_necessary_of_pos
    {P_A P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ : ℝ}
    (hPA : 0 < P_A) (hPB : 0 < P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hlam_AW : 0 < lam_AW) (hlam_BW : 0 < lam_BW)
    (hR : 0 < R) (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hδ0 : 0 < δ)
    (hex : ∃ p : ℝ,
      isFeasibleTransmitProb (decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R) δ p ∧
        0 < expectedMinDetectionError P_A P_B lam_AW lam_BW p) :
    1 < δ ∧ powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ) ≤ P_A := by
  have h := (remark2_pos_expectedMinDetectionError_iff hPA hPB hφ hσ hlam_AB hlam_BB hlam_AW
    hlam_BW hR hdeg hδ0).2 hex
  exact ⟨h.1, h.2.le⟩

/-- **Remark 2 (Boundary behavior at $P_A = \rho_1$)** (`creation1.tex:391`): when $\delta > 1$ and
$P_A = \rho_1$, the unique feasible transmit probability is $p = 1$, at which
$\overline{\xi^*}(1) = 0$. -/
theorem remark2_boundary_eq_thresholdOne
    {P_B φ σ_B_sq lam_AB lam_BB lam_AW lam_BW R δ p : ℝ}
    (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) (hδ1 : 1 < δ)
    (hp : isFeasibleTransmitProb
      (decodingSuccessProb (powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ))
        P_B φ σ_B_sq lam_AB lam_BB R) δ p) :
    p = 1 ∧
      expectedMinDetectionError
        (powerThresholdOfTarget P_B φ σ_B_sq lam_AB lam_BB R (1 / δ))
        P_B lam_AW lam_BW p = 0 := by
  have hδ0 : 0 < δ := by linarith
  have hα1 : 1 / δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hδ0, (div_lt_one hδ0).2 hδ1⟩
  have hspec := powerThresholdOfTarget_spec hPB hφ hσ hlam_AB hlam_BB hR hdeg hα1
  have hq0 : 0 < 1 / δ := div_pos one_pos hδ0
  rw [hspec.2, isFeasibleTransmitProb_iff hq0 hδ0] at hp
  have hlow1 : 1 / ((1 / δ) * δ) = 1 := by
    field_simp [hδ0.ne']
  rw [hlow1] at hp
  have hp1 : p = 1 := le_antisymm hp.2 hp.1
  refine ⟨hp1, ?_⟩
  rw [hp1]
  exact expectedMinDetectionError_one _ _ _ _

end OptimalDesign

end Papers.arxiv_2006_12159
