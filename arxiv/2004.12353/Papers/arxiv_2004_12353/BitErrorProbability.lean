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
public import PaperLib.Probability.GaussianTail.ExponentialExpectation
public import Mathlib.Data.Fin.VecNotation

/-!
# Bit Error Probability Analysis for Reversed and Conventional DF-NOMA

This module formalizes Section III.C of Ferdi Kara and Hakan Kaya, *Improved User Fairness in
Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect SIC*
(`arXiv:2004.12353v1`), under standard Lean axioms:

1. **Two-hop end-to-end bit error law** (Eqs. (30)–(32)): the inclusion-exclusion / symmetric-
   difference identity $P(E_1 \triangle E_2) = p_1 (1 - p_2) + (1 - p_1) p_2$ for independent
   single-hop bit error events, together with symmetry, inclusion-exclusion, bounds in
   $(0, 1/2)$, strict monotonicity on $[0, 1/2)$, and vanishing limits.
2. **Conditional and Rayleigh-averaged BEP linear combinations** (Eqs. (33)–(40)): finite
   weighted combinations $\sum_q \varsigma_q Q(\sqrt{2 \nu_q \rho \gamma})$ and their exact
   closed-form expectations
   $\sum_q (\varsigma_q / 2)(1 - \sqrt{\nu_q \rho \sigma^2 / (1 + \nu_q \rho \sigma^2)})$ under
   exponential fading power $\gamma \sim \mathrm{Exp}(\sigma^{-2})$ and `RelayFadingProcess`.
3. **Exact QPSK ($M_1 = M_2 = 4$) NOMA detection and BEP coefficients**: unit-energy Gray-coded
   QPSK constellation, equivalence of sign-based detection on $\mathrm{Re}(y / h)$ with Euclidean
   maximum-likelihood detection (`mlMetric`), and first-principles derivation from complex AWGN
   of both the higher-power symbol ML BEP (`qpskFarCondBep`, 2 terms) and the lower-power symbol
   post-SIC ML BEP (`qpskNearCondBep`, 5 terms).
4. **End-to-end QPSK ABEPs for R-DFNOMA and C-DFNOMA** (Eqs. (41)–(42)): exact expressions for
   both users under both schemes, strict bounds in $(0, 1/2)$, and high-SNR limits as
   $\rho \to \infty$.

## Main declarations

* `Papers.arxiv_2004_12353.e2eBep`, `Papers.arxiv_2004_12353.measureReal_symmDiff_eq_e2eBep`:
  two-hop end-to-end bit error combination rule and event-level symmetric-difference derivation.
* `Papers.arxiv_2004_12353.condBepSum`, `Papers.arxiv_2004_12353.avgBepSum`,
  `Papers.arxiv_2004_12353.integral_condBepSum_expMeasure`,
  `Papers.arxiv_2004_12353.HasLaw.integral_condBepSum_expMeasure`: general conditional and
  Rayleigh-averaged BEP linear combinations.
* `Papers.arxiv_2004_12353.qpskSymbol`, `Papers.arxiv_2004_12353.qpskHardBitI`,
  `Papers.arxiv_2004_12353.qpskFarCondBep`, `Papers.arxiv_2004_12353.qpskNearCondBep`,
  `Papers.arxiv_2004_12353.qpskFar_avg_bitErrorProb_eq_qpskFarCondBep`,
  `Papers.arxiv_2004_12353.qpskNear_avg_bitErrorProb_eq_qpskNearCondBep`: Gray-coded QPSK
  constellation and first-principles AWGN derivations of the 2-term ML and 5-term SIC+ML
  conditional BEPs.
* `Papers.arxiv_2004_12353.qpskAvgBepFar`, `Papers.arxiv_2004_12353.qpskAvgBepNear`,
  `Papers.arxiv_2004_12353.qpskE2eBepR1`, `Papers.arxiv_2004_12353.qpskE2eBepR2`,
  `Papers.arxiv_2004_12353.qpskE2eBepC1`, `Papers.arxiv_2004_12353.qpskE2eBepC2`: single-hop
  and end-to-end QPSK average bit error probabilities, strict $(0, 1/2)$ bounds, and high-SNR
  vanishing limits.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section III.C, Eqs. (30)–(32) (`kara_draft.tex:710-736`): `e2eBep`,
  `measureReal_symmDiff_eq_e2eBep`.
* Section III.C, Eqs. (33)–(40) (`kara_draft.tex:737-770`): `condBepSum`, `avgBepSum`,
  `integral_condBepSum_expMeasure`, `qpskFarCondBep`, `qpskNearCondBep`.
* Section III.C, Eqs. (41)–(42) (`kara_draft.tex:771-789`): `qpskE2eBepR1`, `qpskE2eBepR2`,
  `qpskE2eBepC1`, `qpskE2eBepC2`.

## Formalization notes

* `kara_draft.tex:748`, `757`, and `769`: in the QPSK ($M_1 = M_2 = 4$) scale vector
  $\nu_{2,q}^{(s,r)}$ for the SIC-detected symbol (after Eq. (35)), the source text swaps
  $\alpha_1$ and $\alpha_2$ (writing $(\sqrt{\alpha_2} \mp \sqrt{\alpha_1})^2 / 2$ and
  $(2\sqrt{\alpha_2} \mp \sqrt{\alpha_1})^2 / 2$ instead of $(\sqrt{\alpha_1} \mp
  \sqrt{\alpha_2})^2 / 2$ and $(2\sqrt{\alpha_1} \mp \sqrt{\alpha_2})^2 / 2$). In Phase 2,
  `kara_draft.tex:757` copies $\nu_{1,q}^{(s,r)}$ into $\nu_{2,q}^{(r,2)}$ and
  `kara_draft.tex:769` (printed after Eq. (40), governing Eqs. (39)–(40)) copies
  $\nu_{2,q}^{(s,r)}$ unchanged into $\nu_{1,q}^{(r,1)}$ without substituting
  $(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$. Because R-DFNOMA allocates higher power to
  $x_1$ in Phase 1 ($\alpha_1 > \alpha_2 > 0$) and to $\hat{x}_2$ in Phase 2
  ($\beta_2 > \beta_1 > 0$), the higher-power weight $w_{\mathrm{hi}}$ entering the
  $2\sqrt{w_{\mathrm{hi}}} \mp \sqrt{w_{\mathrm{lo}}}$ terms is $\alpha_1$ in Phase 1 and
  $\beta_2$ in Phase 2 (`qpskNearNu`). See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2004_12353

/-! ### 1. Two-hop end-to-end bit error law (Eqs. (30)–(32)) -/

/-- Two-hop end-to-end bit error probability $p_1(1 - p_2) + (1 - p_1)p_2$ when bit errors on
the two independent hops cancel modulo $2$ (Eq. (32), `kara_draft.tex:733`). -/
def e2eBep (pHop1 pHop2 : ℝ) : ℝ :=
  pHop1 * (1 - pHop2) + (1 - pHop1) * pHop2

/-- Unfolding formula for `e2eBep`. -/
theorem e2eBep_def (pHop1 pHop2 : ℝ) :
    e2eBep pHop1 pHop2 = pHop1 * (1 - pHop2) + (1 - pHop1) * pHop2 := by
  unfold e2eBep; rfl

/-- Evaluation lemma for `e2eBep`. -/
@[simp]
theorem e2eBep_apply (pHop1 pHop2 : ℝ) :
    e2eBep pHop1 pHop2 = pHop1 * (1 - pHop2) + (1 - pHop1) * pHop2 := by
  unfold e2eBep; rfl

/-- Symmetry of `e2eBep` in the two hop error probabilities. -/
theorem e2eBep_comm (pHop1 pHop2 : ℝ) : e2eBep pHop1 pHop2 = e2eBep pHop2 pHop1 := by
  simp only [e2eBep_apply]
  ring

/-- Inclusion-exclusion expansion $p_1 + p_2 - 2 p_1 p_2$ of `e2eBep`, reflecting the
double-error cancellation in Eq. (30) (`kara_draft.tex:713`). -/
theorem e2eBep_eq_add_sub_two_mul (pHop1 pHop2 : ℝ) :
    e2eBep pHop1 pHop2 = pHop1 + pHop2 - 2 * pHop1 * pHop2 := by
  simp only [e2eBep_apply]
  ring

/-- Centered factorization $1/2 - 2(1/2 - p_1)(1/2 - p_2)$ of `e2eBep`. -/
theorem e2eBep_eq_half_sub_two_mul (pHop1 pHop2 : ℝ) :
    e2eBep pHop1 pHop2 = 1 / 2 - 2 * (1 / 2 - pHop1) * (1 / 2 - pHop2) := by
  simp only [e2eBep_apply]
  ring

/-- `e2eBep` is nonnegative whenever both hop error probabilities lie in $[0, 1]$. -/
theorem e2eBep_nonneg {pHop1 pHop2 : ℝ} (h1_nonneg : 0 ≤ pHop1) (h1_le : pHop1 ≤ 1)
    (h2_nonneg : 0 ≤ pHop2) (h2_le : pHop2 ≤ 1) :
    0 ≤ e2eBep pHop1 pHop2 := by
  rw [e2eBep_apply]
  nlinarith

/-- `e2eBep` is strictly positive whenever both hop error probabilities lie in $(0, 1)$. -/
theorem e2eBep_pos {pHop1 pHop2 : ℝ} (h1_pos : 0 < pHop1) (h1_lt : pHop1 < 1)
    (h2_pos : 0 < pHop2) (h2_lt : pHop2 < 1) :
    0 < e2eBep pHop1 pHop2 := by
  rw [e2eBep_apply]
  nlinarith

/-- `e2eBep` is at most $1/2$ whenever both hop error probabilities are at most $1/2$. -/
theorem e2eBep_le_half {pHop1 pHop2 : ℝ} (h1_le : pHop1 ≤ 1 / 2) (h2_le : pHop2 ≤ 1 / 2) :
    e2eBep pHop1 pHop2 ≤ 1 / 2 := by
  rw [e2eBep_eq_half_sub_two_mul]
  nlinarith

/-- `e2eBep` is strictly less than $1/2$ whenever both hop error probabilities are $< 1/2$. -/
theorem e2eBep_lt_half {pHop1 pHop2 : ℝ} (h1_lt : pHop1 < 1 / 2) (h2_lt : pHop2 < 1 / 2) :
    e2eBep pHop1 pHop2 < 1 / 2 := by
  rw [e2eBep_eq_half_sub_two_mul]
  nlinarith

/-- Strict monotonicity of `e2eBep` in the first hop error probability when $p_2 < 1/2$. -/
theorem e2eBep_strictMono_left {pHop1 pHop1' pHop2 : ℝ} (h1 : pHop1 < pHop1')
    (h2 : pHop2 < 1 / 2) :
    e2eBep pHop1 pHop2 < e2eBep pHop1' pHop2 := by
  rw [e2eBep_eq_add_sub_two_mul, e2eBep_eq_add_sub_two_mul]
  nlinarith

/-- Strict monotonicity of `e2eBep` in the second hop error probability when $p_1 < 1/2$. -/
theorem e2eBep_strictMono_right {pHop1 pHop2 pHop2' : ℝ} (h1 : pHop1 < 1 / 2)
    (h2 : pHop2 < pHop2') :
    e2eBep pHop1 pHop2 < e2eBep pHop1 pHop2' := by
  rw [e2eBep_comm pHop1 pHop2, e2eBep_comm pHop1 pHop2']
  exact e2eBep_strictMono_left h2 h1

/-- If both single-hop error probabilities converge to $0$, then `e2eBep` converges to $0$. -/
theorem tendsto_e2eBep_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x ↦ e2eBep (f x) (g x)) l (𝓝 0) := by
  simp_rw [e2eBep_eq_add_sub_two_mul]
  simpa using (hf.add hg).sub ((hf.const_mul 2).mul hg)

/-- Event-level derivation of Eq. (32): for two independent measurable single-hop bit-error
events $E_1, E_2$ in a probability space, an end-to-end bit error occurs on $E_1 \triangle E_2$
with probability `e2eBep (P.real E₁) (P.real E₂)`. -/
theorem measureReal_symmDiff_eq_e2eBep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hindep : IndepSet E₁ E₂ P) :
    P.real (symmDiff E₁ E₂) = e2eBep (P.real E₁) (P.real E₂) := by
  have h1_split : P.real (E₁ \ E₂) + P.real (E₁ ∩ E₂) = P.real E₁ := by
    rw [← measureReal_union (μ := P) disjoint_sdiff_inter (hE₁.inter hE₂),
      Set.sdiff_union_inter]
  have h2_split : P.real (E₂ \ E₁) + P.real (E₁ ∩ E₂) = P.real E₂ := by
    rw [inter_comm E₁ E₂, ← measureReal_union (μ := P) disjoint_sdiff_inter (hE₂.inter hE₁),
      Set.sdiff_union_inter]
  have hinter : P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
    rw [measureReal_def, hindep.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [symmDiff_def, measureReal_union (μ := P) disjoint_sdiff_sdiff (hE₂.diff hE₁),
    e2eBep_eq_add_sub_two_mul]
  linarith

/-! ### 2. Conditional and Rayleigh-averaged BEP linear combinations (Eqs. (33)–(40)) -/

/-- General conditional BEP linear combination
$\sum_{q=1}^{n} \varsigma_q\,Q(\sqrt{2 \nu_q \rho \gamma})$ (Eqs. (33), (35), (37), (39)). -/
def condBepSum {n : ℕ} (ς ν : Fin n → ℝ) (ρ γ : ℝ) : ℝ :=
  ∑ q : Fin n, ς q * ProbabilityTheory.gaussianQ (Real.sqrt (2 * ν q * ρ * γ))

/-- Unfolding formula for `condBepSum`. -/
theorem condBepSum_def {n : ℕ} (ς ν : Fin n → ℝ) (ρ γ : ℝ) :
    condBepSum ς ν ρ γ =
      ∑ q : Fin n, ς q * ProbabilityTheory.gaussianQ (Real.sqrt (2 * ν q * ρ * γ)) := by
  unfold condBepSum; rfl

/-- Evaluation lemma for `condBepSum`. -/
@[simp]
theorem condBepSum_apply {n : ℕ} (ς ν : Fin n → ℝ) (ρ γ : ℝ) :
    condBepSum ς ν ρ γ =
      ∑ q : Fin n, ς q * ProbabilityTheory.gaussianQ (Real.sqrt (2 * ν q * ρ * γ)) := by
  unfold condBepSum; rfl

/-- General Rayleigh-averaged BEP (ABEP) linear combination
$\sum_{q=1}^{n} \frac{\varsigma_q}{2}\left(1 - \sqrt{\frac{\nu_q \rho \sigma^2}
{1 + \nu_q \rho \sigma^2}}\right)$ (Eqs. (34), (36), (38), (40)). -/
def avgBepSum {n : ℕ} (ς ν : Fin n → ℝ) (ρ σSq : ℝ) : ℝ :=
  ∑ q : Fin n, (ς q / 2) * (1 - Real.sqrt ((ν q * ρ * σSq) / (1 + ν q * ρ * σSq)))

/-- Unfolding formula for `avgBepSum`. -/
theorem avgBepSum_def {n : ℕ} (ς ν : Fin n → ℝ) (ρ σSq : ℝ) :
    avgBepSum ς ν ρ σSq =
      ∑ q : Fin n, (ς q / 2) * (1 - Real.sqrt ((ν q * ρ * σSq) / (1 + ν q * ρ * σSq))) := by
  unfold avgBepSum; rfl

/-- Evaluation lemma for `avgBepSum`. -/
@[simp]
theorem avgBepSum_apply {n : ℕ} (ς ν : Fin n → ℝ) (ρ σSq : ℝ) :
    avgBepSum ς ν ρ σSq =
      ∑ q : Fin n, (ς q / 2) * (1 - Real.sqrt ((ν q * ρ * σSq) / (1 + ν q * ρ * σSq))) := by
  unfold avgBepSum; rfl

private lemma integrable_sum_of_mem {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private lemma tendsto_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    simpa using h1.add h2

/-- Integrability of `condBepSum ς ν ρ` under `expMeasure σSq⁻¹` when `0 < ρ`, `0 < σSq`, and
`0 ≤ ν q` for all `q`. -/
theorem integrable_condBepSum_expMeasure {n : ℕ} (ς ν : Fin n → ℝ) {ρ σSq : ℝ}
    (hρ : 0 < ρ) (hσSq : 0 < σSq) (hν : ∀ q, 0 ≤ ν q) :
    Integrable (fun γ ↦ condBepSum ς ν ρ γ) (expMeasure σSq⁻¹) := by
  simp_rw [condBepSum_apply]
  refine integrable_sum_of_mem Finset.univ fun q _ ↦ ?_
  have hfun : (fun γ ↦ ς q * gaussianQ (Real.sqrt (2 * ν q * ρ * γ))) =
      fun γ ↦ ς q * gaussianQ (Real.sqrt (2 * (ν q * ρ) * γ)) := by
    funext γ
    ring_nf
  rw [hfun]
  exact (integrable_gaussianQ_sqrt_expMeasure (inv_pos.mpr hσSq)
    (mul_nonneg (hν q) hρ.le)).const_mul (ς q)

/-- Closed-form Rayleigh fading expectation of `condBepSum` under `expMeasure σSq⁻¹`
(Eqs. (34), (36), (38), (40)). -/
theorem integral_condBepSum_expMeasure {n : ℕ} (ς ν : Fin n → ℝ) {ρ σSq : ℝ}
    (hρ : 0 < ρ) (hσSq : 0 < σSq) (hν : ∀ q, 0 ≤ ν q) :
    ∫ γ, condBepSum ς ν ρ γ ∂expMeasure σSq⁻¹ = avgBepSum ς ν ρ σSq := by
  have hfun : (fun γ ↦ condBepSum ς ν ρ γ) =
      fun γ ↦ ∑ q ∈ (Finset.univ : Finset (Fin n)),
        ς q * gaussianQ (Real.sqrt (2 * (ν q * ρ) * γ)) := by
    funext γ
    rw [condBepSum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring_nf
  rw [hfun, integral_sum_gaussianQ_sqrt_expMeasure Finset.univ ς (fun q ↦ ν q * ρ)
    (inv_pos.mpr hσSq) (fun q _ ↦ mul_nonneg (hν q) hρ.le), avgBepSum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hσ0 : σSq ≠ 0 := hσSq.ne'
  have hfrac : (ν q * ρ) / (σSq⁻¹ + ν q * ρ) = (ν q * ρ * σSq) / (1 + ν q * ρ * σSq) := by
    field_simp [hσ0]
  rw [hfrac]
  ring

/-- Universe-polymorphic `HasLaw` version of `integral_condBepSum_expMeasure`. -/
theorem HasLaw.integral_condBepSum_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → ℝ} {n : ℕ} (ς ν : Fin n → ℝ) {ρ σSq : ℝ}
    (hΓ : HasLaw Γ (expMeasure σSq⁻¹) P) (hρ : 0 < ρ) (hσSq : 0 < σSq) (hν : ∀ q, 0 ≤ ν q) :
    ∫ ω, condBepSum ς ν ρ (Γ ω) ∂P = avgBepSum ς ν ρ σSq := by
  have hcont : Continuous (fun γ : ℝ ↦ condBepSum ς ν ρ γ) := by
    simp_rw [condBepSum_apply]
    fun_prop
  calc
    ∫ ω, condBepSum ς ν ρ (Γ ω) ∂P
        = ∫ γ, condBepSum ς ν ρ γ ∂expMeasure σSq⁻¹ := by
      simpa [Function.comp_def] using hΓ.integral_comp hcont.aestronglyMeasurable
    _ = avgBepSum ς ν ρ σSq :=
      Papers.arxiv_2004_12353.integral_condBepSum_expMeasure ς ν hρ hσSq hν

/-- Rayleigh-averaged BEP on the $S$–$R$ link of `RelayFadingProcess`. -/
theorem RelayFadingProcess.integral_condBepSum_γSr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    {n : ℕ} (ς ν : Fin n → ℝ) (hν : ∀ q, 0 ≤ ν q) :
    ∫ ω, condBepSum ς ν g.ρS (proc.γSr ω) ∂P = avgBepSum ς ν g.ρS g.σSqSr :=
  HasLaw.integral_condBepSum_expMeasure ς ν proc.law_γSr g.hρS g.σSqSr_pos hν

/-- Rayleigh-averaged BEP on the $R$–$D_1$ link of `RelayFadingProcess`. -/
theorem RelayFadingProcess.integral_condBepSum_γR1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    {n : ℕ} (ς ν : Fin n → ℝ) (hν : ∀ q, 0 ≤ ν q) :
    ∫ ω, condBepSum ς ν g.ρR (proc.γR1 ω) ∂P = avgBepSum ς ν g.ρR g.σSqR1 :=
  HasLaw.integral_condBepSum_expMeasure ς ν proc.law_γR1 g.hρR g.σSqR1_pos hν

/-- Rayleigh-averaged BEP on the $R$–$D_2$ link of `RelayFadingProcess`. -/
theorem RelayFadingProcess.integral_condBepSum_γR2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : RelayLinkGeometry} (proc : RelayFadingProcess Ω P g)
    {n : ℕ} (ς ν : Fin n → ℝ) (hν : ∀ q, 0 ≤ ν q) :
    ∫ ω, condBepSum ς ν g.ρR (proc.γR2 ω) ∂P = avgBepSum ς ν g.ρR g.σSqR2 :=
  HasLaw.integral_condBepSum_expMeasure ς ν proc.law_γR2 g.hρR g.σSqR2_pos hν

/-- High-SNR asymptotic limit: when `0 < σSq` and `0 < ν q` for every `q`, `avgBepSum ς ν ρ σSq`
tends to $0$ as $\rho \to +\infty$. -/
theorem tendsto_avgBepSum_atTop {n : ℕ} (ς ν : Fin n → ℝ) {σSq : ℝ}
    (hσSq : 0 < σSq) (hν : ∀ q, 0 < ν q) :
    Tendsto (fun ρ ↦ avgBepSum ς ν ρ σSq) atTop (𝓝 0) := by
  simp_rw [avgBepSum_apply]
  refine tendsto_sum_zero Finset.univ fun q _ ↦ ?_
  have hνq : 0 < ν q := hν q
  have hc : 0 < ν q * σSq := mul_pos hνq hσSq
  have hlin : Tendsto (fun ρ : ℝ ↦ 1 + ν q * ρ * σSq) atTop atTop := by
    have hmul : Tendsto (fun ρ : ℝ ↦ (ν q * σSq) * ρ) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    simpa [mul_comm, mul_left_comm, mul_assoc] using tendsto_atTop_add_const_left atTop 1 hmul
  have hinv : Tendsto (fun ρ : ℝ ↦ (1 + ν q * ρ * σSq)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlin
  have hfrac : Tendsto (fun ρ : ℝ ↦ (ν q * ρ * σSq) / (1 + ν q * ρ * σSq)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ 1 - (1 + ν q * ρ * σSq)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hden : 1 + ν q * ρ * σSq ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hsqrt : Tendsto (fun ρ : ℝ ↦ Real.sqrt ((ν q * ρ * σSq) / (1 + ν q * ρ * σSq)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hfrac
  have hterm : Tendsto
      (fun ρ : ℝ ↦ (ς q / 2) * (1 - Real.sqrt ((ν q * ρ * σSq) / (1 + ν q * ρ * σSq))))
      atTop (𝓝 ((ς q / 2) * (1 - 1))) :=
    (tendsto_const_nhds.sub hsqrt).const_mul (ς q / 2)
  simpa using hterm

/-! ### 3. QPSK ($M_1 = M_2 = 4$) NOMA constellation, ML & SIC detection, and BEPs -/

private def bpskBitSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Gray-coded unit-energy QPSK ($M = 4$) constellation map sending in-phase bit `bI` and
quadrature bit `bQ` (`false` $\mapsto +1/\sqrt{2}$, `true` $\mapsto -1/\sqrt{2}$) to $\mathbb{C}$.
-/
def qpskSymbol (bI bQ : Bool) : ℂ :=
  ⟨bpskBitSign bI / Real.sqrt 2, bpskBitSign bQ / Real.sqrt 2⟩

/-- Unfolding formula for `qpskSymbol`. -/
theorem qpskSymbol_def (bI bQ : Bool) :
    qpskSymbol bI bQ =
      ⟨(if bI then -1 else 1) / Real.sqrt 2, (if bQ then -1 else 1) / Real.sqrt 2⟩ := by
  unfold qpskSymbol bpskBitSign; rfl

/-- Evaluation lemma for `qpskSymbol`. -/
@[simp]
theorem qpskSymbol_apply (bI bQ : Bool) :
    qpskSymbol bI bQ =
      ⟨(if bI then -1 else 1) / Real.sqrt 2, (if bQ then -1 else 1) / Real.sqrt 2⟩ := by
  unfold qpskSymbol bpskBitSign; rfl

/-- Real (in-phase) coordinate of `qpskSymbol bI bQ`. -/
theorem re_qpskSymbol (bI bQ : Bool) :
    (qpskSymbol bI bQ).re = (if bI then -1 else 1) / Real.sqrt 2 := by
  unfold qpskSymbol bpskBitSign; rfl

/-- Imaginary (quadrature) coordinate of `qpskSymbol bI bQ`. -/
theorem im_qpskSymbol (bI bQ : Bool) :
    (qpskSymbol bI bQ).im = (if bQ then -1 else 1) / Real.sqrt 2 := by
  unfold qpskSymbol bpskBitSign; rfl

/-- Unit average/instantaneous symbol energy $\|x\|^2 = 1$ for every QPSK constellation point. -/
theorem norm_sq_qpskSymbol (bI bQ : Bool) : ‖qpskSymbol bI bQ‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  cases bI <;> cases bQ <;>
    simp only [re_qpskSymbol, im_qpskSymbol, Bool.false_eq_true, ↓reduceIte] <;>
    · field_simp [hs2_ne]
      linarith

/-- Hard-decision slicing rule for the in-phase QPSK bit on an equalized complex symbol $z$:
decides `true` (`-1`) iff $\mathrm{Re}(z) < 0$. -/
def qpskHardBitI (z : ℂ) : Bool :=
  decide (z.re < 0)

/-- Hard-decision slicing rule for the quadrature QPSK bit on an equalized complex symbol $z$:
decides `true` (`-1`) iff $\mathrm{Im}(z) < 0$. -/
def qpskHardBitQ (z : ℂ) : Bool :=
  decide (z.im < 0)

/-- Exact recovery of `bI` by `qpskHardBitI` on noiseless `qpskSymbol bI bQ`. -/
theorem qpskHardBitI_qpskSymbol (bI bQ : Bool) : qpskHardBitI (qpskSymbol bI bQ) = bI := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  cases bI <;> simp [qpskHardBitI, div_neg_iff, hs2.not_gt]

/-- Exact recovery of `bQ` by `qpskHardBitQ` on noiseless `qpskSymbol bI bQ`. -/
theorem qpskHardBitQ_qpskSymbol (bI bQ : Bool) : qpskHardBitQ (qpskSymbol bI bQ) = bQ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  cases bQ <;> simp [qpskHardBitQ, div_neg_iff, hs2.not_gt]

/-- Equivalence of `qpskHardBitI (y / h)` with minimum-Euclidean-distance ML bit detection
(`mlMetric`) over `b : Bool` when $P > 0$, $w > 0$, and $h \ne 0$. -/
theorem qpskHardBitI_eq_decide_mlMetric {y h : ℂ} {p w : ℝ} (hp : 0 < p) (hw : 0 < w)
    (hh : h ≠ 0) (bQ : Bool) :
    qpskHardBitI (y / h) =
      decide (mlMetric y p w h (qpskSymbol true bQ) < mlMetric y p w h (qpskSymbol false bQ)) := by
  have hnorm_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hfac : ∀ b : Bool,
      mlMetric y p w h (qpskSymbol b bQ) =
        ‖h‖ ^ 2 * ‖y / h - (Real.sqrt (p * w) : ℂ) * qpskSymbol b bQ‖ ^ 2 := by
    intro b
    rw [mlMetric_apply, ← mul_pow, ← norm_mul]
    congr 2
    rw [mul_sub, mul_div_cancel₀ _ hh, Real.sqrt_mul hp.le, Complex.ofReal_mul]
    ring
  rw [qpskHardBitI, decide_eq_decide, hfac true, hfac false, mul_lt_mul_iff_right₀ hnorm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  have him_eq :
      (y / h - (Real.sqrt (p * w) : ℂ) * qpskSymbol true bQ).im =
        (y / h - (Real.sqrt (p * w) : ℂ) * qpskSymbol false bQ).im := by
    simp [Complex.sub_im]
  rw [him_eq, add_lt_add_iff_right]
  have hre_true :
      (y / h - (Real.sqrt (p * w) : ℂ) * qpskSymbol true bQ).re =
        (y / h).re + Real.sqrt (p * w) / Real.sqrt 2 := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul, re_qpskSymbol, ↓reduceIte]
    ring
  have hre_false :
      (y / h - (Real.sqrt (p * w) : ℂ) * qpskSymbol false bQ).re =
        (y / h).re - Real.sqrt (p * w) / Real.sqrt 2 := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul, re_qpskSymbol, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hre_true, hre_false]
  set c : ℝ := Real.sqrt (p * w) / Real.sqrt 2
  have hc : 0 < c := by positivity
  constructor <;> intro hlt <;> nlinarith

/-- Weights $\varsigma_{1,q} = [1/2, 1/2]$ for QPSK ML detection of the higher-power symbol
(`kara_draft.tex:740`). -/
def qpskFarWeights : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

/-- SNR scale factors $\nu_{1,q} = [(\sqrt{w_{\mathrm{hi}}} - \sqrt{w_{\mathrm{lo}}})^2 / 2,\,
(\sqrt{w_{\mathrm{hi}}} + \sqrt{w_{\mathrm{lo}}})^2 / 2]$ for QPSK ML detection of the
higher-power symbol (`kara_draft.tex:740`). -/
def qpskFarNu (wHi wLo : ℝ) : Fin 2 → ℝ :=
  ![(Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2, (Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2]

/-- Conditional BEP of the higher-power QPSK symbol under ML detection (`kara_draft.tex:740`). -/
def qpskFarCondBep (wHi wLo ρ γ : ℝ) : ℝ :=
  (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ))

/-- Unfolding formula for `qpskFarCondBep`. -/
theorem qpskFarCondBep_def (wHi wLo ρ γ : ℝ) :
    qpskFarCondBep wHi wLo ρ γ =
      (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) := by
  unfold qpskFarCondBep; rfl

/-- Evaluation lemma for `qpskFarCondBep`. -/
@[simp]
theorem qpskFarCondBep_apply (wHi wLo ρ γ : ℝ) :
    qpskFarCondBep wHi wLo ρ γ =
      (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) := by
  unfold qpskFarCondBep; rfl

/-- Equivalence of `condBepSum qpskFarWeights (qpskFarNu wHi wLo)` with `qpskFarCondBep`. -/
theorem condBepSum_qpskFar_eq (wHi wLo ρ γ : ℝ) :
    condBepSum qpskFarWeights (qpskFarNu wHi wLo) ρ γ = qpskFarCondBep wHi wLo ρ γ := by
  simp [condBepSum_apply, qpskFarWeights, qpskFarNu, qpskFarCondBep_apply, Fin.sum_univ_two]

/-- Weights $\varsigma_{2,q} = [1, 1/2, -1/2, -1/2, 1/2]$ for QPSK SIC+ML detection of the
lower-power symbol (`kara_draft.tex:748`). -/
def qpskNearWeights : Fin 5 → ℝ :=
  ![1, 1 / 2, -(1 / 2), -(1 / 2), 1 / 2]

/-- SNR scale factors $\nu_{2,q} = [w_{\mathrm{lo}} / 2,\,
(\sqrt{w_{\mathrm{hi}}} - \sqrt{w_{\mathrm{lo}}})^2 / 2,\,
(\sqrt{w_{\mathrm{hi}}} + \sqrt{w_{\mathrm{lo}}})^2 / 2,\,
(2\sqrt{w_{\mathrm{hi}}} - \sqrt{w_{\mathrm{lo}}})^2 / 2,\,
(2\sqrt{w_{\mathrm{hi}}} + \sqrt{w_{\mathrm{lo}}})^2 / 2]$ for QPSK SIC+ML detection of the
lower-power symbol (repaired `kara_draft.tex:748, 769`). -/
def qpskNearNu (wHi wLo : ℝ) : Fin 5 → ℝ :=
  ![wLo / 2,
    (Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2,
    (Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2,
    (2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2,
    (2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2]

/-- Conditional BEP of the lower-power QPSK symbol after SIC and ML detection
(repaired `kara_draft.tex:748, 769`). -/
def qpskNearCondBep (wHi wLo ρ γ : ℝ) : ℝ :=
  gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ))

/-- Unfolding formula for `qpskNearCondBep`. -/
theorem qpskNearCondBep_def (wHi wLo ρ γ : ℝ) :
    qpskNearCondBep wHi wLo ρ γ =
      gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) := by
  unfold qpskNearCondBep; rfl

/-- Evaluation lemma for `qpskNearCondBep`. -/
@[simp]
theorem qpskNearCondBep_apply (wHi wLo ρ γ : ℝ) :
    qpskNearCondBep wHi wLo ρ γ =
      gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) := by
  unfold qpskNearCondBep; rfl

/-- Equivalence of `condBepSum qpskNearWeights (qpskNearNu wHi wLo)` with `qpskNearCondBep`. -/
theorem condBepSum_qpskNear_eq (wHi wLo ρ γ : ℝ) :
    condBepSum qpskNearWeights (qpskNearNu wHi wLo) ρ γ = qpskNearCondBep wHi wLo ρ γ := by
  simp [condBepSum_apply, qpskNearWeights, qpskNearNu, qpskNearCondBep_apply, Fin.sum_univ_five]
  ring

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {Z : Ω → α} (hZ : HasLaw Z μ P) {S : Set α}
    (hS : MeasurableSet S) :
    P.real (Z ⁻¹' S) = μ.real S := by
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hS, hZ.map_eq,
    ← measureReal_def]

private lemma gaussianReal_zero_measureReal_Ioi {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v).real (Set.Ioi t) = gaussianQ (t / Real.sqrt (v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv t, gaussianQ_eq_erfc_div_two]
  congr 1
  have hsq : Real.sqrt (2 * (v : ℝ)) = Real.sqrt (v : ℝ) * Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two, mul_comm]
  rw [sub_zero, hsq, div_div]

private lemma gaussianReal_zero_measureReal_Ici {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v).real (Set.Ici t) = gaussianQ (t / Real.sqrt (v : ℝ)) := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hunion : Set.Ioi t ∪ {t} = Set.Ici t := by
    ext x
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Ioi t) {t} :=
    Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl)
  have hsing : (gaussianReal 0 v).real {t} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [← hunion, measureReal_union (μ := gaussianReal 0 v) hdisj (measurableSet_singleton t),
    hsing, add_zero, gaussianReal_zero_measureReal_Ioi hv t]

private lemma gaussianReal_zero_measureReal_Iio {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v).real (Set.Iio t) = 1 - gaussianQ (t / Real.sqrt (v : ℝ)) := by
  have htot : (gaussianReal 0 v).real (Set.Iio t) + (gaussianReal 0 v).real (Set.Ici t) = 1 := by
    rw [← measureReal_union (μ := gaussianReal 0 v) (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Set.Iio_union_Ici, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [gaussianReal_zero_measureReal_Ici hv t] at htot
  linarith

private lemma gaussianReal_zero_measureReal_Iio_neg {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v).real (Set.Iio (-t)) = gaussianQ (t / Real.sqrt (v : ℝ)) := by
  rw [gaussianReal_zero_measureReal_Iio hv (-t), neg_div, gaussianQ_neg, sub_sub_cancel]

private lemma gaussianReal_zero_measureReal_Ico {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Set.Ico a b) =
      gaussianQ (a / Real.sqrt (v : ℝ)) - gaussianQ (b / Real.sqrt (v : ℝ)) := by
  have hdisj : Disjoint (Set.Ico a b) (Set.Ici b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx2 hx1.2
  have hsum : (gaussianReal 0 v).real (Set.Ico a b) + (gaussianReal 0 v).real (Set.Ici b) =
      (gaussianReal 0 v).real (Set.Ici a) := by
    rw [← measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ici,
      Set.Ico_union_Ici_eq_Ici hab]
  rw [gaussianReal_zero_measureReal_Ici hv a, gaussianReal_zero_measureReal_Ici hv b] at hsum
  linarith

private lemma gaussianReal_zero_measureReal_Iio_union_Ico {v : ℝ≥0} (hv : v ≠ 0) {c a b : ℝ}
    (hca : c < a) (hab : a ≤ b) :
    (gaussianReal 0 v).real (Set.Iio c ∪ Set.Ico a b) =
      1 - gaussianQ (c / Real.sqrt (v : ℝ)) +
        gaussianQ (a / Real.sqrt (v : ℝ)) - gaussianQ (b / Real.sqrt (v : ℝ)) := by
  have hdisj : Disjoint (Set.Iio c) (Set.Ico a b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [Set.mem_Iio.mp hx1, (Set.mem_Ico.mp hx2).1]
  rw [measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ico,
    gaussianReal_zero_measureReal_Iio hv c, gaussianReal_zero_measureReal_Ico hv hab]
  ring

private lemma gaussianReal_zero_measureReal_Ico_union_Ici {v : ℝ≥0} (hv : v ≠ 0) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b < c) :
    (gaussianReal 0 v).real (Set.Ico a b ∪ Set.Ici c) =
      gaussianQ (a / Real.sqrt (v : ℝ)) - gaussianQ (b / Real.sqrt (v : ℝ)) +
        gaussianQ (c / Real.sqrt (v : ℝ)) := by
  have hdisj : Disjoint (Set.Ico a b) (Set.Ici c) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [(Set.mem_Ico.mp hx1).2, Set.mem_Ici.mp hx2]
  rw [measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ici,
    gaussianReal_zero_measureReal_Ico hv hab, gaussianReal_zero_measureReal_Ici hv c]

private lemma hasLaw_re_div_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : Ω → ℂ} {n0 : ℝ} {h : ℂ} (hn : HasLaw n (InformationTheory.complexGaussian1D 0 n0) P)
    (hn0 : 0 < n0) (hh : h ≠ 0) :
    HasLaw (fun ω ↦ (n ω / h).re) (gaussianReal 0 (n0 / (2 * ‖h‖ ^ 2)).toNNReal) P := by
  have hdiv : HasLaw (fun ω ↦ n ω / h)
      (InformationTheory.complexGaussian1D 0 (n0 / ‖h‖ ^ 2)) P := by
    simpa [zero_div] using hn.div_complexGaussian1D hh hn0.le
  have hre := hdiv.re_complexGaussian1D (by positivity)
  simpa [div_div, mul_comm] using hre

private lemma qpsk_threshold_ratio {pTx n0 A : ℝ} {h : ℂ} (hpTx : 0 < pTx) (hn0 : 0 < n0)
    (hA : 0 ≤ A) (hh : h ≠ 0) :
    (Real.sqrt (pTx / 2) * A) / Real.sqrt (n0 / (2 * ‖h‖ ^ 2)) =
      Real.sqrt (2 * (A ^ 2 / 2) * (pTx / n0) * (‖h‖ ^ 2)) := by
  have hnorm : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),
    div_mul_div_comm, ← sq, ← sq, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hn0_ne : n0 ≠ 0 := hn0.ne'
  have hnorm_ne : ‖h‖ ^ 2 ≠ 0 := hnorm.ne'
  field_simp [hn0_ne, hnorm_ne]

private lemma qpsk_equalized_re {pTx wHi wLo : ℝ} {h n : ℂ} (hh : h ≠ 0)
    (bHiI bHiQ bLoI bLoQ : Bool) :
    (((Real.sqrt pTx : ℂ) * h *
        ((Real.sqrt wHi : ℂ) * qpskSymbol bHiI bHiQ +
          (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n) / h).re =
      Real.sqrt pTx *
        (Real.sqrt wHi * ((if bHiI then -1 else 1) / Real.sqrt 2) +
          Real.sqrt wLo * ((if bLoI then -1 else 1) / Real.sqrt 2)) + (n / h).re := by
  have hdiv :
      ((Real.sqrt pTx : ℂ) * h *
          ((Real.sqrt wHi : ℂ) * qpskSymbol bHiI bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n) / h =
        (Real.sqrt pTx : ℂ) *
          ((Real.sqrt wHi : ℂ) * qpskSymbol bHiI bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n / h := by
    rw [add_div, mul_assoc, mul_comm h, ← mul_assoc, mul_div_cancel_right₀ _ hh]
  rw [hdiv]
  simp [Complex.add_re, Complex.mul_re]

private lemma sicResidual_div_re {y h : ℂ} {p w : ℝ} {xHat : ℂ} (hh : h ≠ 0) :
    (sicResidual y p w h xHat / h).re =
      (y / h).re - Real.sqrt p * Real.sqrt w * xHat.re := by
  have hmul : (Real.sqrt p : ℂ) * h * (Real.sqrt w : ℂ) * xHat =
      ((Real.sqrt p : ℂ) * (Real.sqrt w : ℂ) * xHat) * h := by ring
  rw [sicResidual_apply, sub_div, hmul, mul_div_cancel_right₀ _ hh, Complex.sub_re]
  simp [Complex.mul_re]

private lemma sicResidual_qpsk_re {pTx wHi wLo : ℝ} {h n : ℂ} (hpTx : 0 < pTx) (hh : h ≠ 0)
    (bHi' bHiQ bLoI bLoQ : Bool) :
    let y := (Real.sqrt pTx : ℂ) * h *
      ((Real.sqrt wHi : ℂ) * qpskSymbol bHi' bHiQ +
        (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n
    let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
    (sicResidual y pTx wHi h xHatHi / h).re =
      Real.sqrt (pTx / 2) * (((if bHi' then -1 else 1) -
          (if (Real.sqrt (pTx / 2) * ((if bHi' then -1 else 1) * Real.sqrt wHi +
            (if bLoI then -1 else 1) * Real.sqrt wLo) + (n / h).re < 0) then -1 else 1)) *
          Real.sqrt wHi + (if bLoI then -1 else 1) * Real.sqrt wLo) + (n / h).re := by
  dsimp only
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hμ : Real.sqrt (pTx / 2) = Real.sqrt pTx / Real.sqrt 2 := Real.sqrt_div hpTx.le 2
  have hmean :
      Real.sqrt pTx *
          (Real.sqrt wHi * ((if bHi' then -1 else 1) / Real.sqrt 2) +
            Real.sqrt wLo * ((if bLoI then -1 else 1) / Real.sqrt 2)) =
        Real.sqrt (pTx / 2) *
          ((if bHi' then -1 else 1) * Real.sqrt wHi +
            (if bLoI then -1 else 1) * Real.sqrt wLo) := by
    rw [hμ]
    field_simp [hs2_ne]
  rw [sicResidual_div_re hh, re_qpskSymbol, qpskHardBitI,
    qpsk_equalized_re hh bHi' bHiQ bLoI bLoQ, hmean]
  simp only [decide_eq_true_eq]
  rw [hμ]
  field_simp [hs2_ne]
  simp only [mul_zero]
  ring

private lemma sic_set_ff {μ₀ a b z : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) :
    (μ₀ * ((1 - if μ₀ * (a + b) + z < 0 then -1 else 1) * a + b) + z < 0) ↔
      z ∈ Set.Iio (-(μ₀ * (2 * a + b))) ∪ Set.Ico (-(μ₀ * (a + b))) (-(μ₀ * b)) := by
  rw [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
  split_ifs with h1 <;> constructor <;> intro hz <;>
    (try rcases hz with hz | ⟨hz1, hz2⟩) <;>
    (first | exact Or.inl (by nlinarith) | exact Or.inr ⟨by nlinarith, by nlinarith⟩ | nlinarith)

private lemma sic_set_ft {μ₀ a b z : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) :
    (0 ≤ μ₀ * ((1 - if μ₀ * (a - b) + z < 0 then -1 else 1) * a - b) + z) ↔
      z ∈ Set.Ico (-(μ₀ * (2 * a - b))) (-(μ₀ * (a - b))) ∪ Set.Ici (μ₀ * b) := by
  rw [Set.mem_union, Set.mem_Ico, Set.mem_Ici]
  split_ifs with h1 <;> constructor <;> intro hz <;>
    (try rcases hz with ⟨hz1, hz2⟩ | hz) <;>
    (first | exact Or.inl ⟨by nlinarith, by nlinarith⟩ | exact Or.inr (by nlinarith) | nlinarith)

private lemma sic_set_tf {μ₀ a b z : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) :
    (μ₀ * ((-1 - if μ₀ * (-a + b) + z < 0 then -1 else 1) * a + b) + z < 0) ↔
      z ∈ Set.Iio (-(μ₀ * b)) ∪ Set.Ico (μ₀ * (a - b)) (μ₀ * (2 * a - b)) := by
  rw [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
  split_ifs with h1 <;> constructor <;> intro hz <;>
    (try rcases hz with hz | ⟨hz1, hz2⟩) <;>
    (first | exact Or.inl (by nlinarith) | exact Or.inr ⟨by nlinarith, by nlinarith⟩ | nlinarith)

private lemma sic_set_tt {μ₀ a b z : ℝ} (hμ₀ : 0 < μ₀) (ha : 0 < a) :
    (0 ≤ μ₀ * ((-1 - if μ₀ * (-a - b) + z < 0 then -1 else 1) * a - b) + z) ↔
      z ∈ Set.Ico (μ₀ * b) (μ₀ * (a + b)) ∪ Set.Ici (μ₀ * (2 * a + b)) := by
  rw [Set.mem_union, Set.mem_Ico, Set.mem_Ici]
  split_ifs with h1 <;> constructor <;> intro hz <;>
    (try rcases hz with ⟨hz1, hz2⟩ | hz) <;>
    (first | exact Or.inl ⟨by nlinarith, by nlinarith⟩ | exact Or.inr (by nlinarith) | nlinarith)

/-- Exact conditional bit error probability of the higher-power QPSK symbol under ML detection,
averaged uniformly over the equiprobable interfering lower-power QPSK bits, derived directly from
the complex baseband AWGN channel $y = \sqrt{P} h (\sqrt{w_{\mathrm{hi}}} x_{\mathrm{hi}} +
\sqrt{w_{\mathrm{lo}}} x_{\mathrm{lo}}) + n$ with $n \sim \mathcal{CN}(0, N_0)$
(`kara_draft.tex:740`). -/
theorem qpskFar_avg_bitErrorProb_eq_qpskFarCondBep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : Ω → ℂ} {pTx n0 wHi wLo : ℝ} {h : ℂ}
    (hn : HasLaw n (InformationTheory.complexGaussian1D 0 n0) P)
    (hpTx : 0 < pTx) (hn0 : 0 < n0) (hwLo : 0 < wLo) (hw : wLo < wHi) (hh : h ≠ 0)
    (bHiI bHiQ bLoQ : Bool) :
    (1 / 2) * ∑ bLoI : Bool,
        P.real {ω |
          qpskHardBitI (((Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol bHiI bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n ω) / h) ≠ bHiI} =
      qpskFarCondBep wHi wLo (pTx / n0) (‖h‖ ^ 2) := by
  have _ : IsProbabilityMeasure P := hn.isProbabilityMeasure
  have hnorm : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  set v : ℝ≥0 := (n0 / (2 * ‖h‖ ^ 2)).toNNReal
  have hv_coe : (v : ℝ) = n0 / (2 * ‖h‖ ^ 2) := Real.coe_toNNReal _ (by positivity)
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_coe]; positivity
  have hZ : HasLaw (fun ω ↦ (n ω / h).re) (gaussianReal 0 v) P :=
    hasLaw_re_div_complexGaussian1D hn hn0 hh
  set μ₀ : ℝ := Real.sqrt (pTx / 2)
  set a : ℝ := Real.sqrt wHi
  set b : ℝ := Real.sqrt wLo
  have hab : 0 < a - b := sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw)
  have hab_sum : 0 < a + b := by positivity
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hmean : ∀ (bHi' bLoI : Bool),
      Real.sqrt pTx * (Real.sqrt wHi * ((if bHi' then -1 else 1) / Real.sqrt 2) +
        Real.sqrt wLo * ((if bLoI then -1 else 1) / Real.sqrt 2)) =
      μ₀ * ((if bHi' then -1 else 1) * a + (if bLoI then -1 else 1) * b) := by
    intro bHi' bLoI
    dsimp only [μ₀, a, b]
    rw [Real.sqrt_div hpTx.le 2]
    field_simp [hs2_ne]
  rw [Fintype.sum_bool]
  cases bHiI
  · have h_true : P.real {ω | qpskHardBitI (((Real.sqrt pTx : ℂ) * h *
          ((Real.sqrt wHi : ℂ) * qpskSymbol false bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol true bLoQ) + n ω) / h) ≠ false} =
        gaussianQ (μ₀ * (a - b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹' Set.Iio (-(μ₀ * (a - b))))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, qpskHardBitI,
          qpsk_equalized_re hh false bHiQ true bLoQ, hmean false true]
        simp only [ne_eq, Bool.not_eq_false, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte]
        constructor <;> intro hω <;> linarith
      · rw [hasLaw_measureReal_preimage hZ measurableSet_Iio,
          gaussianReal_zero_measureReal_Iio_neg hv_ne]
    have h_false : P.real {ω | qpskHardBitI (((Real.sqrt pTx : ℂ) * h *
          ((Real.sqrt wHi : ℂ) * qpskSymbol false bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol false bLoQ) + n ω) / h) ≠ false} =
        gaussianQ (μ₀ * (a + b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹' Set.Iio (-(μ₀ * (a + b))))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, qpskHardBitI,
          qpsk_equalized_re hh false bHiQ false bLoQ, hmean false false]
        simp only [ne_eq, Bool.not_eq_false, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte]
        constructor <;> intro hω <;> linarith
      · rw [hasLaw_measureReal_preimage hZ measurableSet_Iio,
          gaussianReal_zero_measureReal_Iio_neg hv_ne]
    rw [h_true, h_false, hv_coe,
      qpsk_threshold_ratio hpTx hn0 hab.le hh, qpsk_threshold_ratio hpTx hn0 hab_sum.le hh,
      qpskFarCondBep_apply]
    dsimp only [a, b]
    ring
  · have h_true : P.real {ω | qpskHardBitI (((Real.sqrt pTx : ℂ) * h *
          ((Real.sqrt wHi : ℂ) * qpskSymbol true bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol true bLoQ) + n ω) / h) ≠ true} =
        gaussianQ (μ₀ * (a + b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹' Set.Ici (μ₀ * (a + b)))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, qpskHardBitI,
          qpsk_equalized_re hh true bHiQ true bLoQ, hmean true true]
        simp only [ne_eq, Bool.not_eq_true, decide_eq_false_iff_not, not_lt, ↓reduceIte]
        constructor <;> intro hω <;> linarith
      · rw [hasLaw_measureReal_preimage hZ measurableSet_Ici,
          gaussianReal_zero_measureReal_Ici hv_ne]
    have h_false : P.real {ω | qpskHardBitI (((Real.sqrt pTx : ℂ) * h *
          ((Real.sqrt wHi : ℂ) * qpskSymbol true bHiQ +
            (Real.sqrt wLo : ℂ) * qpskSymbol false bLoQ) + n ω) / h) ≠ true} =
        gaussianQ (μ₀ * (a - b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹' Set.Ici (μ₀ * (a - b)))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, qpskHardBitI,
          qpsk_equalized_re hh true bHiQ false bLoQ, hmean true false]
        simp only [ne_eq, Bool.not_eq_true, Bool.false_eq_true, decide_eq_false_iff_not, not_lt,
          ↓reduceIte]
        constructor <;> intro hω <;> linarith
      · rw [hasLaw_measureReal_preimage hZ measurableSet_Ici,
          gaussianReal_zero_measureReal_Ici hv_ne]
    rw [h_true, h_false, hv_coe,
      qpsk_threshold_ratio hpTx hn0 hab.le hh, qpsk_threshold_ratio hpTx hn0 hab_sum.le hh,
      qpskFarCondBep_apply]
    dsimp only [a, b]
    ring

/-- Exact conditional bit error probability of the lower-power QPSK symbol after ML detection
and subtraction (`sicResidual`) of the higher-power symbol, averaged uniformly over the
equiprobable lower-power QPSK bits, derived directly from the complex baseband AWGN channel
(`kara_draft.tex:748, 769`). -/
theorem qpskNear_avg_bitErrorProb_eq_qpskNearCondBep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : Ω → ℂ} {pTx n0 wHi wLo : ℝ} {h : ℂ}
    (hn : HasLaw n (InformationTheory.complexGaussian1D 0 n0) P)
    (hpTx : 0 < pTx) (hn0 : 0 < n0) (hwLo : 0 < wLo) (hw : wLo < wHi) (hh : h ≠ 0)
    (bHiI bHiQ bLoQ : Bool) :
    (1 / 2) * ∑ bLoI : Bool,
        P.real {ω |
          let y := (Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol bHiI bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol bLoI bLoQ) + n ω
          let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
          qpskHardBitI (sicResidual y pTx wHi h xHatHi / h) ≠ bLoI} =
      qpskNearCondBep wHi wLo (pTx / n0) (‖h‖ ^ 2) := by
  have _ : IsProbabilityMeasure P := hn.isProbabilityMeasure
  have hnorm : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  set v : ℝ≥0 := (n0 / (2 * ‖h‖ ^ 2)).toNNReal
  have hv_coe : (v : ℝ) = n0 / (2 * ‖h‖ ^ 2) := Real.coe_toNNReal _ (by positivity)
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_coe]; positivity
  have hZ : HasLaw (fun ω ↦ (n ω / h).re) (gaussianReal 0 v) P :=
    hasLaw_re_div_complexGaussian1D hn hn0 hh
  set μ₀ : ℝ := Real.sqrt (pTx / 2)
  set a : ℝ := Real.sqrt wHi
  set b : ℝ := Real.sqrt wLo
  have hμ₀ : 0 < μ₀ := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < a := Real.sqrt_pos.mpr (hwLo.trans hw)
  have hb : 0 < b := Real.sqrt_pos.mpr hwLo
  have hab : 0 < a - b := sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw)
  have hab_sum : 0 < a + b := by positivity
  have h2ab : 0 < 2 * a - b := by linarith
  have h2ab_sum : 0 < 2 * a + b := by positivity
  rw [Fintype.sum_bool]
  cases bHiI
  · have h_ff : P.real {ω |
          let y := (Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol false bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol false bLoQ) + n ω
          let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
          qpskHardBitI (sicResidual y pTx wHi h xHatHi / h) ≠ false} =
        gaussianQ (μ₀ * b / Real.sqrt (v : ℝ)) -
          gaussianQ (μ₀ * (a + b) / Real.sqrt (v : ℝ)) +
          gaussianQ (μ₀ * (2 * a + b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹'
        (Set.Iio (-(μ₀ * (2 * a + b))) ∪ Set.Ico (-(μ₀ * (a + b))) (-(μ₀ * b))))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        dsimp only
        rw [Set.mem_ofPred_eq, Set.mem_preimage, qpskHardBitI,
          sicResidual_qpsk_re hpTx hh false bHiQ false bLoQ]
        simp only [ne_eq, Bool.not_eq_false, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte,
          one_mul]
        exact sic_set_ff hμ₀ ha
      · rw [hasLaw_measureReal_preimage hZ (measurableSet_Iio.union measurableSet_Ico),
          gaussianReal_zero_measureReal_Iio_union_Ico hv_ne (by nlinarith) (by nlinarith),
          neg_div, neg_div, neg_div, gaussianQ_neg, gaussianQ_neg, gaussianQ_neg]
        ring
    have h_ft : P.real {ω |
          let y := (Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol false bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol true bLoQ) + n ω
          let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
          qpskHardBitI (sicResidual y pTx wHi h xHatHi / h) ≠ true} =
        gaussianQ (μ₀ * b / Real.sqrt (v : ℝ)) +
          gaussianQ (μ₀ * (a - b) / Real.sqrt (v : ℝ)) -
          gaussianQ (μ₀ * (2 * a - b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹'
        (Set.Ico (-(μ₀ * (2 * a - b))) (-(μ₀ * (a - b))) ∪ Set.Ici (μ₀ * b)))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        dsimp only
        rw [Set.mem_ofPred_eq, Set.mem_preimage, qpskHardBitI,
          sicResidual_qpsk_re hpTx hh false bHiQ true bLoQ]
        simp only [ne_eq, Bool.not_eq_true, Bool.false_eq_true, decide_eq_false_iff_not, not_lt,
          ↓reduceIte, one_mul, neg_one_mul, ← sub_eq_add_neg]
        exact sic_set_ft hμ₀ ha
      · rw [hasLaw_measureReal_preimage hZ (measurableSet_Ico.union measurableSet_Ici),
          gaussianReal_zero_measureReal_Ico_union_Ici hv_ne (by nlinarith) (by nlinarith),
          neg_div, neg_div, gaussianQ_neg, gaussianQ_neg]
        ring
    rw [h_ft, h_ff, hv_coe,
      qpsk_threshold_ratio hpTx hn0 hb.le hh, qpsk_threshold_ratio hpTx hn0 hab.le hh,
      qpsk_threshold_ratio hpTx hn0 hab_sum.le hh, qpsk_threshold_ratio hpTx hn0 h2ab.le hh,
      qpsk_threshold_ratio hpTx hn0 h2ab_sum.le hh, qpskNearCondBep_apply]
    dsimp only [a, b]
    rw [Real.sq_sqrt hwLo.le]
    ring
  · have h_tf : P.real {ω |
          let y := (Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol true bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol false bLoQ) + n ω
          let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
          qpskHardBitI (sicResidual y pTx wHi h xHatHi / h) ≠ false} =
        gaussianQ (μ₀ * b / Real.sqrt (v : ℝ)) +
          gaussianQ (μ₀ * (a - b) / Real.sqrt (v : ℝ)) -
          gaussianQ (μ₀ * (2 * a - b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹'
        (Set.Iio (-(μ₀ * b)) ∪ Set.Ico (μ₀ * (a - b)) (μ₀ * (2 * a - b))))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        dsimp only
        rw [Set.mem_ofPred_eq, Set.mem_preimage, qpskHardBitI,
          sicResidual_qpsk_re hpTx hh true bHiQ false bLoQ]
        simp only [ne_eq, Bool.not_eq_false, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte,
          one_mul, neg_one_mul]
        exact sic_set_tf hμ₀ ha
      · rw [hasLaw_measureReal_preimage hZ (measurableSet_Iio.union measurableSet_Ico),
          gaussianReal_zero_measureReal_Iio_union_Ico hv_ne (by nlinarith) (by nlinarith),
          neg_div, gaussianQ_neg]
        ring
    have h_tt : P.real {ω |
          let y := (Real.sqrt pTx : ℂ) * h *
            ((Real.sqrt wHi : ℂ) * qpskSymbol true bHiQ +
              (Real.sqrt wLo : ℂ) * qpskSymbol true bLoQ) + n ω
          let xHatHi := qpskSymbol (qpskHardBitI (y / h)) (qpskHardBitQ (y / h))
          qpskHardBitI (sicResidual y pTx wHi h xHatHi / h) ≠ true} =
        gaussianQ (μ₀ * b / Real.sqrt (v : ℝ)) -
          gaussianQ (μ₀ * (a + b) / Real.sqrt (v : ℝ)) +
          gaussianQ (μ₀ * (2 * a + b) / Real.sqrt (v : ℝ)) := by
      trans P.real ((fun ω ↦ (n ω / h).re) ⁻¹'
        (Set.Ico (μ₀ * b) (μ₀ * (a + b)) ∪ Set.Ici (μ₀ * (2 * a + b))))
      · refine congr_arg P.real (Set.ext fun ω ↦ ?_)
        dsimp only
        rw [Set.mem_ofPred_eq, Set.mem_preimage, qpskHardBitI,
          sicResidual_qpsk_re hpTx hh true bHiQ true bLoQ]
        simp only [ne_eq, Bool.not_eq_true, decide_eq_false_iff_not, not_lt, ↓reduceIte,
          neg_one_mul, ← sub_eq_add_neg]
        exact sic_set_tt hμ₀ ha
      · rw [hasLaw_measureReal_preimage hZ (measurableSet_Ico.union measurableSet_Ici),
          gaussianReal_zero_measureReal_Ico_union_Ici hv_ne (by nlinarith) (by nlinarith)]
    rw [h_tt, h_tf, hv_coe,
      qpsk_threshold_ratio hpTx hn0 hb.le hh, qpsk_threshold_ratio hpTx hn0 hab.le hh,
      qpsk_threshold_ratio hpTx hn0 hab_sum.le hh, qpsk_threshold_ratio hpTx hn0 h2ab.le hh,
      qpsk_threshold_ratio hpTx hn0 h2ab_sum.le hh, qpskNearCondBep_apply]
    dsimp only [a, b]
    rw [Real.sq_sqrt hwLo.le]
    ring

/-! ### 4. End-to-end QPSK ABEPs, strict bounds, and high-SNR limits (Eqs. (41)–(42)) -/

/-- Rayleigh-averaged BEP of the higher-power QPSK symbol under ML detection (`kara_draft.tex:742`,
`759`). -/
def qpskAvgBepFar (wHi wLo ρ σSq : ℝ) : ℝ :=
  avgBepSum qpskFarWeights (qpskFarNu wHi wLo) ρ σSq

/-- Unfolding formula for `qpskAvgBepFar`. -/
theorem qpskAvgBepFar_def (wHi wLo ρ σSq : ℝ) :
    qpskAvgBepFar wHi wLo ρ σSq = avgBepSum qpskFarWeights (qpskFarNu wHi wLo) ρ σSq := by
  unfold qpskAvgBepFar; rfl

/-- Evaluation lemma for `qpskAvgBepFar`. -/
@[simp]
theorem qpskAvgBepFar_apply (wHi wLo ρ σSq : ℝ) :
    qpskAvgBepFar wHi wLo ρ σSq = avgBepSum qpskFarWeights (qpskFarNu wHi wLo) ρ σSq := by
  unfold qpskAvgBepFar; rfl

/-- Rayleigh-averaged BEP of the lower-power QPSK symbol under SIC+ML detection
(`kara_draft.tex:750`, `767`). -/
def qpskAvgBepNear (wHi wLo ρ σSq : ℝ) : ℝ :=
  avgBepSum qpskNearWeights (qpskNearNu wHi wLo) ρ σSq

/-- Unfolding formula for `qpskAvgBepNear`. -/
theorem qpskAvgBepNear_def (wHi wLo ρ σSq : ℝ) :
    qpskAvgBepNear wHi wLo ρ σSq = avgBepSum qpskNearWeights (qpskNearNu wHi wLo) ρ σSq := by
  unfold qpskAvgBepNear; rfl

/-- Evaluation lemma for `qpskAvgBepNear`. -/
@[simp]
theorem qpskAvgBepNear_apply (wHi wLo ρ σSq : ℝ) :
    qpskAvgBepNear wHi wLo ρ σSq = avgBepSum qpskNearWeights (qpskNearNu wHi wLo) ρ σSq := by
  unfold qpskAvgBepNear; rfl

private lemma qpskFarNu_nonneg (wHi wLo : ℝ) (q : Fin 2) : 0 ≤ qpskFarNu wHi wLo q := by
  unfold qpskFarNu
  fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity

private lemma qpskNearNu_nonneg {wHi wLo : ℝ} (hwLo : 0 ≤ wLo) (q : Fin 5) :
    0 ≤ qpskNearNu wHi wLo q := by
  unfold qpskNearNu
  fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] <;> positivity

private lemma qpskFarNu_pos {wHi wLo : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi) (q : Fin 2) :
    0 < qpskFarNu wHi wLo q := by
  unfold qpskFarNu
  fin_cases q
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw))) two_pos
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity

private lemma qpskNearNu_pos {wHi wLo : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi) (q : Fin 5) :
    0 < qpskNearNu wHi wLo q := by
  have hab : 0 < Real.sqrt wHi - Real.sqrt wLo := sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw)
  have h2ab : 0 < 2 * Real.sqrt wHi - Real.sqrt wLo := by
    have : 0 < Real.sqrt wHi := Real.sqrt_pos.mpr (hwLo.trans hw)
    linarith
  unfold qpskNearNu
  fin_cases q
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact half_pos hwLo
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    exact div_pos (sq_pos_of_pos hab) two_pos
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    positivity
  · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    exact div_pos (sq_pos_of_pos h2ab) two_pos
  · simp only [Fin.reduceFinMk, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    positivity

/-- Exact Rayleigh-fading expectation of `qpskFarCondBep` equals `qpskAvgBepFar`. -/
theorem integral_qpskFarCondBep_expMeasure {wHi wLo ρ σSq : ℝ} (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    ∫ γ, qpskFarCondBep wHi wLo ρ γ ∂expMeasure σSq⁻¹ = qpskAvgBepFar wHi wLo ρ σSq := by
  simp_rw [← condBepSum_qpskFar_eq]
  exact integral_condBepSum_expMeasure qpskFarWeights (qpskFarNu wHi wLo) hρ hσSq
    (qpskFarNu_nonneg wHi wLo)

/-- Exact Rayleigh-fading expectation of `qpskNearCondBep` equals `qpskAvgBepNear`. -/
theorem integral_qpskNearCondBep_expMeasure {wHi wLo ρ σSq : ℝ} (hwLo : 0 ≤ wLo)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    ∫ γ, qpskNearCondBep wHi wLo ρ γ ∂expMeasure σSq⁻¹ = qpskAvgBepNear wHi wLo ρ σSq := by
  simp_rw [← condBepSum_qpskNear_eq]
  exact integral_condBepSum_expMeasure qpskNearWeights (qpskNearNu wHi wLo) hρ hσSq
    (qpskNearNu_nonneg hwLo)

private def qpskSingleTerm (c ρ σSq : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.sqrt ((c * ρ * σSq) / (1 + c * ρ * σSq)))

private lemma qpskSingleTerm_pos {c ρ σSq : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    0 < qpskSingleTerm c ρ σSq := by
  dsimp only [qpskSingleTerm]
  have hlt : (c * ρ * σSq) / (1 + c * ρ * σSq) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [show 0 < c * ρ * σSq by positivity])
  have hsqrt : Real.sqrt ((c * ρ * σSq) / (1 + c * ρ * σSq)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

private lemma qpskSingleTerm_lt_half {c ρ σSq : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    qpskSingleTerm c ρ σSq < 1 / 2 := by
  dsimp only [qpskSingleTerm]
  have hpos : 0 < Real.sqrt ((c * ρ * σSq) / (1 + c * ρ * σSq)) := Real.sqrt_pos.mpr (by positivity)
  linarith

private lemma qpskSingleTerm_strictAnti {c₁ c₂ ρ σSq : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    qpskSingleTerm c₂ ρ σSq < qpskSingleTerm c₁ ρ σSq := by
  have hc₂ : 0 < c₂ := hc₁.trans hc
  dsimp only [qpskSingleTerm]
  have hdiv : (c₁ * ρ * σSq) / (1 + c₁ * ρ * σSq) < (c₂ * ρ * σSq) / (1 + c₂ * ρ * σSq) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 0 < (c₂ - c₁) * (ρ * σSq) := mul_pos (sub_pos.mpr hc) (mul_pos hρ hσSq)
    linarith
  have hsqrt : Real.sqrt ((c₁ * ρ * σSq) / (1 + c₁ * ρ * σSq)) <
      Real.sqrt ((c₂ * ρ * σSq) / (1 + c₂ * ρ * σSq)) :=
    Real.sqrt_lt_sqrt (by positivity) hdiv
  linarith

private lemma qpskRadRatio_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ 2 / (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by
  rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx]

private lemma qpskRadRatio_subadditive {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u + v) / Real.sqrt (1 + (u + v) ^ 2) <
      u / Real.sqrt (1 + u ^ 2) + v / Real.sqrt (1 + v ^ 2) := by
  have hu_lt : Real.sqrt (1 + u ^ 2) < Real.sqrt (1 + (u + v) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hv_lt : Real.sqrt (1 + v ^ 2) < Real.sqrt (1 + (u + v) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h1 : u / Real.sqrt (1 + (u + v) ^ 2) < u / Real.sqrt (1 + u ^ 2) :=
    div_lt_div_of_pos_left hu (Real.sqrt_pos.mpr (by positivity)) hu_lt
  have h2 : v / Real.sqrt (1 + (u + v) ^ 2) < v / Real.sqrt (1 + v ^ 2) :=
    div_lt_div_of_pos_left hv (Real.sqrt_pos.mpr (by positivity)) hv_lt
  rw [add_div]
  linarith

/-- `qpskAvgBepFar` is strictly positive whenever $w_{\mathrm{hi}} > w_{\mathrm{lo}} > 0$,
$\rho > 0$, and $\sigma^2 > 0$. -/
theorem qpskAvgBepFar_pos {wHi wLo ρ σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    0 < qpskAvgBepFar wHi wLo ρ σSq := by
  have hc1 : 0 < (Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2 :=
    div_pos (sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw))) two_pos
  have hc2 : 0 < (Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2 := by positivity
  simp only [qpskAvgBepFar_apply, avgBepSum_apply, qpskFarWeights, qpskFarNu, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 := qpskSingleTerm_pos hc1 hρ hσSq
  have h2 := qpskSingleTerm_pos hc2 hρ hσSq
  dsimp only [qpskSingleTerm] at h1 h2
  linarith

/-- `qpskAvgBepFar` is strictly less than $1/2$ whenever $w_{\mathrm{hi}} > w_{\mathrm{lo}} > 0$,
$\rho > 0$, and $\sigma^2 > 0$. -/
theorem qpskAvgBepFar_lt_half {wHi wLo ρ σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    qpskAvgBepFar wHi wLo ρ σSq < 1 / 2 := by
  have hc1 : 0 < (Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2 :=
    div_pos (sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw))) two_pos
  have hc2 : 0 < (Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2 := by positivity
  simp only [qpskAvgBepFar_apply, avgBepSum_apply, qpskFarWeights, qpskFarNu, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 := qpskSingleTerm_lt_half hc1 hρ hσSq
  have h2 := qpskSingleTerm_lt_half hc2 hρ hσSq
  dsimp only [qpskSingleTerm] at h1 h2
  linarith

/-- `qpskAvgBepNear` is strictly positive whenever $w_{\mathrm{hi}} > w_{\mathrm{lo}} > 0$,
$\rho > 0$, and $\sigma^2 > 0$. -/
theorem qpskAvgBepNear_pos {wHi wLo ρ σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    0 < qpskAvgBepNear wHi wLo ρ σSq := by
  set a : ℝ := Real.sqrt wHi
  set b : ℝ := Real.sqrt wLo
  have hb : 0 < b := Real.sqrt_pos.mpr hwLo
  have hab : 0 < a - b := sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw)
  have hc0 : 0 < wLo / 2 := half_pos hwLo
  have hc1 : 0 < (a - b) ^ 2 / 2 := div_pos (sq_pos_of_pos hab) two_pos
  have hc2 : 0 < (a + b) ^ 2 / 2 := by positivity
  have hc3 : 0 < (2 * a - b) ^ 2 / 2 := div_pos (sq_pos_of_pos (by linarith)) two_pos
  have hc4 : 0 < (2 * a + b) ^ 2 / 2 := by positivity
  have hc02 : wLo / 2 < (a + b) ^ 2 / 2 := by
    have hb2 : b ^ 2 = wLo := Real.sq_sqrt hwLo.le
    nlinarith
  have hc13 : (a - b) ^ 2 / 2 < (2 * a - b) ^ 2 / 2 := by nlinarith
  have h0_pos := qpskSingleTerm_pos hc0 hρ hσSq
  have h4_pos := qpskSingleTerm_pos hc4 hρ hσSq
  have h02 := qpskSingleTerm_strictAnti hc0 hc02 hρ hσSq
  have h13 := qpskSingleTerm_strictAnti hc1 hc13 hρ hσSq
  simp only [qpskAvgBepNear_apply, avgBepSum_apply, qpskNearWeights, qpskNearNu,
    Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  dsimp only [qpskSingleTerm] at h0_pos h4_pos h02 h13
  dsimp only [a, b] at h02 h13
  linarith

/-- `qpskAvgBepNear` is strictly less than $1/2$ whenever $w_{\mathrm{hi}} > w_{\mathrm{lo}} > 0$,
$\rho > 0$, and $\sigma^2 > 0$. -/
theorem qpskAvgBepNear_lt_half {wHi wLo ρ σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hρ : 0 < ρ) (hσSq : 0 < σSq) :
    qpskAvgBepNear wHi wLo ρ σSq < 1 / 2 := by
  set a : ℝ := Real.sqrt wHi
  set b : ℝ := Real.sqrt wLo
  set s : ℝ := Real.sqrt (ρ * σSq / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < a := Real.sqrt_pos.mpr (hwLo.trans hw)
  have hb : 0 < b := Real.sqrt_pos.mpr hwLo
  have hab : 0 < a - b := sub_pos.mpr (Real.sqrt_lt_sqrt hwLo.le hw)
  have h2ab : 0 < 2 * a - b := by linarith
  have h2ab_sum : 0 < 2 * a + b := by positivity
  let g : ℝ → ℝ := fun u ↦ u / Real.sqrt (1 + u ^ 2)
  have hg_eq : ∀ x : ℝ, 0 ≤ x →
      Real.sqrt (((x ^ 2 / 2) * ρ * σSq) / (1 + (x ^ 2 / 2) * ρ * σSq)) = g (s * x) := by
    intro x hx
    have hmul : (x ^ 2 / 2) * ρ * σSq = (s * x) ^ 2 := by
      dsimp only [s]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hmul, qpskRadRatio_eq (mul_nonneg hs.le hx)]
  have hg_wLo : Real.sqrt ((wLo / 2 * ρ * σSq) / (1 + wLo / 2 * ρ * σSq)) = g (s * b) := by
    have hb2 : b ^ 2 = wLo := Real.sq_sqrt hwLo.le
    rw [← hb2]
    exact hg_eq b hb.le
  have hsub1 : g (s * a) < g (s * (a - b)) + g (s * b) := by
    have hsplit : s * a = s * (a - b) + s * b := by ring
    dsimp only [g]
    rw [hsplit]
    exact qpskRadRatio_subadditive (mul_pos hs hab) (mul_pos hs hb)
  have hsub2 : g (s * (a + b)) < g (s * a) + g (s * b) := by
    have hsplit : s * (a + b) = s * a + s * b := by ring
    dsimp only [g]
    rw [hsplit]
    exact qpskRadRatio_subadditive (mul_pos hs ha) (mul_pos hs hb)
  have hc34 : (2 * a - b) ^ 2 / 2 < (2 * a + b) ^ 2 / 2 := by nlinarith
  have h34_term := qpskSingleTerm_strictAnti (div_pos (sq_pos_of_pos h2ab) two_pos) hc34 hρ hσSq
  dsimp only [qpskSingleTerm] at h34_term
  rw [hg_eq (2 * a - b) h2ab.le, hg_eq (2 * a + b) h2ab_sum.le] at h34_term
  simp only [qpskAvgBepNear_apply, avgBepSum_apply, qpskNearWeights, qpskNearNu,
    Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  change (1 / 2) * (1 - Real.sqrt ((wLo / 2 * ρ * σSq) / (1 + wLo / 2 * ρ * σSq))) +
    ((1 / 2) / 2) *
      (1 - Real.sqrt (((a - b) ^ 2 / 2 * ρ * σSq) / (1 + (a - b) ^ 2 / 2 * ρ * σSq))) +
    (-(1 / 2) / 2) *
      (1 - Real.sqrt (((a + b) ^ 2 / 2 * ρ * σSq) / (1 + (a + b) ^ 2 / 2 * ρ * σSq))) +
    (-(1 / 2) / 2) *
      (1 - Real.sqrt (((2 * a - b) ^ 2 / 2 * ρ * σSq) / (1 + (2 * a - b) ^ 2 / 2 * ρ * σSq))) +
    ((1 / 2) / 2) *
      (1 - Real.sqrt (((2 * a + b) ^ 2 / 2 * ρ * σSq) / (1 + (2 * a + b) ^ 2 / 2 * ρ * σSq))) <
    1 / 2
  rw [hg_wLo, hg_eq (a - b) hab.le, hg_eq (a + b) (by positivity),
    hg_eq (2 * a - b) h2ab.le, hg_eq (2 * a + b) h2ab_sum.le]
  linarith

/-- End-to-end QPSK ABEP of near user $D_1$ in R-DFNOMA (Eq. (41), `kara_draft.tex:775`):
$D_1$'s symbol is higher-power ($\alpha_1 > \alpha_2$) on $S \to R$ and lower-power
($\beta_1 < \beta_2$) on $R \to D_1$. -/
def qpskE2eBepR1 (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ) : ℝ :=
  e2eBep (qpskAvgBepFar α₁ α₂ ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1)

/-- Unfolding formula for `qpskE2eBepR1`. -/
theorem qpskE2eBepR1_def (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ) :
    qpskE2eBepR1 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 =
      e2eBep (qpskAvgBepFar α₁ α₂ ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1) := by
  unfold qpskE2eBepR1; rfl

/-- Evaluation lemma for `qpskE2eBepR1`. -/
@[simp]
theorem qpskE2eBepR1_apply (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ) :
    qpskE2eBepR1 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 =
      e2eBep (qpskAvgBepFar α₁ α₂ ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1) := by
  unfold qpskE2eBepR1; rfl

/-- End-to-end QPSK ABEP of far user $D_2$ in R-DFNOMA (Eq. (42), `kara_draft.tex:784`):
$D_2$'s symbol is lower-power ($\alpha_2 < \alpha_1$) on $S \to R$ and higher-power
($\beta_2 > \beta_1$) on $R \to D_2$. -/
def qpskE2eBepR2 (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ) : ℝ :=
  e2eBep (qpskAvgBepNear α₁ α₂ ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2)

/-- Unfolding formula for `qpskE2eBepR2`. -/
theorem qpskE2eBepR2_def (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ) :
    qpskE2eBepR2 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 =
      e2eBep (qpskAvgBepNear α₁ α₂ ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2) := by
  unfold qpskE2eBepR2; rfl

/-- Evaluation lemma for `qpskE2eBepR2`. -/
@[simp]
theorem qpskE2eBepR2_apply (ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ) :
    qpskE2eBepR2 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 =
      e2eBep (qpskAvgBepNear α₁ α₂ ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2) := by
  unfold qpskE2eBepR2; rfl

/-- End-to-end QPSK ABEP of near user $D_1$ in C-DFNOMA:
$D_1$'s symbol is lower-power on both hops ($\alpha_1^* < \alpha_2^*$ and $\beta_1 < \beta_2$). -/
def qpskE2eBepC1 (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ) : ℝ :=
  e2eBep (qpskAvgBepNear α₂Star α₁Star ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1)

/-- Unfolding formula for `qpskE2eBepC1`. -/
theorem qpskE2eBepC1_def (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ) :
    qpskE2eBepC1 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 =
      e2eBep (qpskAvgBepNear α₂Star α₁Star ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1) := by
  unfold qpskE2eBepC1; rfl

/-- Evaluation lemma for `qpskE2eBepC1`. -/
@[simp]
theorem qpskE2eBepC1_apply (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ) :
    qpskE2eBepC1 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 =
      e2eBep (qpskAvgBepNear α₂Star α₁Star ρS σSqSr) (qpskAvgBepNear β₂ β₁ ρR σSqR1) := by
  unfold qpskE2eBepC1; rfl

/-- End-to-end QPSK ABEP of far user $D_2$ in C-DFNOMA:
$D_2$'s symbol is higher-power on both hops ($\alpha_2^* > \alpha_1^*$ and $\beta_2 > \beta_1$). -/
def qpskE2eBepC2 (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) : ℝ :=
  e2eBep (qpskAvgBepFar α₂Star α₁Star ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2)

/-- Unfolding formula for `qpskE2eBepC2`. -/
theorem qpskE2eBepC2_def (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) :
    qpskE2eBepC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 =
      e2eBep (qpskAvgBepFar α₂Star α₁Star ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2) := by
  unfold qpskE2eBepC2; rfl

/-- Evaluation lemma for `qpskE2eBepC2`. -/
@[simp]
theorem qpskE2eBepC2_apply (ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ) :
    qpskE2eBepC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 =
      e2eBep (qpskAvgBepFar α₂Star α₁Star ρS σSqSr) (qpskAvgBepFar β₂ β₁ ρR σSqR2) := by
  unfold qpskE2eBepC2; rfl

/-- Bundled R-DFNOMA end-to-end QPSK ABEP for near user $D_1$. -/
def RDFPowerAllocation.qpskE2eBep1 (p : RDFPowerAllocation) (g : RelayLinkGeometry) : ℝ :=
  qpskE2eBepR1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ g.σSqSr g.σSqR1

/-- Bundled R-DFNOMA end-to-end QPSK ABEP for far user $D_2$. -/
def RDFPowerAllocation.qpskE2eBep2 (p : RDFPowerAllocation) (g : RelayLinkGeometry) : ℝ :=
  qpskE2eBepR2 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ g.σSqSr g.σSqR2

/-- Bundled C-DFNOMA end-to-end QPSK ABEP for near user $D_1$. -/
def CDFPowerAllocation.qpskE2eBep1 (p : CDFPowerAllocation) (g : RelayLinkGeometry) : ℝ :=
  qpskE2eBepC1 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ g.σSqSr g.σSqR1

/-- Bundled C-DFNOMA end-to-end QPSK ABEP for far user $D_2$. -/
def CDFPowerAllocation.qpskE2eBep2 (p : CDFPowerAllocation) (g : RelayLinkGeometry) : ℝ :=
  qpskE2eBepC2 g.ρS g.ρR p.α₁Star p.α₂Star p.β₁ p.β₂ g.σSqSr g.σSqR2

/-- Under complementary Phase-1 power allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$,
C-DFNOMA $D_1$ suffers SIC+ML error on both hops. -/
theorem CDFPowerAllocation.qpskE2eBep1_toComplementaryCDF (p : RDFPowerAllocation)
    (g : RelayLinkGeometry) :
    p.toComplementaryCDF.qpskE2eBep1 g =
      e2eBep (qpskAvgBepNear p.α₁ p.α₂ g.ρS g.σSqSr) (qpskAvgBepNear p.β₂ p.β₁ g.ρR g.σSqR1) := by
  unfold CDFPowerAllocation.qpskE2eBep1
  rfl

/-- Under complementary Phase-1 power allocation $(\alpha_1^*, \alpha_2^*) = (\alpha_2, \alpha_1)$,
C-DFNOMA $D_2$ enjoys ML detection without SIC on both hops. -/
theorem CDFPowerAllocation.qpskE2eBep2_toComplementaryCDF (p : RDFPowerAllocation)
    (g : RelayLinkGeometry) :
    p.toComplementaryCDF.qpskE2eBep2 g =
      e2eBep (qpskAvgBepFar p.α₁ p.α₂ g.ρS g.σSqSr) (qpskAvgBepFar p.β₂ p.β₁ g.ρR g.σSqR2) := by
  unfold CDFPowerAllocation.qpskE2eBep2
  rfl

private lemma e2eBep_pos_of_lt_half {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁' : p₁ < 1 / 2)
    (hp₂ : 0 < p₂) (hp₂' : p₂ < 1 / 2) :
    0 < e2eBep p₁ p₂ :=
  e2eBep_pos hp₁ (hp₁'.trans (by norm_num)) hp₂ (hp₂'.trans (by norm_num))

/-- Strict positivity $0 < P_{1,\mathrm{R}}^{(e2e)}$ for R-DFNOMA near user $D_1$. -/
theorem qpskE2eBepR1_pos {ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    0 < qpskE2eBepR1 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 :=
  e2eBep_pos_of_lt_half (qpskAvgBepFar_pos hα₂ hα hρS hσSr) (qpskAvgBepFar_lt_half hα₂ hα hρS hσSr)
    (qpskAvgBepNear_pos hβ₁ hβ hρR hσR1) (qpskAvgBepNear_lt_half hβ₁ hβ hρR hσR1)

/-- Strict upper bound $P_{1,\mathrm{R}}^{(e2e)} < 1/2$ for R-DFNOMA near user $D_1$. -/
theorem qpskE2eBepR1_lt_half {ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    qpskE2eBepR1 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR1 < 1 / 2 :=
  e2eBep_lt_half (qpskAvgBepFar_lt_half hα₂ hα hρS hσSr) (qpskAvgBepNear_lt_half hβ₁ hβ hρR hσR1)

/-- Strict positivity $0 < P_{2,\mathrm{R}}^{(e2e)}$ for R-DFNOMA far user $D_2$. -/
theorem qpskE2eBepR2_pos {ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    0 < qpskE2eBepR2 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 :=
  e2eBep_pos_of_lt_half (qpskAvgBepNear_pos hα₂ hα hρS hσSr)
    (qpskAvgBepNear_lt_half hα₂ hα hρS hσSr) (qpskAvgBepFar_pos hβ₁ hβ hρR hσR2)
    (qpskAvgBepFar_lt_half hβ₁ hβ hρR hσR2)

/-- Strict upper bound $P_{2,\mathrm{R}}^{(e2e)} < 1/2$ for R-DFNOMA far user $D_2$. -/
theorem qpskE2eBepR2_lt_half {ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    qpskE2eBepR2 ρS ρR α₁ α₂ β₁ β₂ σSqSr σSqR2 < 1 / 2 :=
  e2eBep_lt_half (qpskAvgBepNear_lt_half hα₂ hα hρS hσSr) (qpskAvgBepFar_lt_half hβ₁ hβ hρR hσR2)

/-- Strict positivity $0 < P_{1,\mathrm{C}}^{(e2e)}$ for C-DFNOMA near user $D_1$. -/
theorem qpskE2eBepC1_pos {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    0 < qpskE2eBepC1 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 :=
  e2eBep_pos_of_lt_half (qpskAvgBepNear_pos hα₁ hα hρS hσSr)
    (qpskAvgBepNear_lt_half hα₁ hα hρS hσSr) (qpskAvgBepNear_pos hβ₁ hβ hρR hσR1)
    (qpskAvgBepNear_lt_half hβ₁ hβ hρR hσR1)

/-- Strict upper bound $P_{1,\mathrm{C}}^{(e2e)} < 1/2$ for C-DFNOMA near user $D_1$. -/
theorem qpskE2eBepC1_lt_half {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    qpskE2eBepC1 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR1 < 1 / 2 :=
  e2eBep_lt_half (qpskAvgBepNear_lt_half hα₁ hα hρS hσSr) (qpskAvgBepNear_lt_half hβ₁ hβ hρR hσR1)

/-- Strict positivity $0 < P_{2,\mathrm{C}}^{(e2e)}$ for C-DFNOMA far user $D_2$. -/
theorem qpskE2eBepC2_pos {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    0 < qpskE2eBepC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 :=
  e2eBep_pos_of_lt_half (qpskAvgBepFar_pos hα₁ hα hρS hσSr) (qpskAvgBepFar_lt_half hα₁ hα hρS hσSr)
    (qpskAvgBepFar_pos hβ₁ hβ hρR hσR2) (qpskAvgBepFar_lt_half hβ₁ hβ hρR hσR2)

/-- Strict upper bound $P_{2,\mathrm{C}}^{(e2e)} < 1/2$ for C-DFNOMA far user $D_2$. -/
theorem qpskE2eBepC2_lt_half {ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ}
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star)
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    qpskE2eBepC2 ρS ρR α₁Star α₂Star β₁ β₂ σSqSr σSqR2 < 1 / 2 :=
  e2eBep_lt_half (qpskAvgBepFar_lt_half hα₁ hα hρS hσSr) (qpskAvgBepFar_lt_half hβ₁ hβ hρR hσR2)

/-- High-SNR limit: `qpskAvgBepFar wHi wLo ρ σSq` tends to $0$ as $\rho \to +\infty$. -/
theorem tendsto_qpskAvgBepFar_atTop {wHi wLo σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hσSq : 0 < σSq) : Tendsto (fun ρ ↦ qpskAvgBepFar wHi wLo ρ σSq) atTop (𝓝 0) :=
  tendsto_avgBepSum_atTop qpskFarWeights (qpskFarNu wHi wLo) hσSq (qpskFarNu_pos hwLo hw)

/-- High-SNR limit: `qpskAvgBepNear wHi wLo ρ σSq` tends to $0$ as $\rho \to +\infty$. -/
theorem tendsto_qpskAvgBepNear_atTop {wHi wLo σSq : ℝ} (hwLo : 0 < wLo) (hw : wLo < wHi)
    (hσSq : 0 < σSq) : Tendsto (fun ρ ↦ qpskAvgBepNear wHi wLo ρ σSq) atTop (𝓝 0) :=
  tendsto_avgBepSum_atTop qpskNearWeights (qpskNearNu wHi wLo) hσSq (qpskNearNu_pos hwLo hw)

/-- High-SNR limit: R-DFNOMA $D_1$ end-to-end QPSK ABEP vanishes as $\rho \to +\infty$. -/
theorem tendsto_qpskE2eBepR1_atTop {α₁ α₂ β₁ β₂ σSqSr σSqR1 : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    Tendsto (fun ρ ↦ qpskE2eBepR1 ρ ρ α₁ α₂ β₁ β₂ σSqSr σSqR1) atTop (𝓝 0) :=
  tendsto_e2eBep_zero (tendsto_qpskAvgBepFar_atTop hα₂ hα hσSr)
    (tendsto_qpskAvgBepNear_atTop hβ₁ hβ hσR1)

/-- High-SNR limit: R-DFNOMA $D_2$ end-to-end QPSK ABEP vanishes as $\rho \to +\infty$. -/
theorem tendsto_qpskE2eBepR2_atTop {α₁ α₂ β₁ β₂ σSqSr σSqR2 : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    Tendsto (fun ρ ↦ qpskE2eBepR2 ρ ρ α₁ α₂ β₁ β₂ σSqSr σSqR2) atTop (𝓝 0) :=
  tendsto_e2eBep_zero (tendsto_qpskAvgBepNear_atTop hα₂ hα hσSr)
    (tendsto_qpskAvgBepFar_atTop hβ₁ hβ hσR2)

/-- High-SNR limit: C-DFNOMA $D_1$ end-to-end QPSK ABEP vanishes as $\rho \to +\infty$. -/
theorem tendsto_qpskE2eBepC1_atTop {α₁Star α₂Star β₁ β₂ σSqSr σSqR1 : ℝ}
    (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    Tendsto (fun ρ ↦ qpskE2eBepC1 ρ ρ α₁Star α₂Star β₁ β₂ σSqSr σSqR1) atTop (𝓝 0) :=
  tendsto_e2eBep_zero (tendsto_qpskAvgBepNear_atTop hα₁ hα hσSr)
    (tendsto_qpskAvgBepNear_atTop hβ₁ hβ hσR1)

/-- High-SNR limit: C-DFNOMA $D_2$ end-to-end QPSK ABEP vanishes as $\rho \to +\infty$. -/
theorem tendsto_qpskE2eBepC2_atTop {α₁Star α₂Star β₁ β₂ σSqSr σSqR2 : ℝ}
    (hα₁ : 0 < α₁Star) (hα : α₁Star < α₂Star) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    Tendsto (fun ρ ↦ qpskE2eBepC2 ρ ρ α₁Star α₂Star β₁ β₂ σSqSr σSqR2) atTop (𝓝 0) :=
  tendsto_e2eBep_zero (tendsto_qpskAvgBepFar_atTop hα₁ hα hσSr)
    (tendsto_qpskAvgBepFar_atTop hβ₁ hβ hσR2)

end Papers.arxiv_2004_12353

end
