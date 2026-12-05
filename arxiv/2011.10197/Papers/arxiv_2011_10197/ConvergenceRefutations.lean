module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Xiaoming Chen, Derrick Wing
   Kwan Ng, Caijun Zhong, Zhaoyang Zhang, "Cooperative Activity Detection: Sourced and Unsourced
   Massive Random Access Paradigms", arXiv:2011.10197 (v1), https://arxiv.org/abs/2011.10197v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2011_10197.MatrixCalculus
public import Papers.arxiv_2011_10197.RegularizationAndProx

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Cooperative Activity Detection: Stationarity, Non-Vacuity, and Convergence Refutations

Formalizes the stochastic masked gradient, Bregman divergence, subdifferential stationarity
condition, fixed-point characterization under full gradients, standing-hypothesis non-vacuity, and
explicit counterexamples refuting Appendix A convexity, Lemma 1, and Lemma 2 in Section V.B and
Appendices A–B of *Cooperative Activity Detection: Sourced and Unsourced Massive Random Access
Paradigms* (`arXiv:2011.10197v1`).

Theorem 1 (`Final.tex:421-428`) is omitted as downstream of the refuted Lemma 1 and Lemma 2.

## Main declarations

- `Papers.arxiv_2011_10197.paperBregmanDiv`: paper Bregman divergence $d_f(\mathbf{x},\mathbf{y})$
  (`Final.tex:383-385`).
- `Papers.arxiv_2011_10197.stochasticGrad`,
  `Papers.arxiv_2011_10197.integral_stochasticGrad`:
  non-dense masked stochastic gradient `\eqref{gt}` (`Final.tex:211-216`) and its expectation.
- `Papers.arxiv_2011_10197.stationarityCondition`: subdifferential stationarity `\eqref{hold}`
  (`Final.tex:399-402`).
- `Papers.arxiv_2011_10197.lem2_fullGrad_fixedPoint`,
  `Papers.arxiv_2011_10197.lem3_fixedPoint`,
  `Papers.arxiv_2011_10197.weighted_subgrad_update`: sound fixed-point characterizations when
  the gradient mask is active and incremental neighbor subgradient update `\eqref{full}`.
- `Papers.arxiv_2011_10197.standingHypotheses_nonempty`: joint satisfiability of all Section II–V
  standing hypotheses on a cooperative access-point network.
- `Papers.arxiv_2011_10197.mlCost_not_convexOn`, `Papers.arxiv_2011_10197.pro1_refuted`,
  `Papers.arxiv_2011_10197.pro2_refuted`: refutation of Euclidean convexity of $f$ and
  Appendix A inequalities `(54)`–`(55)`.
- `Papers.arxiv_2011_10197.lemma1_refuted`: standard-Lean-axioms disproof of Lemma 1
  (`Final.tex:375-385`, ) under all standing and local hypotheses.
- `Papers.arxiv_2011_10197.lemma2_refuted`: standard-Lean-axioms disproof of Lemma 2
  (`Final.tex:394-402`, ) under all standing and local hypotheses.

## Source correspondence

- `weighted_subgrad_update`: Equation `(17)` (, `Final.tex:184-186`).
- `stochasticGrad`, `integral_stochasticGrad`: Equation `(22)` (, `Final.tex:211-216`).
- `paperBregmanDiv`, `lemma1_refuted`: Lemma 1 (, `Final.tex:375-385`).
- `stationarityCondition`, `lem2_fullGrad_fixedPoint`, `lem3_fixedPoint`, `lemma2_refuted`:
  Lemma 2 (, , , `Final.tex:394-402`).
- `mlCost_not_convexOn`, `pro1_refuted`, `pro2_refuted`: Appendix A (`Final.tex:620-627`).

## Formalization notes

See `Papers/arxiv_2011_10197/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full details on the refutations of Lemma 1 (`Final.tex:375-385`) and Lemma 2
(`Final.tex:394-402`).
-/

public section

namespace Papers.arxiv_2011_10197

open MeasureTheory
open scoped ComplexOrder NNReal InnerProductSpace Matrix

section DefinitionsAndTrueFixedPoints

/-- Paper Bregman divergence $d_f(\mathbf{x}, \mathbf{y}) := f(\mathbf{x}) - f(\mathbf{y}) -
\langle \nabla f(\mathbf{x}), \mathbf{x} - \mathbf{y} \rangle$ from `Final.tex:383-385`. -/
noncomputable def paperBregmanDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (x y : E) : ℝ :=
  f x - f y - ⟪gradf x, x - y⟫_ℝ

theorem paperBregmanDiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) :
    paperBregmanDiv f gradf = fun x y ↦ f x - f y - ⟪gradf x, x - y⟫_ℝ := by rfl

@[simp]
theorem paperBregmanDiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (gradf : E → E) (x y : E) :
    paperBregmanDiv f gradf x y = f x - f y - ⟪gradf x, x - y⟫_ℝ := by rfl

/-- Non-dense stochastic gradient update `\eqref{gt}` (`Final.tex:211-216`): returns `gradVal`
when `mask ω = true` and `0` otherwise. -/
def stochasticGrad {Ω ιN : Type*} (mask : Ω → Bool) (gradVal : EuclideanSpace ℝ ιN)
    (ω : Ω) : EuclideanSpace ℝ ιN :=
  if mask ω then gradVal else 0

theorem stochasticGrad_def {Ω ιN : Type*} (mask : Ω → Bool) (gradVal : EuclideanSpace ℝ ιN) :
    stochasticGrad mask gradVal = fun ω ↦ if mask ω then gradVal else 0 := by rfl

@[simp]
theorem stochasticGrad_apply {Ω ιN : Type*} (mask : Ω → Bool) (gradVal : EuclideanSpace ℝ ιN)
    (ω : Ω) :
    stochasticGrad mask gradVal ω = if mask ω then gradVal else 0 := by rfl

/-- Expectation $\mathbb{E}[\widetilde{\nabla f}] = \bar{p} \nabla f$ for a masked stochastic
gradient taking `gradVal` on an event of finite measure $\bar{p} \ge 0$ and `0` elsewhere. -/
theorem integral_stochasticGrad {Ω ιN : Type*} [Fintype ιN] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {mask : Ω → Bool} (hmeas : MeasurableSet {ω | mask ω = true})
    {pBar : ℝ} (hp0 : 0 ≤ pBar) (hp : μ {ω | mask ω = true} = ENNReal.ofReal pBar)
    (gradVal : EuclideanSpace ℝ ιN) :
    ∫ ω, stochasticGrad mask gradVal ω ∂μ = pBar • gradVal := by
  have heq : stochasticGrad mask gradVal =
      Set.indicator {ω | mask ω = true} (fun _ ↦ gradVal) := by
    ext ω
    by_cases h : mask ω = true <;> simp [Set.indicator, h]
  rw [heq, integral_indicator hmeas, setIntegral_const]
  change (μ {ω | mask ω = true}).toReal • gradVal = pBar • gradVal
  rw [hp, ENNReal.toReal_ofReal hp0]

/-- Step-size interval condition `\eqref{ss}` (`Final.tex:382, 421, 640`):
$\frac{1}{\mathcal{L}_f + \epsilon} \le \eta < \min\!\left(\frac{2}{\mathcal{L}_f},
\frac{1}{\epsilon}\right)$. -/
def SatisfiesStepSizeCondition (L_f ε η : ℝ) : Prop :=
  0 < L_f ∧ 0 < ε ∧ 1 / (L_f + ε) ≤ η ∧ η < min (2 / L_f) (1 / ε)

theorem satisfiesStepSizeCondition_def (L_f ε η : ℝ) :
    SatisfiesStepSizeCondition L_f ε η =
      (0 < L_f ∧ 0 < ε ∧ 1 / (L_f + ε) ≤ η ∧ η < min (2 / L_f) (1 / ε)) := by rfl

@[simp]
theorem satisfiesStepSizeCondition_iff {L_f ε η : ℝ} :
    SatisfiesStepSizeCondition L_f ε η ↔
      (0 < L_f ∧ 0 < ε ∧ 1 / (L_f + ε) ≤ η ∧ η < min (2 / L_f) (1 / ε)) := Iff.rfl

/-- Subdifferential stationarity condition `\eqref{hold}` (`Final.tex:399-401`) at AP `b`. -/
def stationarityCondition {ιB ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] [DecidableEq ιB]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (θ β τ : ℝ)
    (γStar : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    (xStar : ιB → EuclideanSpace ℝ ιN) (rhoStar : EuclideanSpace ℝ ιN) : Prop :=
  (∀ l ∈ neighbors b,
    xStar l ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
      (fun u ↦ (similarityAtom (γStar l) u : EReal)) (γStar b)) ∧
    rhoStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
      (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal))
      (γStar b) ∧
    mlCostGrad S σ SigmaHat (γStar b) +
      τ • ∑ l ∈ neighbors b, c l b • xStar l + β • rhoStar = 0

theorem stationarityCondition_def {ιB ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] [DecidableEq ιB]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (θ β τ : ℝ)
    (γStar : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    (xStar : ιB → EuclideanSpace ℝ ιN) (rhoStar : EuclideanSpace ℝ ιN) :
    stationarityCondition S σ SigmaHat neighbors c θ β τ γStar b xStar rhoStar =
      ((∀ l ∈ neighbors b,
        xStar l ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
          (fun u ↦ (similarityAtom (γStar l) u : EReal)) (γStar b)) ∧
        rhoStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
          (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal))
          (γStar b) ∧
        mlCostGrad S σ SigmaHat (γStar b) +
          τ • ∑ l ∈ neighbors b, c l b • xStar l + β • rhoStar = 0) := by rfl

/-- Rescaling identity $\mathrm{prox}_{\eta (c \varphi)}(x) = \mathrm{prox}_{(c \eta) \varphi}(x)$
for a proper, convex, lower semicontinuous real potential $\varphi$ and positive $c, \eta$. -/
theorem proximalOp_const_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {c η : ℝ≥0} (hc : 0 < c) (hη : 0 < η) (x : H) :
    VariationalAnalysis.proximalOp (fun u ↦ (((c : ℝ) * φ u : ℝ) : EReal)) η x =
      VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x := by
  have hφ_prop : VariationalAnalysis.IsProperPotential (fun u ↦ (φ u : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hcφ_prop : VariationalAnalysis.IsProperPotential
      (fun u ↦ (((c : ℝ) * φ u : ℝ) : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hφ_conv : Convex ℝ {q : H × ℝ | (φ q.1 : EReal) ≤ q.2} := by
    convert hconv.convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hcφ_conv : Convex ℝ {q : H × ℝ | (((c : ℝ) * φ q.1 : ℝ) : EReal) ≤ q.2} := by
    have hconvc : ConvexOn ℝ Set.univ (fun u ↦ (c : ℝ) * φ u) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      calc (c : ℝ) * φ (a • u + b • v)
          ≤ (c : ℝ) * (a * φ u + b * φ v) :=
            mul_le_mul_of_nonneg_left (hconv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab)
              c.coe_nonneg
        _ = a * ((c : ℝ) * φ u) + b * ((c : ℝ) * φ v) := by ring
    convert hconvc.convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hφ_lsc : LowerSemicontinuous (fun u ↦ (φ u : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hcφ_lsc : LowerSemicontinuous (fun u ↦ (((c : ℝ) * φ u : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_const.mul hcont)).lowerSemicontinuous
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hcφ_prop hcφ_conv hcφ_lsc hη,
    TauCeti.mem_subdifferential_coe_iff]
  have hmem : ((c * η : ℝ≥0) : ℝ)⁻¹ •
      (x - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x) ∈
      TauCeti.subdifferential (innerₗ H) (fun u ↦ (φ u : EReal))
        (VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x) :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hφ_prop hφ_conv hφ_lsc (mul_pos hc hη)).mp rfl
  rw [TauCeti.mem_subdifferential_coe_iff] at hmem
  intro z
  have hz := hmem z
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hmul : (c : ℝ) • (((c * η : ℝ≥0) : ℝ)⁻¹ •
      (x - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x)) =
      (η : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x) := by
    rw [NNReal.coe_mul, smul_smul]
    congr 1
    field_simp [hc_pos.ne', hη_pos.ne']
  have hz_scaled := mul_le_mul_of_nonneg_left hz c.coe_nonneg
  have heq : (c : ℝ) * (innerₗ H) (z - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal))
      (c * η) x) (((c * η : ℝ≥0) : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp
      (fun u ↦ (φ u : EReal)) (c * η) x)) =
      (innerₗ H) (z - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal)) (c * η) x)
        ((η : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp (fun u ↦ (φ u : EReal))
          (c * η) x)) := by
    rw [← smul_eq_mul (a := (c : ℝ)), ← LinearMap.map_smul, hmul]
  rw [mul_add, heq] at hz_scaled
  exact hz_scaled

private lemma isProperPotential_similarity {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    VariationalAnalysis.IsProperPotential (fun u ↦ (similarityAtom γl u : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convex_epigraph_similarity {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    Convex ℝ {q : EuclideanSpace ℝ ιN × ℝ | (similarityAtom γl q.1 : EReal) ≤ q.2} := by
  convert (convexOn_similarityAtom γl).convex_epigraph using 1
  ext ⟨u, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_similarity {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    LowerSemicontinuous (fun u ↦ (similarityAtom γl u : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_similarityAtom γl)).lowerSemicontinuous

private lemma continuous_sparsityPenalty_update {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) {θ : ℝ} (hθ : 0 < θ) (γ : ιB → EuclideanSpace ℝ ιN)
    (b : ιB) :
    Continuous (fun u : EuclideanSpace ℝ ιN ↦
      sparsityPenalty neighbors θ (Function.update γ b u) b) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasGradientAt_sparsityPenalty_update neighbors hθ γ b u).continuousAt

/-- Soundness of `\eqref{lem3}` (`Final.tex:396`): whenever `zStar = γStar b` and
`xStar ∈ ∂Ψ_l(γStar b)`, the proximal step of `Ψ_l` leaves `γStar b` fixed. -/
theorem lem3_fixedPoint {ιN : Type*} [Fintype ιN]
    (γl γStar : EuclideanSpace ℝ ιN) {xStar : EuclideanSpace ℝ ιN}
    (hx : xStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
      (fun u ↦ (similarityAtom γl u : EReal)) γStar)
    {τ : ℝ≥0} (hτ : 0 < τ) {η_lt : ℝ≥0} (hη : 0 < η_lt) :
    γStar = VariationalAnalysis.proximalOp
      (fun u ↦ (similarityAtom γl u : EReal))
      (τ * η_lt) (γStar + ((τ * η_lt : ℝ≥0) : ℝ) • xStar) := by
  have hpos : 0 < τ * η_lt := mul_pos hτ hη
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_similarity γl) (convex_epigraph_similarity γl)
    (lowerSemicontinuous_similarity γl) hpos]
  have hne : ((τ * η_lt : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hpos).ne'
  have heq : ((τ * η_lt : ℝ≥0) : ℝ)⁻¹ •
      ((γStar + ((τ * η_lt : ℝ≥0) : ℝ) • xStar) - γStar) = xStar := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rwa [heq]

/-- Conditional soundness of `\eqref{lem2}` (`Final.tex:396`): on the event where the full
gradient `∇f(γStar b)` is evaluated (`mask ω = true`), stationarity `\eqref{hold}` implies
that the backward sparsity-prox step leaves `γStar b` fixed. -/
theorem lem2_fullGrad_fixedPoint {ιB ιL ιN : Type*} [DecidableEq ιB] [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) {θ : ℝ} (hθ : 0 < θ)
    {β τ : ℝ≥0} (hβ : 0 < β) (γStar : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    {xStar : ιB → EuclideanSpace ℝ ιN} {rhoStar : EuclideanSpace ℝ ιN}
    (hstat : stationarityCondition S σ SigmaHat neighbors c θ β τ γStar b xStar rhoStar)
    {η : ℝ≥0} (hη : 0 < η) :
    let xSum : EuclideanSpace ℝ ιN := ∑ l ∈ neighbors b, c l b • xStar l;
    γStar b = VariationalAnalysis.proximalOp
      (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal))
      (β * η)
      (γStar b - (η : ℝ) • mlCostGrad S σ SigmaHat (γStar b) -
        ((τ : ℝ) * (η : ℝ)) • xSum) := by
  intro xSum
  have hg_prop : VariationalAnalysis.IsProperPotential
      (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_conv : Convex ℝ {q : EuclideanSpace ℝ ιN × ℝ |
      (sparsityPenalty neighbors θ (Function.update γStar b q.1) b : EReal) ≤ q.2} := by
    convert (convexOn_sparsityPenalty_update neighbors hθ γStar b).convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hg_lsc : LowerSemicontinuous
      (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_sparsityPenalty_update neighbors hθ γStar b)).lowerSemicontinuous
  have hpos : 0 < β * η := mul_pos hβ hη
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg_prop hg_conv hg_lsc hpos]
  have hβ_ne : (β : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hβ).ne'
  have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hη).ne'
  have hgrad_eq : mlCostGrad S σ SigmaHat (γStar b) + (τ : ℝ) • xSum = -((β : ℝ) • rhoStar) := by
    have h0 := hstat.2.2
    rw [← eq_neg_iff_add_eq_zero] at h0
    exact h0
  have hdiff : ((β * η : ℝ≥0) : ℝ)⁻¹ •
      ((γStar b - (η : ℝ) • mlCostGrad S σ SigmaHat (γStar b) -
        ((τ : ℝ) * (η : ℝ)) • xSum) - γStar b) = rhoStar := by
    have h1 : (γStar b - (η : ℝ) • mlCostGrad S σ SigmaHat (γStar b) -
        ((τ : ℝ) * (η : ℝ)) • xSum) - γStar b =
        -((η : ℝ) • (mlCostGrad S σ SigmaHat (γStar b) + (τ : ℝ) • xSum)) := by
      rw [mul_comm (τ : ℝ) (η : ℝ), ← smul_smul, smul_add]
      abel
    simp only [h1, hgrad_eq, smul_neg, neg_neg, NNReal.coe_mul, smul_smul]
    have hcoeff : ((β : ℝ) * (η : ℝ))⁻¹ * ((η : ℝ) * (β : ℝ)) = (1 : ℝ) := by
      field_simp [hβ_ne, hη_ne]
    rw [hcoeff, one_smul]
  rw [hdiff]
  exact hstat.2.1

/-- Incremental weighted subgradient update `\eqref{full}` (`Final.tex:185`): when only the
selected neighbor `l ∈ neighbors b` updates `x l` to `xNew`, the weighted sum updates by
`c l b • (xNew - x l)`. -/
theorem weighted_subgrad_update {ιB E : Type*} [DecidableEq ιB] [NormedAddCommGroup E]
    [Module ℝ E] (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (b l : ιB)
    (hl : l ∈ neighbors b) (x : ιB → E) (xNew : E) :
    (∑ k ∈ neighbors b, c k b • Function.update x l xNew k) =
      (∑ k ∈ neighbors b, c k b • x k) + c l b • (xNew - x l) := by
  rw [← Finset.add_sum_erase (neighbors b) _ hl,
    ← Finset.add_sum_erase (neighbors b) (fun k ↦ c k b • x k) hl, Function.update_self]
  have hrest : ∑ k ∈ (neighbors b).erase l, c k b • Function.update x l xNew k =
      ∑ k ∈ (neighbors b).erase l, c k b • x k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest, smul_sub]
  abel

end DefinitionsAndTrueFixedPoints

section OneDimReductionAndAppendixARefutations

private noncomputable def fin1Vec (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ a)

@[simp]
private theorem fin1Vec_apply (a : ℝ) (i : Fin 1) : fin1Vec a i = a := by rfl

private theorem fin1Vec_inj {a b : ℝ} : fin1Vec a = fin1Vec b ↔ a = b :=
  ⟨fun h ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h, fun h ↦ by subst h; rfl⟩

private theorem fin1Vec_add (a b : ℝ) : fin1Vec a + fin1Vec b = fin1Vec (a + b) := by
  ext i; simp

private theorem fin1Vec_sub (a b : ℝ) : fin1Vec a - fin1Vec b = fin1Vec (a - b) := by
  ext i; simp

private theorem fin1Vec_smul (r a : ℝ) : r • fin1Vec a = fin1Vec (r * a) := by
  ext i; simp

private theorem norm_sq_fin1Vec (a : ℝ) : ‖fin1Vec a‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private theorem inner_fin1Vec (a b : ℝ) : ⟪fin1Vec a, fin1Vec b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

private theorem modelCov_fin1 (x : ℝ) :
    modelCov (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 (fin1Vec x) =
      (((1 + x : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  ext i j
  fin_cases i; fin_cases j
  simp [modelCov_def]
  ring

private theorem inv_ofReal_smul_one_fin1 {a : ℝ} (ha : a ≠ 0) :
    (((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹) =
      (((a⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ ha, Complex.ofReal_one, one_smul]

private theorem sampleCov_smul_one_fin1 (c : ℝ) :
    sampleCov ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  ext i j
  fin_cases i; fin_cases j
  rw [sampleCov_eq_inv_card_mul]
  simp [Matrix.conjTranspose_smul, Complex.real_smul]
  ring

private theorem mlCost_fin1 {c x : ℝ} (hx : 0 ≤ x) :
    mlCost (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
        (sampleCov ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) (fin1Vec x) =
      Real.log (1 + x) + c ^ 2 / (1 + x) := by
  have hx1 : (1 + x : ℝ) ≠ 0 := by linarith
  rw [mlCost_def, modelCov_fin1, sampleCov_smul_one_fin1, inv_ofReal_smul_one_fin1 hx1]
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, pow_one,
    Complex.ofReal_re, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
    Nat.cast_one, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← div_eq_mul_inv]

private theorem mlCostGrad_fin1 {c x : ℝ} (hx : 0 ≤ x) :
    mlCostGrad (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
        (sampleCov ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) (fin1Vec x) =
      fin1Vec (1 / (1 + x) - c ^ 2 / (1 + x) ^ 2) := by
  have hx1 : (1 + x : ℝ) ≠ 0 := by linarith
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [mlCostGrad_apply, fin1Vec_apply, modelCov_fin1, sampleCov_smul_one_fin1,
    inv_ofReal_smul_one_fin1 hx1]
  have hs : (fun l : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) l (0 : Fin 1)) =
      fun _ ↦ (1 : ℂ) := by
    ext l
    obtain rfl : l = 0 := Subsingleton.elim l 0
    exact Matrix.one_apply_eq 0
  rw [hs]
  simp only [Matrix.mul_smul, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.star_apply, star_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [one_div, div_eq_mul_inv, ← inv_pow]
  ring

/-- Non-convexity of the local ML objective $f(\boldsymbol{\gamma}_b)$ on $\mathbb{R}_+^N$:
Appendix A (`Final.tex:620`) assumes Euclidean convexity of $f$, which fails even for $L=N=M=1$. -/
theorem mlCost_not_convexOn :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ);
    ¬ ConvexOn ℝ {γ : EuclideanSpace ℝ (Fin 1) | ∀ n, 0 ≤ γ n}
        (mlCost S 1 (sampleCov Y)) := by
  intro S Y hconv
  have h1 : fin1Vec 1 ∈ {γ : EuclideanSpace ℝ (Fin 1) | ∀ n, 0 ≤ γ n} := fun _ ↦ zero_le_one
  have h7 : fin1Vec 7 ∈ {γ : EuclideanSpace ℝ (Fin 1) | ∀ n, 0 ≤ γ n} := fun _ ↦ by norm_num
  have hineq := hconv.2 h1 h7 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • fin1Vec 1 + (1 / 2 : ℝ) • fin1Vec 7 = fin1Vec 4 := by
    rw [fin1Vec_smul, fin1Vec_smul, fin1Vec_add, fin1Vec_inj]
    norm_num
  rw [hmid] at hineq
  have hf1' : mlCost S 1 (sampleCov Y) (fin1Vec 1) = Real.log 2 + 1 / 8 := by
    rw [mlCost_fin1 (c := 1 / 2) (x := 1) (by norm_num)]; norm_num
  have hf7' : mlCost S 1 (sampleCov Y) (fin1Vec 7) = Real.log 8 + 1 / 32 := by
    rw [mlCost_fin1 (c := 1 / 2) (x := 7) (by norm_num)]; norm_num
  have hf4' : mlCost S 1 (sampleCov Y) (fin1Vec 4) = Real.log 5 + 1 / 20 := by
    rw [mlCost_fin1 (c := 1 / 2) (x := 4) (by norm_num)]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog54 : 1 / 5 < Real.log (5 / 4) := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)
    have hneg : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  rw [Real.log_div (by norm_num) (by norm_num), hlog4] at hlog54
  simp only [smul_eq_mul] at hineq
  rw [hf1', hf7', hf4', hlog8] at hineq
  linarith

/-- Refutation of Appendix A inequality `(54)` (, `Final.tex:621-623`) on the
genuine non-convex `mlCost` function with exact smoothness `L_f = 1/2` (and for all `L_f ≥ 0`). -/
theorem pro1_refuted :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let gradf := mlCostGrad S 1 (sampleCov Y)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let y : EuclideanSpace ℝ (Fin 1) := 0;
    ((1 / 2 : ℝ) * ⟪gradf x - gradf y, x - y⟫_ℝ < ‖gradf x - gradf y‖ ^ 2) ∧
      (∀ L_f : ℝ, 0 ≤ L_f → L_f * ⟪gradf x - gradf y, x - y⟫_ℝ < ‖gradf x - gradf y‖ ^ 2) := by
  intro S Y gradf x y
  have hx1 : x = fin1Vec 1 := by rfl
  have hy0 : y = fin1Vec 0 := by ext i; fin_cases i; rfl
  have hgx : gradf x = fin1Vec (7 / 16) := by
    change mlCostGrad S 1 (sampleCov Y) x = fin1Vec (7 / 16)
    rw [hx1, mlCostGrad_fin1 (c := 1 / 2) (x := 1) (by norm_num)]
    congr 1; norm_num
  have hgy : gradf y = fin1Vec (3 / 4) := by
    change mlCostGrad S 1 (sampleCov Y) y = fin1Vec (3 / 4)
    rw [hy0, mlCostGrad_fin1 (c := 1 / 2) (x := 0) (by norm_num)]
    congr 1; norm_num
  rw [hgx, hgy, hx1, hy0, fin1Vec_sub, fin1Vec_sub, norm_sq_fin1Vec, inner_fin1Vec]
  refine ⟨by norm_num, fun L_f hL ↦ ?_⟩
  nlinarith

/-- Refutation of Appendix A inequality `(55)` (, `Final.tex:625-627`) for the
paper's own Bregman divergence `paperBregmanDiv`. -/
theorem pro2_refuted :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let f := mlCost S 1 (sampleCov Y)
    let gradf := mlCostGrad S 1 (sampleCov Y)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let y : EuclideanSpace ℝ (Fin 1) := 0;
    ⟪gradf x - gradf y, x - y⟫_ℝ < paperBregmanDiv f gradf x y := by
  intro S Y f gradf x y
  have hx1 : x = fin1Vec 1 := by rfl
  have hy0 : y = fin1Vec 0 := by ext i; fin_cases i; rfl
  have hgx : gradf x = fin1Vec (7 / 16) := by
    change mlCostGrad S 1 (sampleCov Y) x = fin1Vec (7 / 16)
    rw [hx1, mlCostGrad_fin1 (c := 1 / 2) (x := 1) (by norm_num)]
    congr 1; norm_num
  have hgy : gradf y = fin1Vec (3 / 4) := by
    change mlCostGrad S 1 (sampleCov Y) y = fin1Vec (3 / 4)
    rw [hy0, mlCostGrad_fin1 (c := 1 / 2) (x := 0) (by norm_num)]
    congr 1; norm_num
  have hfx : f x = Real.log 2 + 1 / 8 := by
    change mlCost S 1 (sampleCov Y) x = _
    rw [hx1, mlCost_fin1 (c := 1 / 2) (x := 1) (by norm_num)]; norm_num
  have hfy : f y = 1 / 4 := by
    change mlCost S 1 (sampleCov Y) y = _
    rw [hy0, mlCost_fin1 (c := 1 / 2) (x := 0) (by norm_num)]; simp; norm_num
  rw [paperBregmanDiv_apply, hfx, hfy, hgx, hgy, hx1, hy0, fin1Vec_sub, fin1Vec_sub,
    inner_fin1Vec, inner_fin1Vec]
  have hlog2 : (9 / 16 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  linarith

end OneDimReductionAndAppendixARefutations

section NonVacuityAndCase2Refutations

private theorem lipschitz_fin1_half :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ);
    LipschitzOnWith ⟨1 / 2, by norm_num⟩ (mlCostGrad S 1 (sampleCov Y))
      {u : EuclideanSpace ℝ (Fin 1) | ∀ n, 0 ≤ u n} := by
  intro S Y
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  have hu0 : 0 ≤ u 0 := hu 0
  have hv0 : 0 ≤ v 0 := hv 0
  have hu_eq : u = fin1Vec (u 0) := by ext i; fin_cases i; rfl
  have hv_eq : v = fin1Vec (v 0) := by ext i; fin_cases i; rfl
  rw [hu_eq, hv_eq, mlCostGrad_fin1 (c := 1 / 2) hu0, mlCostGrad_fin1 (c := 1 / 2) hv0,
    dist_eq_norm, dist_eq_norm, fin1Vec_sub, fin1Vec_sub]
  have hnorm : ∀ r : ℝ, ‖fin1Vec r‖ = |r| := fun r ↦ by
    have hsq : ‖fin1Vec r‖ ^ 2 = |r| ^ 2 := by rw [norm_sq_fin1Vec, sq_abs]
    nlinarith [norm_nonneg (fin1Vec r), abs_nonneg r]
  rw [hnorm, hnorm]
  let a : ℝ := (1 + u 0)⁻¹
  let b : ℝ := (1 + v 0)⁻¹
  have ha0 : 0 < a := inv_pos.mpr (by linarith)
  have hb0 : 0 < b := inv_pos.mpr (by linarith)
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdiff : (1 / (1 + u 0) - (1 / 2) ^ 2 / (1 + u 0) ^ 2) -
      (1 / (1 + v 0) - (1 / 2) ^ 2 / (1 + v 0) ^ 2) =
      (v 0 - u 0) * (a * b * (1 - (a + b) / 4)) := by
    have h1u : 1 + u 0 ≠ 0 := by linarith
    have h1v : 1 + v 0 ≠ 0 := by linarith
    dsimp only [a, b]
    field_simp [h1u, h1v]
    ring
  rw [hdiff, abs_mul, abs_sub_comm (v 0) (u 0)]
  change |u 0 - v 0| * |a * b * (1 - (a + b) / 4)| ≤ (1 / 2 : ℝ) * |u 0 - v 0|
  have hfac_nonneg : 0 ≤ a * b * (1 - (a + b) / 4) := by
    have h1 : (a + b) / 4 ≤ 1 := by linarith
    exact mul_nonneg (mul_nonneg ha0.le hb0.le) (by linarith)
  have hfac_le : a * b * (1 - (a + b) / 4) ≤ 1 / 2 := by
    let p : ℝ := 1 - a
    let q : ℝ := 1 - b
    have hp0 : 0 ≤ p := by linarith
    have hq0 : 0 ≤ q := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hq1 : q ≤ 1 := by linarith
    have hid : 2 - 4 * (a * b * (1 - (a + b) / 4)) =
        p * (1 + p * (1 - q)) + q * (1 + q * (1 - p)) := by
      dsimp only [p, q]
      ring
    have h1q : 0 ≤ 1 - q := by linarith
    have h1p : 0 ≤ 1 - p := by linarith
    have hrhs : 0 ≤ p * (1 + p * (1 - q)) + q * (1 + q * (1 - p)) := by positivity
    linarith
  rw [abs_of_nonneg hfac_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)

private theorem globalMin_zero_fin1 (b : Fin 2) :
    let neighbors : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let neighborsExcl : Fin 2 → Finset (Fin 2) := fun k ↦ Finset.univ.erase k
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let γStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c := adaptiveCombiner neighborsExcl 1 γStar;
    (∀ l ∈ neighbors b, 0 ≤ c l b) ∧
      (∑ l ∈ neighbors b, c l b = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin 1), (∀ n, 0 ≤ u n) → u ≠ γStar b →
        localCost S 1 (sampleCov (Y b)) neighbors c 1 1 1 (Function.update γStar b (γStar b)) b <
          localCost S 1 (sampleCov (Y b)) neighbors c 1 1 1 (Function.update γStar b u) b) := by
  intro neighbors neighborsExcl S Y γStar c
  have hc_nonneg : ∀ l ∈ neighbors b, 0 ≤ c l b := fun l _ ↦
    adaptiveCombiner_nonneg neighborsExcl zero_le_one γStar l b
  have hc_sum : ∑ l ∈ neighbors b, c l b = 1 :=
    sum_adaptiveCombiner_eq_one neighborsExcl neighbors 1 γStar (Finset.mem_univ b) rfl
  refine ⟨hc_nonneg, hc_sum, fun u hu hne ↦ ?_⟩
  have hu0 : 0 < u 0 := lt_of_le_of_ne (hu 0) (fun h0 ↦ hne (by ext i; fin_cases i; exact h0.symm))
  have hu_eq : u = fin1Vec (u 0) := by ext i; fin_cases i; rfl
  have hml_u : mlCost S 1 (sampleCov (Y b)) u = Real.log (1 + u 0) + (1 / 4) / (1 + u 0) := by
    rw [hu_eq, mlCost_fin1 (c := 1 / 2) (hu 0)]
    norm_num
  have hml_0 : mlCost S 1 (sampleCov (Y b)) (γStar b) = 1 / 4 := by
    have h0eq : γStar b = fin1Vec 0 := by ext i; fin_cases i; rfl
    rw [h0eq, mlCost_fin1 (c := 1 / 2) le_rfl]
    simp; norm_num
  have hrow_u : ‖localRowVec neighbors (Function.update γStar b u) b 0‖ = u 0 := by
    have hsq : ‖localRowVec neighbors (Function.update γStar b u) b 0‖ ^ 2 = (u 0) ^ 2 := by
      rw [norm_localRowVec_sq_eq_sum]
      rw [← Finset.add_sum_erase (neighbors b) _ (Finset.mem_univ b)]
      have hrest : ∑ l ∈ (neighbors b).erase b,
          (Function.update γStar b u l 0) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
        simp [Function.update_of_ne hlb, γStar]
      rw [hrest, add_zero, Function.update_self]
    nlinarith [norm_nonneg (localRowVec neighbors (Function.update γStar b u) b 0), hu0]
  have hsp_u : sparsityPenalty neighbors 1 (Function.update γStar b u) b =
      u 0 - Real.log (1 + u 0) := by
    simp [sparsityPenalty_apply, sparsityRowPenalty_apply, hrow_u, sparsityPhi_apply]
  have hsp_0 : sparsityPenalty neighbors 1 (Function.update γStar b (γStar b)) b = 0 := by
    have hrow0 : ‖localRowVec neighbors (Function.update γStar b (γStar b)) b 0‖ = 0 := by
      have hsq : ‖localRowVec neighbors (Function.update γStar b (γStar b)) b 0‖ ^ 2 = 0 := by
        rw [norm_localRowVec_sq_eq_sum]
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlb : l = b <;> simp [hlb, γStar]
      nlinarith [norm_nonneg (localRowVec neighbors (Function.update γStar b (γStar b)) b 0)]
    rw [sparsityPenalty_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      sparsityRowPenalty_apply, hrow0, sparsityPhi_zero]
  have hsim_u : 0 ≤ similarityPenalty neighbors c (Function.update γStar b u) b :=
    similarityPenalty_nonneg neighbors c _ b hc_nonneg
  have hsim_0 : similarityPenalty neighbors c (Function.update γStar b (γStar b)) b = 0 := by
    simp only [similarityPenalty_apply, similarityAtom_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      by_cases hlb : l = b <;> simp [hlb, γStar]
  have hf_u : localCost S 1 (sampleCov (Y b)) neighbors c 1 1 1 (Function.update γStar b u) b =
      Real.log (1 + u 0) + (1 / 4) / (1 + u 0) + 1 * (u 0 - Real.log (1 + u 0)) +
        1 * similarityPenalty neighbors c (Function.update γStar b u) b := by
    rw [localCost_apply, Function.update_self, hml_u, hsp_u]
  have hf_0 : localCost S 1 (sampleCov (Y b)) neighbors c 1 1 1
      (Function.update γStar b (γStar b)) b = 1 / 4 := by
    rw [localCost_apply, Function.update_self, hml_0, hsp_0, hsim_0]
    ring
  have hdiff_frac : 1 / 4 - (1 / 4) / (1 + u 0) = u 0 / (4 * (1 + u 0)) := by
    have h1u : 1 + u 0 ≠ 0 := by linarith
    field_simp [h1u]
    ring
  have hfrac_le : u 0 / (4 * (1 + u 0)) ≤ u 0 / 4 := by
    exact div_le_div_of_nonneg_left hu0.le (by positivity) (by linarith)
  linarith

private theorem stationarity_zero_fin1 (b : Fin 2) :
    let neighbors : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let neighborsExcl : Fin 2 → Finset (Fin 2) := fun k ↦ Finset.univ.erase k
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let γStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c := adaptiveCombiner neighborsExcl 1 γStar
    let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec (-3 / 4)
    let rhoStar : EuclideanSpace ℝ (Fin 1) := 0;
    stationarityCondition S 1 (sampleCov (Y b)) neighbors c 1 1 1 γStar b xStar rhoStar := by
  intro neighbors neighborsExcl S Y γStar c xStar rhoStar
  have hc_sum : ∑ l ∈ neighbors b, c l b = 1 :=
    sum_adaptiveCombiner_eq_one neighborsExcl neighbors 1 γStar (Finset.mem_univ b) rfl
  refine ⟨?_, ?_, ?_⟩
  · intro l _
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, PiLp.inner_apply]
    simp only [similarityAtom_apply, γStar, PiLp.zero_apply, sub_zero, abs_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply,
      conj_trivial, xStar, fin1Vec_apply]
    linarith [neg_abs_le (z 0), abs_nonneg (z 0)]
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, inner_zero_right, add_zero]
    have h0 : sparsityPenalty neighbors 1 (Function.update γStar b (γStar b)) b = 0 := by
      have hrow0 : ‖localRowVec neighbors (Function.update γStar b (γStar b)) b 0‖ = 0 := by
        have hsq : ‖localRowVec neighbors (Function.update γStar b (γStar b)) b 0‖ ^ 2 = 0 := by
          rw [norm_localRowVec_sq_eq_sum]
          exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlb : l = b <;> simp [hlb, γStar]
        nlinarith [norm_nonneg (localRowVec neighbors (Function.update γStar b (γStar b)) b 0)]
      rw [sparsityPenalty_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        sparsityRowPenalty_apply, hrow0, sparsityPhi_zero]
    rw [h0]
    exact sparsityPenalty_nonneg neighbors zero_lt_one _ b
  · have hg : mlCostGrad S 1 (sampleCov (Y b)) (γStar b) = fin1Vec (3 / 4) := by
      have h0eq : γStar b = fin1Vec 0 := by ext i; fin_cases i; rfl
      rw [h0eq, mlCostGrad_fin1 (c := 1 / 2) le_rfl]
      congr 1; norm_num
    have hsum : (∑ l ∈ neighbors b, c l b • xStar l) = fin1Vec (-3 / 4) := by
      calc ∑ l ∈ neighbors b, c l b • xStar l
          = ∑ l ∈ neighbors b, c l b • fin1Vec (-3 / 4) := rfl
        _ = (∑ l ∈ neighbors b, c l b) • fin1Vec (-3 / 4) := Finset.sum_smul.symm
        _ = fin1Vec (-3 / 4) := by rw [hc_sum, one_smul]
    rw [hg, hsum, one_smul, smul_zero, add_zero, fin1Vec_add]
    ext i; fin_cases i; simp; norm_num

private lemma isStandingCooperativeGraph_univ {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    [Nontrivial ιB] :
    IsStandingCooperativeGraph (fun _ : ιB ↦ Finset.univ) (fun b : ιB ↦ Finset.univ.erase b) := by
  rw [isStandingCooperativeGraph_iff]
  refine ⟨fun b ↦ Finset.mem_univ b,
    fun _ _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩,
    fun _ ↦ rfl, fun b ↦ ?_⟩
  obtain ⟨a, hab⟩ := exists_ne b
  exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩

/-- Joint non-vacuity of all standing and local hypotheses of Section II–V on a cooperative $B = 2$
AP network with non-degenerate signal, sample covariance, adaptive combiner, genuine Bernoulli
gradient mask, global Lipschitz constant $\mathcal{L}_f = 1/2$, admissible step size $\eta_b^t$,
and strict global minimizer satisfying stationarity `\eqref{hold}`. -/
theorem standingHypotheses_nonempty :
    ∃ (ιB ιL ιN ιM : Type) (_ : Fintype ιB) (_ : DecidableEq ιB) (_ : Nontrivial ιB)
      (_ : Fintype ιL) (_ : DecidableEq ιL) (_ : Nonempty ιL)
      (_ : Fintype ιN) (_ : DecidableEq ιN) (_ : Nonempty ιN)
      (_ : Fintype ιM) (_ : DecidableEq ιM) (_ : Nonempty ιM)
      (neighbors neighborsExcl : ιB → Finset ιB)
      (S : Matrix ιL ιN ℂ) (σ : ℝ) (Y : ιB → Matrix ιL ιM ℂ)
      (θ β τ ρ ε : ℝ) (pBar : unitInterval)
      (L_f : ℝ≥0) (η : ℝ) (γStar : ιB → EuclideanSpace ℝ ιN)
      (xStar : ιB → ιB → EuclideanSpace ℝ ιN) (rhoStar : ιB → EuclideanSpace ℝ ιN),
      IsStandingCooperativeGraph neighbors neighborsExcl ∧
        S ≠ 0 ∧ (∀ n, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card ιL : ℝ)) ∧
        0 < σ ∧ (∀ b, Y b ≠ 0) ∧ (∀ b, (sampleCov (Y b)).PosSemidef) ∧
        0 < θ ∧ 0 < β ∧ 0 < τ ∧ 0 < ρ ∧ 0 < ε ∧ 0 < (pBar : ℝ) ∧ (pBar : ℝ) < 1 ∧
        0 < L_f ∧ SatisfiesStepSizeCondition (L_f : ℝ) ε η ∧
        (∀ b,
          let c := adaptiveCombiner neighborsExcl ρ γStar
          (∀ l ∈ neighbors b, 0 ≤ c l b) ∧ (∑ l ∈ neighbors b, c l b = 1) ∧
          LipschitzOnWith L_f (mlCostGrad S σ (sampleCov (Y b)))
            {u : EuclideanSpace ℝ ιN | ∀ n, 0 ≤ u n} ∧
          (∀ n, 0 ≤ γStar b n) ∧
          (∀ u : EuclideanSpace ℝ ιN, (∀ n, 0 ≤ u n) → u ≠ γStar b →
            localCost S σ (sampleCov (Y b)) neighbors c θ β τ
              (Function.update γStar b (γStar b)) b <
            localCost S σ (sampleCov (Y b)) neighbors c θ β τ
              (Function.update γStar b u) b) ∧
          stationarityCondition S σ (sampleCov (Y b)) neighbors c θ β τ γStar b
            (xStar b) (rhoStar b)) ∧
        ((ProbabilityTheory.bernoulliMeasure true false pBar).real {ω | ω = true} =
          (pBar : ℝ)) := by
  let neighbors : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let neighborsExcl : Fin 2 → Finset (Fin 2) := fun b ↦ Finset.univ.erase b
  let S : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let pBar : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let L_f : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let γStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xStar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ fin1Vec (-3 / 4)
  let rhoStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨Fin 2, Fin 1, Fin 1, Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, neighbors, neighborsExcl, S, 1, Y,
    1, 1, 1, 1, 1, pBar, L_f, (3 / 4 : ℝ), γStar, xStar, rhoStar, ?_⟩
  have hgraph : IsStandingCooperativeGraph neighbors neighborsExcl :=
    isStandingCooperativeGraph_univ
  have hS_ne : S ≠ 0 := one_ne_zero
  have hS_norm : ∀ n : Fin 1, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card (Fin 1) : ℝ) :=
    fun n ↦ by
      fin_cases n
      rw [EuclideanSpace.norm_sq_eq]
      simp [S]
  have hY_ne : ∀ b : Fin 2, Y b ≠ 0 := fun _ h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [Y] at h0
  have hstep : SatisfiesStepSizeCondition (L_f : ℝ) 1 (3 / 4 : ℝ) := by
    rw [satisfiesStepSizeCondition_iff]
    refine ⟨NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num), one_pos, ?_, ?_⟩
    · change 1 / (1 / 2 + 1) ≤ (3 / 4 : ℝ); norm_num
    · change (3 / 4 : ℝ) < min (2 / (1 / 2)) (1 / 1); norm_num
  have hp_pos : (0 : ℝ) < (pBar : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp_lt : (pBar : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hL_pos : (0 : ℝ≥0) < L_f := NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num)
  have hprob :
      (ProbabilityTheory.bernoulliMeasure true false pBar).real {ω | ω = true} = (pBar : ℝ) := by
    have hset : {ω : Bool | ω = true} = ({true} : Set Bool) := by ext ω; simp
    rw [hset]
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem pBar
      (MeasurableSet.singleton true) (Set.mem_singleton true) (by decide)
  refine ⟨hgraph, hS_ne, hS_norm, one_pos, hY_ne, fun b ↦ sampleCov_posSemidef (Y b),
    one_pos, one_pos, one_pos, one_pos, one_pos, hp_pos, hp_lt, hL_pos, hstep, fun b ↦ ?_, hprob⟩
  obtain ⟨hc_nn, hc_sum, hmin⟩ := globalMin_zero_fin1 b
  exact ⟨hc_nn, hc_sum, lipschitz_fin1_half, fun _ ↦ le_rfl, hmin, stationarity_zero_fin1 b⟩

/-- **Standard-Lean-axioms disproof of Lemma 1** (`Final.tex:375-385`, ):
on a genuine cooperative $B = 2$ network satisfying every standing and local hypothesis
(including `IsStandingCooperativeGraph`, `0 < σ`, `S ≠ 0`, `Y b ≠ 0`, adaptive combiner `c`,
exact global Lipschitz smoothness `LipschitzOnWith L_f (mlCostGrad ...) {u | ∀ n, 0 ≤ u n}`,
step-size range `\eqref{ss}`, strict global optimality and stationarity `\eqref{hold}` of
`γStar b`, `0 < pBar ≤ 1`, and genuine probability space `(Ω, μ)`), the inequality `\eqref{lem1}`
fails strictly at nonnegative `γCurr ≠ γStar b` for every constant `ϖ > 0`. -/
theorem lemma1_refuted :
    ∃ (ιB ιL ιN ιM : Type) (_ : Fintype ιB) (_ : DecidableEq ιB) (_ : Nontrivial ιB)
      (_ : Fintype ιL) (_ : DecidableEq ιL) (_ : Nonempty ιL)
      (_ : Fintype ιN) (_ : DecidableEq ιN) (_ : Nonempty ιN)
      (_ : Fintype ιM) (_ : DecidableEq ιM) (_ : Nonempty ιM)
      (neighbors neighborsExcl : ιB → Finset ιB)
      (S : Matrix ιL ιN ℂ) (σ : ℝ) (Y : ιB → Matrix ιL ιM ℂ)
      (θ β τ ρ ε : ℝ) (L_f : ℝ≥0) (η : ℝ) (γStar : ιB → EuclideanSpace ℝ ιN)
      (γCurr : EuclideanSpace ℝ ιN)
      (xStar : ιB → ιB → EuclideanSpace ℝ ιN) (rhoStar : ιB → EuclideanSpace ℝ ιN),
      IsStandingCooperativeGraph neighbors neighborsExcl ∧
        S ≠ 0 ∧ (∀ n, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card ιL : ℝ)) ∧
        0 < σ ∧ (∀ b, Y b ≠ 0) ∧ (∀ b, (sampleCov (Y b)).PosSemidef) ∧
        0 < θ ∧ 0 < β ∧ 0 < τ ∧ 0 < ρ ∧ 0 < ε ∧
        0 < L_f ∧ SatisfiesStepSizeCondition (L_f : ℝ) ε η ∧
        (∀ n, 0 ≤ γCurr n) ∧ γCurr ≠ 0 ∧
        (∀ b,
          let c := adaptiveCombiner neighborsExcl ρ γStar
          (∀ l ∈ neighbors b, 0 ≤ c l b) ∧ (∑ l ∈ neighbors b, c l b = 1) ∧
          LipschitzOnWith L_f (mlCostGrad S σ (sampleCov (Y b)))
            {u : EuclideanSpace ℝ ιN | ∀ n, 0 ≤ u n} ∧
          (∀ n, 0 ≤ γStar b n) ∧ γCurr ≠ γStar b ∧
          (∀ u : EuclideanSpace ℝ ιN, (∀ n, 0 ≤ u n) → u ≠ γStar b →
            localCost S σ (sampleCov (Y b)) neighbors c θ β τ
              (Function.update γStar b (γStar b)) b <
            localCost S σ (sampleCov (Y b)) neighbors c θ β τ
              (Function.update γStar b u) b) ∧
          stationarityCondition S σ (sampleCov (Y b)) neighbors c θ β τ γStar b
            (xStar b) (rhoStar b)) ∧
        (∀ (b : ιB) (pBar : ℝ), 0 < pBar → pBar ≤ 1 →
          ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (ϖ : ℝ), 0 < ϖ →
            (∫ _ : Ω, ‖γCurr - γStar b‖ ^ 2 ∂μ) -
              pBar * ϖ * η * paperBregmanDiv (mlCost S σ (sampleCov (Y b)))
                (mlCostGrad S σ (sampleCov (Y b))) γCurr (γStar b) <
            ∫ _ : Ω, ‖(γCurr - (pBar * η) • mlCostGrad S σ (sampleCov (Y b)) γCurr) -
              (γStar b - (pBar * η) • mlCostGrad S σ (sampleCov (Y b)) (γStar b))‖ ^ 2 ∂μ) := by
  let neighbors : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let neighborsExcl : Fin 2 → Finset (Fin 2) := fun b ↦ Finset.univ.erase b
  let S : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ ↦ ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let L_f : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let η : ℝ := 3 / 4
  let γStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let γCurr : EuclideanSpace ℝ (Fin 1) := fin1Vec 1
  let xStar : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ fin1Vec (-3 / 4)
  let rhoStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨Fin 2, Fin 1, Fin 1, Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, neighbors, neighborsExcl, S, 1, Y,
    1, 1, 1, 1, 1, L_f, η, γStar, γCurr, xStar, rhoStar, ?_⟩
  have hgraph : IsStandingCooperativeGraph neighbors neighborsExcl :=
    isStandingCooperativeGraph_univ
  have hS_ne : S ≠ 0 := one_ne_zero
  have hS_norm : ∀ n : Fin 1, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card (Fin 1) : ℝ) :=
    fun n ↦ by fin_cases n; rw [EuclideanSpace.norm_sq_eq]; simp [S]
  have hY_ne : ∀ b : Fin 2, Y b ≠ 0 := fun _ h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [Y] at h0
  have hstep : SatisfiesStepSizeCondition (L_f : ℝ) 1 η := by
    rw [satisfiesStepSizeCondition_iff]
    refine ⟨NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num), one_pos, ?_, ?_⟩
    · change 1 / (1 / 2 + 1) ≤ (3 / 4 : ℝ); norm_num
    · change (3 / 4 : ℝ) < min (2 / (1 / 2)) (1 / 1); norm_num
  have hCurr_ne0 : γCurr ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [γCurr] at h0
  refine ⟨hgraph, hS_ne, hS_norm, one_pos, hY_ne, fun b ↦ sampleCov_posSemidef (Y b),
    one_pos, one_pos, one_pos, one_pos, one_pos,
    NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num), hstep,
    fun _ ↦ zero_le_one, hCurr_ne0, fun b ↦ ?_, fun b pBar hp0 _ Ω _ μ _ ϖ hϖ ↦ ?_⟩
  · obtain ⟨hc_nn, hc_sum, hmin⟩ := globalMin_zero_fin1 b
    exact ⟨hc_nn, hc_sum, lipschitz_fin1_half, fun _ ↦ le_rfl, hCurr_ne0,
      hmin, stationarity_zero_fin1 b⟩
  · have hgx : mlCostGrad S 1 (sampleCov (Y b)) γCurr = fin1Vec (7 / 16) := by
      change mlCostGrad S 1 (sampleCov (Y b)) (fin1Vec 1) = fin1Vec (7 / 16)
      rw [mlCostGrad_fin1 (c := 1 / 2) (x := 1) (by norm_num)]
      congr 1; norm_num
    have hgy : mlCostGrad S 1 (sampleCov (Y b)) (γStar b) = fin1Vec (3 / 4) := by
      have h0eq : γStar b = fin1Vec 0 := by ext i; fin_cases i; rfl
      rw [h0eq, mlCostGrad_fin1 (c := 1 / 2) le_rfl]
      congr 1; norm_num
    have hfx : mlCost S 1 (sampleCov (Y b)) γCurr = Real.log 2 + 1 / 8 := by
      change mlCost S 1 (sampleCov (Y b)) (fin1Vec 1) = _
      rw [mlCost_fin1 (c := 1 / 2) (x := 1) (by norm_num)]; norm_num
    have hfy : mlCost S 1 (sampleCov (Y b)) (γStar b) = 1 / 4 := by
      have h0eq : γStar b = fin1Vec 0 := by ext i; fin_cases i; rfl
      rw [h0eq, mlCost_fin1 (c := 1 / 2) le_rfl]; simp; norm_num
    have hγStar_eq : γStar b = fin1Vec 0 := by ext i; fin_cases i; rfl
    have hbreg : paperBregmanDiv (mlCost S 1 (sampleCov (Y b)))
        (mlCostGrad S 1 (sampleCov (Y b))) γCurr (γStar b) = Real.log 2 - 9 / 16 := by
      rw [paperBregmanDiv_apply, hfx, hfy, hgx, hγStar_eq, fin1Vec_sub, inner_fin1Vec]
      ring
    have hbreg_pos : 0 < Real.log 2 - 9 / 16 := by
      have := Real.log_two_gt_d9
      linarith
    have hnorm1 : ‖γCurr - γStar b‖ ^ 2 = 1 := by
      rw [hγStar_eq]; change ‖fin1Vec 1 - fin1Vec 0‖ ^ 2 = 1
      rw [fin1Vec_sub, norm_sq_fin1Vec]; norm_num
    have hzeta : ‖(γCurr - (pBar * η) • mlCostGrad S 1 (sampleCov (Y b)) γCurr) -
        (γStar b - (pBar * η) • mlCostGrad S 1 (sampleCov (Y b)) (γStar b))‖ ^ 2 =
        (1 + 5 / 16 * pBar * η) ^ 2 := by
      rw [hgx, hgy, hγStar_eq]
      change ‖(fin1Vec 1 - (pBar * η) • fin1Vec (7 / 16)) -
        (fin1Vec 0 - (pBar * η) • fin1Vec (3 / 4))‖ ^ 2 = _
      rw [fin1Vec_smul, fin1Vec_smul, fin1Vec_sub, fin1Vec_sub, fin1Vec_sub, norm_sq_fin1Vec]
      ring_nf
    simp only [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul, hnorm1, hzeta]
    rw [hbreg]
    have hpos_term : 0 < pBar * ϖ * η * (Real.log 2 - 9 / 16) := by
      have hη_pos : (0 : ℝ) < η := by norm_num [η]
      exact mul_pos (mul_pos (mul_pos hp0 hϖ) hη_pos) hbreg_pos
    have hleft_gt : (1 : ℝ) < (1 + 5 / 16 * pBar * η) ^ 2 := by
      have hinc : 0 < 5 / 16 * pBar * η := by
        have hη_pos : (0 : ℝ) < η := by norm_num [η]
        positivity
      nlinarith
    linarith

private lemma abs_log_one_add_sub_log_two_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (1 + t) - Real.log 2| ≤ |t - 1| := by
  have h1t : 0 < 1 + t := by linarith
  rcases le_or_gt 1 t with hge | hlt
  · have hratio : Real.log (1 + t) - Real.log 2 = Real.log ((1 + t) / 2) :=
      (Real.log_div h1t.ne' two_ne_zero).symm
    have hnonneg : 0 ≤ Real.log ((1 + t) / 2) := Real.log_nonneg (by linarith)
    have hle : Real.log ((1 + t) / 2) ≤ (1 + t) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [hratio, abs_of_nonneg hnonneg, abs_of_nonneg (by linarith)]
    linarith
  · have hratio : Real.log 2 - Real.log (1 + t) = Real.log (2 / (1 + t)) :=
      (Real.log_div two_ne_zero h1t.ne').symm
    have hnonneg : 0 ≤ Real.log (2 / (1 + t)) := Real.log_nonneg (by rw [one_le_div h1t]; linarith)
    have hle : Real.log (2 / (1 + t)) ≤ 2 / (1 + t) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hfrac : 2 / (1 + t) - 1 ≤ 1 - t := by
      rw [div_sub_one h1t.ne', div_le_iff₀ h1t]
      nlinarith
    rw [abs_sub_comm, hratio, abs_of_nonneg hnonneg, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

private lemma norm_localRowVec_fin4_update (b : Fin 4) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖localRowVec (fun _ : Fin 4 ↦ Finset.univ)
      (Function.update (fun _ : Fin 4 ↦ fin1Vec 1) b v) b 0‖ = Real.sqrt (v 0 ^ 2 + 3) := by
  let neighbors : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
  let γStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec 1
  have hsq : ‖localRowVec neighbors (Function.update γStar b v) b 0‖ ^ 2 = v 0 ^ 2 + 3 := by
    rw [norm_localRowVec_sq_eq_sum,
      ← Finset.add_sum_erase (neighbors b) _ (Finset.mem_univ b)]
    have hrest : ∑ l ∈ (neighbors b).erase b, (Function.update γStar b v l 0) ^ 2 = 3 := by
      have hconst : ∑ l ∈ (neighbors b).erase b,
          (Function.update γStar b v l 0) ^ 2 = ∑ _l ∈ (neighbors b).erase b, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
        simp [Function.update_of_ne hlb, γStar]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b)]
      have hcard : (neighbors b).card = 4 := by simp [neighbors]
      rw [hcard]
      norm_num
    rw [hrest, Function.update_self]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sparsityPenalty_fin4_update (b : Fin 4) (v : EuclideanSpace ℝ (Fin 1)) :
    sparsityPenalty (fun _ : Fin 4 ↦ Finset.univ) 1
        (Function.update (fun _ : Fin 4 ↦ fin1Vec 1) b v) b =
      sparsityPhi 1 (Real.sqrt (v 0 ^ 2 + 3)) := by
  rw [sparsityPenalty_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    sparsityRowPenalty_apply, norm_localRowVec_fin4_update b v]

private lemma sparsityPenalty_fin4_at_one (b : Fin 4) :
    sparsityPenalty (fun _ : Fin 4 ↦ Finset.univ) 1
        (Function.update (fun _ : Fin 4 ↦ fin1Vec 1) b (fin1Vec 1)) b =
      sparsityPhi 1 2 := by
  have h4 : Real.sqrt ((1 : ℝ) ^ 2 + 3) = 2 := by
    rw [show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sparsityPenalty_fin4_update b (fin1Vec 1), fin1Vec_apply, h4]

private lemma globalMin_one_fin4 (b : Fin 4) :
    let neighbors : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
    let neighborsExcl : Fin 4 → Finset (Fin 4) := fun k ↦ Finset.univ.erase k
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ ↦ ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let γStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec 1
    let c := adaptiveCombiner neighborsExcl 1 γStar;
    (∀ l ∈ neighbors b, 0 ≤ c l b) ∧
      (∑ l ∈ neighbors b, c l b = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin 1), (∀ n, 0 ≤ u n) → u ≠ γStar b →
        localCost S 1 (sampleCov (Y b)) neighbors c 1 (3 / 2) 10
          (Function.update γStar b (γStar b)) b <
        localCost S 1 (sampleCov (Y b)) neighbors c 1 (3 / 2) 10
          (Function.update γStar b u) b) := by
  intro neighbors neighborsExcl S Y γStar c
  have hc_nonneg : ∀ l ∈ neighbors b, 0 ≤ c l b := fun l _ ↦
    adaptiveCombiner_nonneg neighborsExcl zero_le_one γStar l b
  have hc_sum : ∑ l ∈ neighbors b, c l b = 1 :=
    sum_adaptiveCombiner_eq_one neighborsExcl neighbors 1 γStar (Finset.mem_univ b) rfl
  refine ⟨hc_nonneg, hc_sum, fun u hu hne ↦ ?_⟩
  have hne0 : u 0 ≠ 1 := fun h1 ↦ hne (by ext i; fin_cases i; exact h1)
  have hu0 : 0 ≤ u 0 := hu 0
  have h1u : 0 < 1 + u 0 := by linarith
  have hu_eq : u = fin1Vec (u 0) := by ext i; fin_cases i; rfl
  have hml_u : mlCost S 1 (sampleCov (Y b)) u = Real.log (1 + u 0) + 4 / (1 + u 0) := by
    rw [hu_eq, mlCost_fin1 (c := 2) hu0]; norm_num
  have hml_1 : mlCost S 1 (sampleCov (Y b)) (γStar b) = Real.log 2 + 2 := by
    rw [mlCost_fin1 (c := 2) zero_le_one]; norm_num
  have hsp_u : sparsityPenalty neighbors 1 (Function.update γStar b u) b =
      sparsityPhi 1 (Real.sqrt ((u 0) ^ 2 + 3)) :=
    sparsityPenalty_fin4_update b u
  have hsp_1 : sparsityPenalty neighbors 1 (Function.update γStar b (γStar b)) b =
      sparsityPhi 1 2 :=
    sparsityPenalty_fin4_at_one b
  have hc_excl : ∑ l ∈ (neighbors b).erase b, c l b = 1 := by
    have hcb : c b b = 0 := by
      have hsum_excl : ∑ k ∈ neighborsExcl b,
          2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (1 * ‖γStar b - γStar k‖))⁻¹ = 1 := by
        have hne_card : (neighborsExcl b).card = 3 := by
          dsimp [neighborsExcl, neighbors]
          rw [Finset.card_erase_of_mem (Finset.mem_univ b)]
          simp
        have hterm : ∀ k ∈ neighborsExcl b,
            2 / ((neighborsExcl b).card : ℝ) *
              (1 + Real.exp (1 * ‖γStar b - γStar k‖))⁻¹ = 1 / 3 := fun k _ ↦ by
          have hzero : γStar b - γStar k = 0 := by simp [γStar]
          rw [hzero, norm_zero, mul_zero, Real.exp_zero, hne_card]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hne_card]
        norm_num
      change adaptiveCombiner neighborsExcl 1 γStar b b = 0
      rw [adaptiveCombiner_apply, ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_erase _ _ h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      linarith
    linarith [Finset.add_sum_erase (neighbors b) (fun l ↦ c l b) (Finset.mem_univ b)]
  have hsim_u : similarityPenalty neighbors c (Function.update γStar b u) b = |u 0 - 1| := by
    rw [similarityPenalty_apply, ← Finset.add_sum_erase (neighbors b) _ (Finset.mem_univ b)]
    have hself : c b b * similarityAtom (Function.update γStar b u b)
        (Function.update γStar b u b) = 0 := by
      rw [similarityAtom_self, mul_zero]
    have hrest : ∑ l ∈ (neighbors b).erase b,
        c l b * similarityAtom (Function.update γStar b u l) (Function.update γStar b u b) =
        (∑ l ∈ (neighbors b).erase b, c l b) * |u 0 - 1| := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
      simp [Function.update_of_ne hlb, Function.update_self, similarityAtom_apply, γStar]
    rw [hself, zero_add, hrest, hc_excl, one_mul]
  have hsim_1 : similarityPenalty neighbors c (Function.update γStar b (γStar b)) b = 0 := by
    simp only [similarityPenalty_apply, similarityAtom_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlb : l = b <;> simp [hlb, γStar]
  have hml_bound : |mlCost S 1 (sampleCov (Y b)) u - mlCost S 1 (sampleCov (Y b)) (γStar b)| ≤
      3 * |u 0 - 1| := by
    rw [hml_u, hml_1]
    have hlog_b := abs_log_one_add_sub_log_two_le hu0
    have hfrac_b : |4 / (1 + u 0) - 2| ≤ 2 * |u 0 - 1| := by
      have heq : 4 / (1 + u 0) - 2 = 2 * (1 - u 0) / (1 + u 0) := by
        field_simp [h1u.ne']
        ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos h1u, abs_sub_comm 1 (u 0)]
      exact div_le_self (by positivity) (by linarith)
    calc |(Real.log (1 + u 0) + 4 / (1 + u 0)) - (Real.log 2 + 2)|
        = |(Real.log (1 + u 0) - Real.log 2) + (4 / (1 + u 0) - 2)| := by congr 1; ring
      _ ≤ |Real.log (1 + u 0) - Real.log 2| + |4 / (1 + u 0) - 2| := abs_add_le _ _
      _ ≤ |u 0 - 1| + 2 * |u 0 - 1| := add_le_add hlog_b hfrac_b
      _ = 3 * |u 0 - 1| := by ring
  have hsp_bound : |sparsityPhi 1 (Real.sqrt ((u 0) ^ 2 + 3)) - sparsityPhi 1 2| ≤
      |u 0 - 1| := by
    let r : ℝ := Real.sqrt ((u 0) ^ 2 + 3)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hphi_lip : |sparsityPhi 1 r - sparsityPhi 1 2| ≤ |r - 2| := by
      rcases le_or_gt 2 r with h2r | hr2
      · have hle : 0 ≤ sparsityPhi 1 r - sparsityPhi 1 2 := by
          rcases eq_or_lt_of_le h2r with heq | hlt
          · simp [heq]
          · exact sub_nonneg.mpr ((strictMonoOn_sparsityPhi zero_lt_one)
              (by norm_num : (2 : ℝ) ∈ Set.Ici 0) hr0 hlt).le
        have hup : sparsityPhi 1 r - sparsityPhi 1 2 ≤ r - 2 := by
          have hlog : Real.log (1 + 2) ≤ Real.log (1 + r) :=
            Real.log_le_log (by norm_num) (by linarith)
          simp only [sparsityPhi_apply, one_mul, div_one]
          linarith
        rw [abs_of_nonneg hle, abs_of_nonneg (by linarith)]
        exact hup
      · have hle : 0 ≤ sparsityPhi 1 2 - sparsityPhi 1 r :=
          sub_nonneg.mpr ((strictMonoOn_sparsityPhi zero_lt_one) hr0
            (by norm_num : (2 : ℝ) ∈ Set.Ici 0) hr2).le
        have hup : sparsityPhi 1 2 - sparsityPhi 1 r ≤ 2 - r := by
          have hlog : Real.log (1 + r) ≤ Real.log (1 + 2) :=
            Real.log_le_log (by linarith) (by linarith)
          simp only [sparsityPhi_apply, one_mul, div_one]
          linarith
        rw [abs_sub_comm, abs_of_nonneg hle, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact hup
    have hr_bound : |r - 2| ≤ |u 0 - 1| := by
      have hden_pos : 0 < r + 2 := by positivity
      have hr2_eq : r ^ 2 - 4 = (u 0 - 1) * (u 0 + 1) := by
        dsimp only [r]
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hfac : r - 2 = (u 0 - 1) * (u 0 + 1) / (r + 2) := by
        have heq : (r - 2) * (r + 2) = r ^ 2 - 4 := by ring
        rw [← hr2_eq, ← heq, mul_div_cancel_right₀ _ hden_pos.ne']
      have hu_le_r : u 0 ≤ r := by
        dsimp only [r]
        have hle : (u 0) ^ 2 ≤ (u 0) ^ 2 + 3 := by linarith
        simpa [Real.sqrt_sq hu0] using Real.sqrt_le_sqrt hle
      have hratio_le : |u 0 + 1| / (r + 2) ≤ 1 := by
        rw [abs_of_nonneg (by linarith), div_le_one hden_pos]
        linarith
      rw [hfac, abs_div, abs_mul, abs_of_pos hden_pos, mul_div_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hratio_le
    exact hphi_lip.trans hr_bound
  rw [localCost_apply, localCost_apply, Function.update_self, Function.update_self,
    hsp_u, hsp_1, hsim_u, hsim_1, mul_zero, add_zero]
  have h1 : mlCost S 1 (sampleCov (Y b)) (γStar b) - mlCost S 1 (sampleCov (Y b)) u ≤
      3 * |u 0 - 1| := by
    have := neg_le_abs (mlCost S 1 (sampleCov (Y b)) u - mlCost S 1 (sampleCov (Y b)) (γStar b))
    linarith
  have h2 : (3 / 2 : ℝ) * (sparsityPhi 1 2 - sparsityPhi 1 (Real.sqrt ((u 0) ^ 2 + 3))) ≤
      (3 / 2 : ℝ) * |u 0 - 1| := by
    have := neg_le_abs (sparsityPhi 1 (Real.sqrt ((u 0) ^ 2 + 3)) - sparsityPhi 1 2)
    nlinarith
  have hpos_abs : 0 < |u 0 - 1| := abs_pos.mpr (sub_ne_zero.mpr hne0)
  linarith

private theorem stationarity_one_fin4 (b : Fin 4) :
    let neighbors : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
    let neighborsExcl : Fin 4 → Finset (Fin 4) := fun k ↦ Finset.univ.erase k
    let S : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ ↦ ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let γStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec 1
    let c := adaptiveCombiner neighborsExcl 1 γStar
    let xStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let rhoStar : EuclideanSpace ℝ (Fin 1) := fin1Vec (1 / 3);
    stationarityCondition S 1 (sampleCov (Y b)) neighbors c 1 (3 / 2) 10 γStar b xStar rhoStar := by
  intro neighbors neighborsExcl S Y γStar c xStar rhoStar
  refine ⟨?_, ?_, ?_⟩
  · intro l _
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, inner_zero_right, add_zero, similarityAtom_self]
    exact similarityAtom_nonneg _ _
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    let r : ℝ := Real.sqrt (z 0 ^ 2 + 3)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hsp_1 : sparsityPenalty neighbors 1 (Function.update γStar b (γStar b)) b =
        sparsityPhi 1 2 :=
      sparsityPenalty_fin4_at_one b
    have hsp_z : sparsityPenalty neighbors 1 (Function.update γStar b z) b =
        sparsityPhi 1 r :=
      sparsityPenalty_fin4_update b z
    have hlog_le : Real.log (1 + r) - Real.log 3 ≤ (r - 2) / 3 := by
      have hratio := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + r) / 3)
      rw [Real.log_div (by positivity) (by norm_num)] at hratio
      linarith
    have hphi_lb : sparsityPhi 1 2 + (2 / 3) * (r - 2) ≤ sparsityPhi 1 r := by
      simp only [sparsityPhi_apply, one_mul, div_one]
      norm_num
      linarith
    have hr_sq : 4 * (z 0 ^ 2 + 3) - (z 0 + 3) ^ 2 = 3 * (z 0 - 1) ^ 2 := by ring
    have hr_lb : (z 0 + 3) / 2 ≤ r := by
      have h4r : (2 * r) ^ 2 = 4 * (z 0 ^ 2 + 3) := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hnonneg : (z 0 + 3) ^ 2 ≤ (2 * r) ^ 2 := by linarith [sq_nonneg (z 0 - 1)]
      rcases le_or_gt (z 0 + 3) 0 with hneg | hpos
      · linarith
      · have hle := (sq_le_sq₀ hpos.le (by positivity)).mp hnonneg
        linarith
    have hinner : (innerₗ (EuclideanSpace ℝ (Fin 1))) (z - γStar b) rhoStar =
        (1 / 3 : ℝ) * (z 0 - 1) := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      simp [RCLike.inner_apply, rhoStar, γStar]
    rw [hsp_1, hsp_z, hinner]
    linarith
  · have hg : mlCostGrad S 1 (sampleCov (Y b)) (γStar b) = fin1Vec (-1 / 2) := by
      rw [mlCostGrad_fin1 (c := 2) zero_le_one]
      congr 1; norm_num
    have hsum : ∑ l ∈ neighbors b, c l b • xStar l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [xStar]
    rw [hg, hsum, smul_zero, add_zero, fin1Vec_smul, fin1Vec_add]
    ext i; fin_cases i; simp; norm_num

/-- **Standard-Lean-axioms disproof of Lemma 2** (`Final.tex:394-402`, ):
on a genuine cooperative $B = 4$ network satisfying every standing and local hypothesis
(including `IsStandingCooperativeGraph`, `0 < σ`, `S ≠ 0`, `Y b ≠ 0`, adaptive combiner `c`,
strictly positive global minimizer `γStar b` satisfying `\eqref{hold}`, `x_b^* ∈ ∂Ψ(γ_b^*)`, and
genuine Bernoulli gradient mask `(Bool, ProbabilityTheory.bernoulliMeasure true false pBar)` for
any `pBar ∈ (0, 1)`), for every `η > 0` the claimed fixed-point identity `\eqref{lem2}` fails
on the positive-probability zero-gradient event `{ω | mask ω = false}` (measure `1 - pBar > 0`),
and the expected squared discrepancy over the Bernoulli gradient mask is strictly positive. -/
theorem lemma2_refuted :
    ∃ (ιB ιL ιN ιM : Type) (_ : Fintype ιB) (_ : DecidableEq ιB) (_ : Nontrivial ιB)
      (_ : Fintype ιL) (_ : DecidableEq ιL) (_ : Nonempty ιL)
      (_ : Fintype ιN) (_ : DecidableEq ιN) (_ : Nonempty ιN)
      (_ : Fintype ιM) (_ : DecidableEq ιM) (_ : Nonempty ιM)
      (neighbors neighborsExcl : ιB → Finset ιB)
      (S : Matrix ιL ιN ℂ) (σ : ℝ) (Y : ιB → Matrix ιL ιM ℂ)
      (θ : ℝ) (β τ : ℝ≥0) (ρ : ℝ) (γStar : ιB → EuclideanSpace ℝ ιN)
      (xStar : ιB → ιB → EuclideanSpace ℝ ιN) (rhoStar : ιB → EuclideanSpace ℝ ιN),
      IsStandingCooperativeGraph neighbors neighborsExcl ∧
        S ≠ 0 ∧ (∀ n, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card ιL : ℝ)) ∧
        0 < σ ∧ (∀ b, Y b ≠ 0) ∧ (∀ b, (sampleCov (Y b)).PosSemidef) ∧
        0 < θ ∧ 0 < β ∧ 0 < τ ∧ 0 < ρ ∧
        (∀ b,
          let c := adaptiveCombiner neighborsExcl ρ γStar
          let xSum : EuclideanSpace ℝ ιN := ∑ l ∈ neighbors b, c l b • xStar b l
          (∀ l ∈ neighbors b, 0 ≤ c l b) ∧ (∑ l ∈ neighbors b, c l b = 1) ∧
          (∀ n, 0 < γStar b n) ∧
          (∀ u : EuclideanSpace ℝ ιN, (∀ n, 0 ≤ u n) → u ≠ γStar b →
            localCost S σ (sampleCov (Y b)) neighbors c θ (β : ℝ) (τ : ℝ)
              (Function.update γStar b (γStar b)) b <
            localCost S σ (sampleCov (Y b)) neighbors c θ (β : ℝ) (τ : ℝ)
              (Function.update γStar b u) b) ∧
          stationarityCondition S σ (sampleCov (Y b)) neighbors c θ (β : ℝ) (τ : ℝ) γStar b
            (xStar b) (rhoStar b) ∧
          xSum ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ιN))
            (fun u ↦ (similarityPenalty neighbors c (Function.update γStar b u) b : EReal))
            (γStar b)) ∧
        (∀ (b : ιB) (pBar : unitInterval), 0 < (pBar : ℝ) → (pBar : ℝ) < 1 →
          let μ := ProbabilityTheory.bernoulliMeasure true false pBar
          let mask : Bool → Bool := id
          let c := adaptiveCombiner neighborsExcl ρ γStar
          let xSum : EuclideanSpace ℝ ιN := ∑ l ∈ neighbors b, c l b • xStar b l
          μ.real {ω | mask ω = true} = (pBar : ℝ) ∧
            0 < μ.real {ω | mask ω = false} ∧
            ∀ (η : ℝ≥0), 0 < η →
              (∀ ω, mask ω = false →
                γStar b ≠ VariationalAnalysis.proximalOp
                  (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal))
                  (β * η)
                  (γStar b - (η : ℝ) • stochasticGrad mask
                    (mlCostGrad S σ (sampleCov (Y b)) (γStar b)) ω -
                    ((τ : ℝ) * (η : ℝ)) • xSum)) ∧
              (0 < ∫ ω, ‖γStar b - VariationalAnalysis.proximalOp
                (fun u ↦ (sparsityPenalty neighbors θ (Function.update γStar b u) b : EReal))
                (β * η)
                (γStar b - (η : ℝ) • stochasticGrad mask
                  (mlCostGrad S σ (sampleCov (Y b)) (γStar b)) ω -
                  ((τ : ℝ) * (η : ℝ)) • xSum)‖ ^ 2 ∂μ)) := by
  let neighbors : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
  let neighborsExcl : Fin 4 → Finset (Fin 4) := fun b ↦ Finset.univ.erase b
  let S : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Y : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ ↦ ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let β : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  let τ : ℝ≥0 := ⟨10, by norm_num⟩
  let γStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec 1
  let xStar : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let rhoStar : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ fin1Vec (1 / 3)
  refine ⟨Fin 4, Fin 1, Fin 1, Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, neighbors, neighborsExcl, S, 1, Y,
    1, β, τ, 1, γStar, xStar, rhoStar, ?_⟩
  have hgraph : IsStandingCooperativeGraph neighbors neighborsExcl :=
    isStandingCooperativeGraph_univ
  have hS_ne : S ≠ 0 := one_ne_zero
  have hS_norm : ∀ n : Fin 1, ‖WithLp.toLp 2 (fun l ↦ S l n)‖ ^ 2 = (Fintype.card (Fin 1) : ℝ) :=
    fun n ↦ by fin_cases n; rw [EuclideanSpace.norm_sq_eq]; simp [S]
  have hY_ne : ∀ b : Fin 4, Y b ≠ 0 := fun _ h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [Y] at h0
  have hβ_pos : (0 : ℝ≥0) < β := NNReal.coe_pos.mp (by change (0 : ℝ) < 3 / 2; norm_num)
  have hτ_pos : (0 : ℝ≥0) < τ := NNReal.coe_pos.mp (by change (0 : ℝ) < 10; norm_num)
  refine ⟨hgraph, hS_ne, hS_norm, one_pos, hY_ne, fun b ↦ sampleCov_posSemidef (Y b),
    one_pos, hβ_pos, hτ_pos, one_pos, fun b ↦ ?_, fun b pBar hp0 hp1 ↦ ?_⟩
  · obtain ⟨hc_nn, hc_sum, hmin⟩ := globalMin_one_fin4 b
    have hxSum0 : (∑ l ∈ neighbors b,
        adaptiveCombiner neighborsExcl 1 γStar l b • xStar b l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [xStar]
    have hxSum_mem : (∑ l ∈ neighbors b,
        adaptiveCombiner neighborsExcl 1 γStar l b • xStar b l) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun u ↦ (similarityPenalty neighbors
            (adaptiveCombiner neighborsExcl 1 γStar)
            (Function.update γStar b u) b : EReal)) (γStar b) := by
      rw [hxSum0, TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, inner_zero_right, add_zero]
      have hsim_at : similarityPenalty neighbors
          (adaptiveCombiner neighborsExcl 1 γStar)
          (Function.update γStar b (γStar b)) b = 0 := by
        simp only [similarityPenalty_apply, similarityAtom_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by by_cases hlb : l = b <;> simp [hlb, γStar]
      rw [hsim_at]
      exact similarityPenalty_nonneg neighbors _ _ b hc_nn
    exact ⟨hc_nn, hc_sum, fun _ ↦ zero_lt_one, hmin, stationarity_one_fin4 b, hxSum_mem⟩
  · let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pBar
    let mask : Bool → Bool := id
    let c := adaptiveCombiner neighborsExcl 1 γStar
    let xSum : EuclideanSpace ℝ (Fin 1) := ∑ l ∈ neighbors b, c l b • xStar b l
    have hxSum0 : xSum = 0 := Finset.sum_eq_zero fun l _ ↦ by simp [xStar]
    have htrue : μ.real {ω | mask ω = true} = (pBar : ℝ) := by
      have hs : {ω : Bool | mask ω = true} = ({true} : Set Bool) := by ext ω; simp [mask]
      rw [hs]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem pBar
        (MeasurableSet.singleton true) (Set.mem_singleton true) (by decide)
    have hfalse_val : μ.real {ω | mask ω = false} = 1 - (pBar : ℝ) := by
      have hs : {ω : Bool | mask ω = false} = ({false} : Set Bool) := by ext ω; simp [mask]
      rw [hs]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem pBar
        (MeasurableSet.singleton false) (by decide) (Set.mem_singleton false)
    have hfalse_pos : 0 < μ.real {ω | mask ω = false} := by linarith
    refine ⟨htrue, hfalse_pos, fun η hη ↦ ?_⟩
    have hfalse_ne : γStar b ≠ VariationalAnalysis.proximalOp
        (fun u ↦ (sparsityPenalty neighbors 1 (Function.update γStar b u) b : EReal)) (β * η)
        (γStar b) := by
      intro heq
      have hg_prop : VariationalAnalysis.IsProperPotential
          (fun u ↦ (sparsityPenalty neighbors 1 (Function.update γStar b u) b : EReal)) :=
        ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      have hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ |
          (sparsityPenalty neighbors 1 (Function.update γStar b q.1) b : EReal) ≤ q.2} := by
        convert (convexOn_sparsityPenalty_update neighbors zero_lt_one γStar b).convex_epigraph
          using 1
        ext ⟨u, r⟩
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
      have hg_lsc : LowerSemicontinuous
          (fun u ↦ (sparsityPenalty neighbors 1 (Function.update γStar b u) b : EReal)) :=
        (continuous_coe_real_ereal.comp
          (continuous_sparsityPenalty_update neighbors zero_lt_one γStar b)).lowerSemicontinuous
      have hmem := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
        hg_prop hg_conv hg_lsc (mul_pos hβ_pos hη)).mp heq
      rw [sub_self, smul_zero, TauCeti.mem_subdifferential_coe_iff] at hmem
      have h0 := hmem 0
      rw [innerₗ_apply_apply, inner_zero_right, add_zero] at h0
      have hsp_1 : sparsityPenalty neighbors 1 (Function.update γStar b (γStar b)) b =
          sparsityPhi 1 2 :=
        sparsityPenalty_fin4_at_one b
      have hsp_0 : sparsityPenalty neighbors 1 (Function.update γStar b 0) b =
          sparsityPhi 1 (Real.sqrt 3) := by
        rw [sparsityPenalty_fin4_update b 0, PiLp.zero_apply]
        norm_num
      rw [hsp_1, hsp_0] at h0
      have hlt : Real.sqrt 3 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hstrict := (strictMonoOn_sparsityPhi zero_lt_one)
        (Real.sqrt_nonneg 3) (by norm_num : (2 : ℝ) ∈ Set.Ici 0) hlt
      linarith
    have hpoint : ∀ ω, mask ω = false →
        γStar b ≠ VariationalAnalysis.proximalOp
          (fun u ↦ (sparsityPenalty neighbors 1 (Function.update γStar b u) b : EReal)) (β * η)
          (γStar b - (η : ℝ) • stochasticGrad mask
            (mlCostGrad S 1 (sampleCov (Y b)) (γStar b)) ω -
            ((τ : ℝ) * (η : ℝ)) • xSum) := fun ω hω ↦ by
      simpa [stochasticGrad_apply, hω, hxSum0] using hfalse_ne
    refine ⟨hpoint, ?_⟩
    let F : Bool → ℝ := fun ω ↦ ‖γStar b - VariationalAnalysis.proximalOp
      (fun u ↦ (sparsityPenalty neighbors 1 (Function.update γStar b u) b : EReal)) (β * η)
      (γStar b - (η : ℝ) • stochasticGrad mask
        (mlCostGrad S 1 (sampleCov (Y b)) (γStar b)) ω -
        ((τ : ℝ) * (η : ℝ)) • xSum)‖ ^ 2
    rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hF_true_nn : 0 ≤ F true := sq_nonneg _
    have hF_false_pos : 0 < F false := by
      have hne := hpoint false rfl
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hμ_true_nn : 0 ≤ μ.real {true} := ENNReal.toReal_nonneg
    have hμ_false_pos : 0 < μ.real {false} := by
      have hs : ({false} : Set Bool) = {ω | mask ω = false} := by ext ω; simp [mask]
      rwa [hs]
    change 0 < μ.real {true} * F true + μ.real {false} * F false
    exact add_pos_of_nonneg_of_pos (mul_nonneg hμ_true_nn hF_true_nn)
      (mul_pos hμ_false_pos hF_false_pos)

end NonVacuityAndCase2Refutations

end Papers.arxiv_2011_10197

end
