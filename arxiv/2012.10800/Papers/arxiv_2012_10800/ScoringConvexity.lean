module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Richardson, Joseph Y Halpern,
   "Probabilistic Dependency Graphs", arXiv:2012.10800 (v1), https://arxiv.org/abs/2012.10800v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10800.IncompatibilityProps
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Convex.StdSimplex
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Dependency Graphs: Strict Convexity of Score and Proposition 3.2

This module establishes convexity and strict convexity of the PDG scoring functional
$[\![\mathcal{M}]\!]_\gamma$ for $0 < \gamma \le \min_L \beta_L / \alpha_L$, sequential
compactness of the probability simplex under `TendstoPMF`, continuity of information deficiency and
lower semicontinuity of incompatibility and score, existence of optimal distributions, and
Proposition 3.2 proving uniqueness of $[\![\mathcal{M}]\!]_\gamma^*$ under standard Lean axioms,
following Oliver Richardson and Joseph Y. Halpern, *Probabilistic Dependency Graphs*
(`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.NonnegPDG.score_mix_le`,
  `Papers.arxiv_2012_10800.NonnegPDG.score_mix_lt`,
  `Papers.arxiv_2012_10800.PDG.score_mix_lt`: convexity and strict convexity of the scoring
  functional in $\mu$ when $0 < \gamma \le \min_L \beta_L / \alpha_L$.
- `Papers.arxiv_2012_10800.isCompact_range_toProbDist`,
  `Papers.arxiv_2012_10800.isCompact_univ_pmf`,
  `Papers.arxiv_2012_10800.exists_tendstoPMF_subseq`: compactness and sequential compactness of
  finite-domain `PMF` spaces.
- `Papers.arxiv_2012_10800.tendsto_worldEntropy_of_tendstoPMF`,
  `Papers.arxiv_2012_10800.tendsto_edgeCondEntropy_of_tendstoPMF`,
  `Papers.arxiv_2012_10800.tendsto_infoDeficiency_of_tendstoPMF`,
  `Papers.arxiv_2012_10800.le_of_tendstoPMF_edgeIncompatibility`,
  `Papers.arxiv_2012_10800.le_of_tendstoPMF_incompatibility`,
  `Papers.arxiv_2012_10800.le_of_tendstoPMF_score`: continuity of information deficiency and
  sequential lower semicontinuity of incompatibility and score along `TendstoPMF`.
- `Papers.arxiv_2012_10800.NonnegPDG.exists_mem_optimalDists`,
  `Papers.arxiv_2012_10800.PDG.exists_mem_optimalDists`,
  `Papers.arxiv_2012_10800.NonnegPDG.subsingleton_optimalDists`,
  `Papers.arxiv_2012_10800.PDG.subsingleton_optimalDists`,
  `Papers.arxiv_2012_10800.PDG.existsUnique_mem_optimalDists`,
  `Papers.arxiv_2012_10800.PDG.optimalDists_eq_singleton`,
  `Papers.arxiv_2012_10800.PDG.optimalDists_eq_singleton_of_alpha_eq_one`,
  `Papers.arxiv_2012_10800.PDG.optimalDists_eq_singleton_of_cpd_ne_zero`: existence and
  Proposition 3.2 uniqueness of optimal distributions in $[\![\mathcal{M}]\!]_\gamma^*$.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Proposition 3.2 (, lines 1074–1077, 1754–1802):
  `NonnegPDG.score_mix_lt`, `PDG.score_mix_lt`, `PDG.exists_mem_optimalDists`,
  `PDG.subsingleton_optimalDists`, `PDG.existsUnique_mem_optimalDists`,
  `PDG.optimalDists_eq_singleton`, `PDG.optimalDists_eq_singleton_of_alpha_eq_one`,
  `PDG.optimalDists_eq_singleton_of_cpd_ne_zero`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

section StrictConvexityAndOptimality

private def residualNonnegPDG {N E : Type*} {val : N → Type*} (M : NonnegPDG N E val) (γ : ℝ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) : NonnegPDG N E val where
  toUnweightedPDG := M.toUnweightedPDG
  alpha := fun _ ↦ 0
  beta := fun e ↦ M.beta e - M.alpha e * γ
  alpha_nonneg := fun _ ↦ le_rfl
  beta_nonneg := fun e ↦ sub_nonneg.2 (hαγ e)

private lemma residualNonnegPDG_incompatibility_le {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) {γ : ℝ} (hγ : 0 ≤ γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) (μ : PMF (World val)) :
    (residualNonnegPDG M γ hαγ).incompatibility μ ≤ M.incompatibility μ := by
  rw [NonnegPDG.incompatibility_def, NonnegPDG.incompatibility_def,
    EReal.coe_ennreal_le_coe_ennreal_iff, NonnegPDG.incompatibilityENNReal_def,
    NonnegPDG.incompatibilityENNReal_def]
  refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_left ?_ _
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (mul_nonneg (M.alpha_nonneg e) hγ))

private lemma residual_incompatibility_ne_top {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) {γ : ℝ} (hγ : 0 ≤ γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) {μ : PMF (World val)}
    (hfin : M.incompatibility μ ≠ ⊤) :
    (residualNonnegPDG M γ hαγ).incompatibility μ ≠ ⊤ := fun htop ↦ hfin <| by
  have hle := residualNonnegPDG_incompatibility_le M hγ hαγ μ
  rw [htop, top_le_iff] at hle; exact hle

private lemma incompatibility_mix_ne_top {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) {a b : ℝ≥0} (hab : a + b = 1)
    {μ₁ μ₂ : PMF (World val)} (hfin₁ : M.incompatibility μ₁ ≠ ⊤)
    (hfin₂ : M.incompatibility μ₂ ≠ ⊤) :
    M.incompatibility (μ₁.mix hab μ₂) ≠ ⊤ := by
  intro htop
  have hcvx := M.incompatibility_mix_le hab μ₁ μ₂
  rw [htop, top_le_iff] at hcvx
  exact EReal.add_ne_top
    ((EReal.mul_ne_top _ _).2
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (M.incompatibility_ne_bot μ₁),
        Or.inl (EReal.coe_ne_top _), Or.inr hfin₁⟩)
    ((EReal.mul_ne_top _ _).2
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (M.incompatibility_ne_bot μ₂),
        Or.inl (EReal.coe_ne_top _), Or.inr hfin₂⟩)
    hcvx

private lemma toReal_score_eq_residual_sub_entropy {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) {γ : ℝ} (hγ : 0 ≤ γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) {μ : PMF (World val)}
    (hfin : M.incompatibility μ ≠ ⊤) :
    (M.score γ μ).toReal =
      ((residualNonnegPDG M γ hαγ).incompatibility μ).toReal +
        γ * (∑ w : World val, (μ w).toReal *
          ∑ e : E, M.alpha e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)) -
        γ * pmfShannonEntropyReal μ := by
  let M' := residualNonnegPDG M γ hαγ
  have h1 := M.toReal_score_eq_expectation_breakdown γ hfin
  have h2 := M'.toReal_score_eq_expectation_breakdown 0
    (residual_incompatibility_ne_top M hγ hαγ hfin)
  rw [M'.score_zero] at h2
  simp only [zero_mul, sub_zero] at h2
  have h2' : (M'.incompatibility μ).toReal = ∑ w : World val, (μ w).toReal *
      ∑ e : E, ((M.beta e - M.alpha e * γ) *
        (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
        if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
          (0 * 0 - (M.beta e - M.alpha e * γ)) *
            (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
              (w (M.tgt e))).toReal)
        else 0) := h2
  rw [h1, h2', pmfShannonEntropyReal_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Real.negMulLog]
  have hsum : (∑ e : E, (μ w).toReal * (M.beta e *
      (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
      if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
        (M.alpha e * γ - M.beta e) *
          (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
            (w (M.tgt e))).toReal)
      else 0)) =
    (∑ e : E, (μ w).toReal * ((M.beta e - M.alpha e * γ) *
      (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
      if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
        (0 * 0 - (M.beta e - M.alpha e * γ)) *
          (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
            (w (M.tgt e))).toReal)
      else 0)) +
    (∑ e : E, γ * ((μ w).toReal * (M.alpha e *
      (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]; ring

private lemma ereal_nnreal_mul_ne_bot {c : ℝ≥0} {x : EReal} (hx : x ≠ ⊥) :
    ((c : ℝ) : EReal) * x ≠ ⊥ := by
  intro hbot
  rcases (EReal.mul_eq_bot _ _).1 hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact EReal.coe_ne_bot _ h1
  · exact hx h2
  · exact EReal.coe_ne_top _ h1
  · exact not_lt_of_ge (EReal.coe_nonneg.2 c.coe_nonneg) h1

private lemma sum_mix_toReal_mul {Ω : Type*} [Fintype Ω] {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : PMF Ω) (g : Ω → ℝ) :
    (∑ w : Ω, (μ₁.mix hab μ₂ w).toReal * g w) =
      (a : ℝ) * (∑ w : Ω, (μ₁ w).toReal * g w) + (b : ℝ) * (∑ w : Ω, (μ₂ w).toReal * g w) := by
  have hmix (w : Ω) :
      (μ₁.mix hab μ₂ w).toReal = (a : ℝ) * (μ₁ w).toReal + (b : ℝ) * (μ₂ w).toReal := by
    rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (μ₁.apply_ne_top w)) (ENNReal.mul_ne_top ENNReal.coe_ne_top (μ₂.apply_ne_top w)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  simp_rw [hmix, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- **Convexity of `NonnegPDG.score`** for $0 \le \gamma$ and $\alpha_L \gamma \le \beta_L$. -/
theorem NonnegPDG.score_mix_le {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) {γ : ℝ} (hγ : 0 ≤ γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : PMF (World val)) :
    M.score γ (μ₁.mix hab μ₂) ≤
      ((a : ℝ) : EReal) * M.score γ μ₁ + ((b : ℝ) : EReal) * M.score γ μ₂ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by rwa [zero_add] at hab
    subst hb1; rw [show μ₁.mix hab μ₂ = μ₂ by exact PMF.ext fun w ↦ by simp [PMF.mix_apply]]
    simp [EReal.coe_zero, EReal.coe_one]
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by rwa [add_zero] at hab
    subst ha1; rw [show μ₁.mix hab μ₂ = μ₁ by exact PMF.ext fun w ↦ by simp [PMF.mix_apply]]
    simp [EReal.coe_zero, EReal.coe_one]
  by_cases hfin₁ : M.incompatibility μ₁ = ⊤
  · have ha_pos : (0 : EReal) < ((a : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha0))
    have hs₁ : M.score γ μ₁ = ⊤ := by rw [NonnegPDG.score_def, hfin₁, EReal.top_add_coe]
    rw [hs₁, EReal.mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (ereal_nnreal_mul_ne_bot (M.score_ne_bot γ μ₂))]
    exact le_top
  by_cases hfin₂ : M.incompatibility μ₂ = ⊤
  · have hb_pos : (0 : EReal) < ((b : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb0))
    have hs₂ : M.score γ μ₂ = ⊤ := by rw [NonnegPDG.score_def, hfin₂, EReal.top_add_coe]
    rw [hs₂, EReal.mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot (ereal_nnreal_mul_ne_bot (M.score_ne_bot γ μ₁))]
    exact le_top
  let M' := residualNonnegPDG M γ hαγ
  have h1' := residual_incompatibility_ne_top M hγ hαγ hfin₁
  have h2' := residual_incompatibility_ne_top M hγ hαγ hfin₂
  have hfin'_mix := incompatibility_mix_ne_top M' hab h1' h2'
  have hfin_mix := incompatibility_mix_ne_top M hab hfin₁ hfin₂
  have hs_mix : M.score γ (μ₁.mix hab μ₂) ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin_mix (EReal.coe_ne_top _)
  have hs₁ : M.score γ μ₁ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin₁ (EReal.coe_ne_top _)
  have hs₂ : M.score γ μ₂ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin₂ (EReal.coe_ne_top _)
  rw [← EReal.coe_toReal hs_mix (M.score_ne_bot γ _),
    ← EReal.coe_toReal hs₁ (M.score_ne_bot γ _), ← EReal.coe_toReal hs₂ (M.score_ne_bot γ _),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hinc_cvx : (M'.incompatibility (μ₁.mix hab μ₂)).toReal ≤
      (a : ℝ) * (M'.incompatibility μ₁).toReal + (b : ℝ) * (M'.incompatibility μ₂).toReal := by
    have hcvx := M'.incompatibility_mix_le hab μ₁ μ₂
    rwa [← EReal.coe_toReal hfin'_mix (M'.incompatibility_ne_bot _),
      ← EReal.coe_toReal h1' (M'.incompatibility_ne_bot _),
      ← EReal.coe_toReal h2' (M'.incompatibility_ne_bot _),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcvx
  have hlin := sum_mix_toReal_mul hab μ₁ μ₂ fun w ↦
    ∑ e : E, M.alpha e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)
  have hent := add_mul_pmfShannonEntropyReal_le_mix hab μ₁ μ₂
  rw [toReal_score_eq_residual_sub_entropy M hγ hαγ hfin_mix,
    toReal_score_eq_residual_sub_entropy M hγ hαγ hfin₁,
    toReal_score_eq_residual_sub_entropy M hγ hαγ hfin₂, hlin]
  nlinarith

/-- **Strict convexity of `NonnegPDG.score`** for $0 < \gamma \le \min_L \beta_L / \alpha_L$ on
distinct distributions with finite incompatibility. -/
theorem NonnegPDG.score_mix_lt {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {μ₁ μ₂ : PMF (World val)} (hne : μ₁ ≠ μ₂)
    (hfin₁ : M.incompatibility μ₁ ≠ ⊤) (hfin₂ : M.incompatibility μ₂ ≠ ⊤) :
    M.score γ (μ₁.mix hab μ₂) <
      ((a : ℝ) : EReal) * M.score γ μ₁ + ((b : ℝ) : EReal) * M.score γ μ₂ := by
  let M' := residualNonnegPDG M γ hαγ
  have h1' := residual_incompatibility_ne_top M hγ.le hαγ hfin₁
  have h2' := residual_incompatibility_ne_top M hγ.le hαγ hfin₂
  have hfin'_mix := incompatibility_mix_ne_top M' hab h1' h2'
  have hfin_mix := incompatibility_mix_ne_top M hab hfin₁ hfin₂
  have hs_mix : M.score γ (μ₁.mix hab μ₂) ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin_mix (EReal.coe_ne_top _)
  have hs₁ : M.score γ μ₁ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin₁ (EReal.coe_ne_top _)
  have hs₂ : M.score γ μ₂ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin₂ (EReal.coe_ne_top _)
  rw [← EReal.coe_toReal hs_mix (M.score_ne_bot γ _),
    ← EReal.coe_toReal hs₁ (M.score_ne_bot γ _), ← EReal.coe_toReal hs₂ (M.score_ne_bot γ _),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hinc_cvx : (M'.incompatibility (μ₁.mix hab μ₂)).toReal ≤
      (a : ℝ) * (M'.incompatibility μ₁).toReal + (b : ℝ) * (M'.incompatibility μ₂).toReal := by
    have hcvx := M'.incompatibility_mix_le hab μ₁ μ₂
    rwa [← EReal.coe_toReal hfin'_mix (M'.incompatibility_ne_bot _),
      ← EReal.coe_toReal h1' (M'.incompatibility_ne_bot _),
      ← EReal.coe_toReal h2' (M'.incompatibility_ne_bot _),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcvx
  have hlin := sum_mix_toReal_mul hab μ₁ μ₂ fun w ↦
    ∑ e : E, M.alpha e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)
  have hent_lt : (a : ℝ) * pmfShannonEntropyReal μ₁ + (b : ℝ) * pmfShannonEntropyReal μ₂ <
      pmfShannonEntropyReal (μ₁.mix hab μ₂) :=
    lt_of_le_of_ne (add_mul_pmfShannonEntropyReal_le_mix hab μ₁ μ₂) fun heq ↦
      hne ((add_mul_pmfShannonEntropyReal_eq_mix_iff ha hb hab μ₁ μ₂).1 heq)
  rw [toReal_score_eq_residual_sub_entropy M hγ.le hαγ hfin_mix,
    toReal_score_eq_residual_sub_entropy M hγ.le hαγ hfin₁,
    toReal_score_eq_residual_sub_entropy M hγ.le hαγ hfin₂, hlin]
  nlinarith

/-- **Strict convexity of `PDG.score`** for $0 < \gamma \le \min_L \beta_L / \alpha_L$. -/
theorem PDG.score_mix_lt {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {μ₁ μ₂ : PMF (World val)} (hne : μ₁ ≠ μ₂)
    (hfin₁ : M.incompatibility μ₁ ≠ ⊤) (hfin₂ : M.incompatibility μ₂ ≠ ⊤) :
    M.score γ (μ₁.mix hab μ₂) <
      ((a : ℝ) : EReal) * M.score γ μ₁ + ((b : ℝ) : EReal) * M.score γ μ₂ := by
  rw [PDG.incompatibility_def] at hfin₁ hfin₂
  rw [PDG.score_def, PDG.score_def, PDG.score_def]
  exact M.toNonnegPDG.score_mix_lt hγ hαγ ha hb hab hne hfin₁ hfin₂

/-- On a finite type `Ω`, the image of `PMF Ω` in `Ω → ℝ` under `PMF.toProbDist` coincides with
the standard simplex and is therefore compact. -/
theorem isCompact_range_toProbDist {Ω : Type*} [Finite Ω] :
    IsCompact (Set.range (fun μ : PMF Ω ↦ μ.toProbDist)) := by
  have _ : Fintype Ω := Fintype.ofFinite Ω
  have hrange : Set.range (fun μ : PMF Ω ↦ μ.toProbDist) =
      Set.range (fun t : Convexity.StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ)) := by
    ext p
    rw [← isProbDist_iff_mem_stdSimplex]
    exact ⟨by rintro ⟨μ, rfl⟩; exact μ.isProbDist_toProbDist,
      fun hp ↦ ⟨hp.toPMF, hp.toProbDist_toPMF⟩⟩
  rw [hrange]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Ω).continuous

/-- Topology on `PMF Ω` induced by the probability-vector embedding `PMF.toProbDist`. -/
@[instance_reducible]
def pmfTopology (Ω : Type*) : TopologicalSpace (PMF Ω) :=
  TopologicalSpace.induced (fun μ : PMF Ω ↦ μ.toProbDist) inferInstance

/-- Under `pmfTopology Ω`, `Set.univ : Set (PMF Ω)` is compact for every finite type `Ω`. -/
theorem isCompact_univ_pmf {Ω : Type*} [Finite Ω] :
    @IsCompact (PMF Ω) (pmfTopology Ω) Set.univ := by
  let _ : TopologicalSpace (PMF Ω) := pmfTopology Ω
  have hind : Topology.IsInducing (fun μ : PMF Ω ↦ μ.toProbDist) := ⟨rfl⟩
  rw [hind.isCompact_iff, Set.image_univ]
  exact isCompact_range_toProbDist

private lemma tendstoPMF_comp {Ω : Type*} {μs : ℕ → PMF Ω} {μ : PMF Ω} (hμ : TendstoPMF μs μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : TendstoPMF (μs ∘ φ) μ := by
  rw [tendstoPMF_def] at hμ ⊢
  exact hμ.comp hφ

/-- Bolzano–Weierstrass sequential compactness for `TendstoPMF` on any finite type `Ω`. -/
theorem exists_tendstoPMF_subseq {Ω : Type*} [Finite Ω] (μs : ℕ → PMF Ω) :
    ∃ (μ : PMF Ω) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoPMF (μs ∘ φ) μ := by
  have _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨p, hp, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_range_toProbDist.tendsto_subseq (fun i ↦ ⟨μs i, rfl⟩)
  rcases hp with ⟨μ, rfl⟩
  refine ⟨μ, φ, hφ_mono, ?_⟩
  rw [tendstoPMF_def]
  exact hφ_tend

private lemma tendsto_pmf_map_toReal {α β : Type*} [Finite α] (f : α → β) (y : β)
    {μs : ℕ → PMF α} {μ : PMF α} (hμ : TendstoPMF μs μ) :
    Tendsto (fun i ↦ ((μs i).map f y).toReal) atTop (𝓝 ((μ.map f y).toReal)) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  simp_rw [toReal_pmf_map_eq_sum]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  by_cases h : y = f x
  · simp [h, tendstoPMF_iff.1 hμ x]
  · simp [h]

/-- Continuity of `worldEntropy` along `TendstoPMF`. -/
theorem tendsto_worldEntropy_of_tendstoPMF {N : Type*} {val : N → Type*} [Fintype (World val)]
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) :
    Tendsto (fun i ↦ worldEntropy (μs i)) atTop (𝓝 (worldEntropy μ)) := by
  simp only [worldEntropy_def, pmfShannonEntropyReal_def]
  refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp (tendstoPMF_iff.1 hμ w)

/-- Continuity of `edgeCondEntropy` along `TendstoPMF`. -/
theorem tendsto_edgeCondEntropy_of_tendstoPMF {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Finite (World val)] (G : PDGMultigraph N E val) (e : E)
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) :
    Tendsto (fun i ↦ edgeCondEntropy G (μs i) e) atTop (𝓝 (edgeCondEntropy G μ e)) := by
  classical
  have _ : Fintype (World val) := Fintype.ofFinite (World val)
  have hformula : ∀ ν : PMF (World val), edgeCondEntropy G ν e =
      (∑ x : val (G.src e), ∑ y : val (G.tgt e),
        Real.negMulLog ((ν.map (G.edgeProj e) (x, y)).toReal)) -
      ∑ x : val (G.src e), Real.negMulLog ((ν.map (worldCoord val (G.src e)) x).toReal) := by
    intro ν
    let _ : MeasurableSpace (World val) := ⊤
    let _ : MeasurableSpace (val (G.tgt e)) := ⊤
    let _ : MeasurableSpace (val (G.src e)) := ⊤
    rw [edgeCondEntropy_def, condEntropyRVReal_def]
    have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal
      ((@PMF.toMeasure (World val) ⊤ ν).map
        (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w)))
    have hjoint : shannonEntropyReal
        ((@PMF.toMeasure (World val) ⊤ ν).map
          (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w))) =
        ∑ x : val (G.src e), ∑ y : val (G.tgt e),
          Real.negMulLog ((ν.map (G.edgeProj e) (x, y)).toReal) := by
      rw [shannonEntropyReal_def, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [toReal_pmf_toMeasure_map_singleton ν
        (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w)) (y, x),
        toReal_pmf_map_eq_sum]
      conv_rhs => rw [toReal_pmf_map_eq_sum]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hiff : (y, x) = (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w) ↔
          (x, y) = G.edgeProj e w := by simp [PDGMultigraph.edgeProj_apply, and_comm]
      by_cases h : (x, y) = G.edgeProj e w
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.2 h) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.1 hp) h,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    have hsnd : shannonEntropyReal
        ((@PMF.toMeasure (World val) ⊤ ν).map
          (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w))).snd =
        ∑ x : val (G.src e), Real.negMulLog ((ν.map (worldCoord val (G.src e)) x).toReal) := by
      rw [shannonEntropyReal_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.snd, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        toReal_pmf_toMeasure_map_singleton ν _ x]; rfl
    linarith
  simp_rw [hformula]
  refine Tendsto.sub ?_ ?_
  · refine tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_finsetSum Finset.univ fun y _ ↦ ?_
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_pmf_map_toReal (G.edgeProj e) (x, y) hμ)
  · refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_pmf_map_toReal (worldCoord val (G.src e)) x hμ)

/-- Continuity of `NonnegPDG.infoDeficiency` along `TendstoPMF`. -/
theorem tendsto_infoDeficiency_of_tendstoPMF {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) :
    Tendsto (fun i ↦ M.infoDeficiency (μs i)) atTop (𝓝 (M.infoDeficiency μ)) := by
  simp only [NonnegPDG.infoDeficiency_def]
  refine Tendsto.sub ?_ (tendsto_worldEntropy_of_tendstoPMF hμ)
  refine tendsto_finsetSum Finset.univ fun e _ ↦ ?_
  exact (tendsto_edgeCondEntropy_of_tendstoPMF M.toPDGMultigraph e hμ).const_mul (M.alpha e)

private lemma toReal_pmfRelEntropy_eq_sum_klFun {β : Type*} [Fintype β] {p q : PMF β}
    (hsub : p.support ⊆ q.support) :
    (pmfRelEntropy p q).toReal =
      ∑ z : β, (q z).toReal * klFun ((p z).toReal / (q z).toReal) := by
  rw [toReal_pmfRelEntropy_of_support_subset hsub]
  have hmass : ∑ z : β, ((q z).toReal - (p z).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, q.sum_toReal_eq_one, p.sum_toReal_eq_one, sub_self]
  linarith [show (∑ z : β, (p z).toReal * Real.log ((p z).toReal / (q z).toReal)) +
      ∑ z : β, ((q z).toReal - (p z).toReal) =
      ∑ z : β, (q z).toReal * klFun ((p z).toReal / (q z).toReal) by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hqz0 : (q z).toReal = 0
    · have hqz : q z = 0 :=
        ((ENNReal.toReal_eq_zero_iff (q z)).1 hqz0).resolve_right (q.apply_ne_top z)
      have hpz : p z = 0 := by by_contra hne; exact hsub ((p.mem_support_iff z).2 hne) hqz
      simp [hqz0, hpz]
    · rw [klFun_apply]
      have hqz_pos : 0 < (q z).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqz0)
      by_cases hpz0 : (p z).toReal = 0
      · simp [hpz0]
      · have hne := hqz_pos.ne'; field_simp; ring]

/-- Sequential lower semicontinuity of `edgeIncompatibility` along `TendstoPMF`: sublevel sets are
sequentially closed. -/
theorem le_of_tendstoPMF_edgeIncompatibility {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Finite (World val)] (U : UnweightedPDG N E val) (e : E)
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) {c : ℝ≥0∞}
    (hle : ∀ i, edgeIncompatibility U (μs i) e ≤ c) :
    edgeIncompatibility U μ e ≤ c := by
  classical
  rcases eq_top_or_lt_top c with rfl | hc_lt
  · exact le_top
  have hfin_i : ∀ i, edgeIncompatibility U (μs i) e ≠ ⊤ := fun i ↦ ((hle i).trans_lt hc_lt).ne
  have hjoint_tend : ∀ z : val (U.src e) × val (U.tgt e),
      Tendsto (fun i ↦ ((μs i).map (U.edgeProj e) z).toReal) atTop
        (𝓝 ((μ.map (U.edgeProj e) z).toReal)) := fun z ↦
    tendsto_pmf_map_toReal (U.edgeProj e) z hμ
  have href_tend : ∀ z : val (U.src e) × val (U.tgt e),
      Tendsto (fun i ↦ (edgeRefPMF U (μs i) e z).toReal) atTop
        (𝓝 (edgeRefPMF U μ e z).toReal) := fun ⟨x, y⟩ ↦ by
    simp_rw [edgeRefPMF_apply, ENNReal.toReal_mul]
    exact (tendsto_pmf_map_toReal (worldCoord val (U.src e)) x hμ).mul tendsto_const_nhds
  have hfin_μ : edgeIncompatibility U μ e ≠ ⊤ := by
    rw [edgeIncompatibility_ne_top_iff]
    intro x y hxy
    have hpos : 0 < (μ.map (U.edgeProj e) (x, y)).toReal :=
      ENNReal.toReal_pos hxy ((μ.map (U.edgeProj e)).apply_ne_top _)
    obtain ⟨i, hi⟩ := ((hjoint_tend (x, y)).eventually (eventually_gt_nhds hpos)).exists
    have hxy_i : (μs i).map (U.edgeProj e) (x, y) ≠ 0 := fun h0 ↦ by simp [h0] at hi
    exact (edgeIncompatibility_ne_top_iff U (μs i) e).1 (hfin_i i) x y hxy_i
  have hfin_i' : ∀ i, pmfRelEntropy ((μs i).map (U.edgeProj e))
      (edgeRefPMF U (μs i) e) ≠ ⊤ := fun i ↦ by
    rw [← edgeIncompatibility_eq_pmfRelEntropy]; exact hfin_i i
  have hle' : ∀ i, pmfRelEntropy ((μs i).map (U.edgeProj e))
      (edgeRefPMF U (μs i) e) ≤ c := fun i ↦ by
    rw [← edgeIncompatibility_eq_pmfRelEntropy]; exact hle i
  rw [← ENNReal.ofReal_toReal hfin_μ, ← ENNReal.ofReal_toReal hc_lt.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  rw [edgeIncompatibility_eq_pmfRelEntropy] at hfin_μ ⊢
  set S : Finset (val (U.src e) × val (U.tgt e)) :=
    Finset.univ.filter fun z ↦ (edgeRefPMF U μ e z).toReal ≠ 0
  rw [toReal_pmfRelEntropy_eq_sum_klFun ((pmfRelEntropy_ne_top_iff _ _).1 hfin_μ),
    ← Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun z _ hz ↦ by
      have hqz : (edgeRefPMF U μ e z).toReal = 0 := by
        by_contra hne; exact hz (Finset.mem_filter.2 ⟨Finset.mem_univ z, hne⟩)
      rw [hqz, zero_mul]]
  have h_le_c : ∀ i,
      (∑ z ∈ S, (edgeRefPMF U (μs i) e z).toReal *
        klFun (((μs i).map (U.edgeProj e) z).toReal /
          (edgeRefPMF U (μs i) e z).toReal)) ≤ c.toReal := fun i ↦ by
    have hle_i := ENNReal.toReal_mono hc_lt.ne (hle' i)
    rw [toReal_pmfRelEntropy_eq_sum_klFun ((pmfRelEntropy_ne_top_iff _ _).1 (hfin_i' i))] at hle_i
    refine le_trans ?_ hle_i
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦ ?_
    exact mul_nonneg ENNReal.toReal_nonneg
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall h_le_c)
  refine tendsto_finsetSum S fun z hz ↦ ?_
  have hqz_ne : (edgeRefPMF U μ e z).toReal ≠ 0 := (Finset.mem_filter.1 hz).2
  exact (href_tend z).mul (InformationTheory.continuous_klFun.continuousAt.tendsto.comp
    ((hjoint_tend z).div (href_tend z) hqz_ne))

/-- Sequential lower semicontinuity of `NonnegPDG.incompatibility` along `TendstoPMF`. -/
theorem le_of_tendstoPMF_incompatibility {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Finite (World val)] (M : NonnegPDG N E val)
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) {c : EReal}
    (hle : ∀ i, M.incompatibility (μs i) ≤ c) :
    M.incompatibility μ ≤ c := by
  classical
  rcases eq_top_or_lt_top c with rfl | hc_lt
  · exact le_top
  have hc_ne_bot : c ≠ ⊥ := fun hbot ↦ by
    have h0 := hle 0; rw [hbot, le_bot_iff] at h0; exact M.incompatibility_ne_bot (μs 0) h0
  let c' : ℝ≥0∞ := ENNReal.ofReal c.toReal
  have hc'_eq : (c' : EReal) = c := by
    rw [EReal.coe_ennreal_ofReal,
      max_eq_left (EReal.toReal_nonneg ((M.incompatibility_nonneg (μs 0)).trans (hle 0))),
      EReal.coe_toReal hc_lt.ne hc_ne_bot]
  rw [← hc'_eq, NonnegPDG.incompatibility_def, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hle_enn : ∀ i, M.incompatibilityENNReal (μs i) ≤ c' := fun i ↦ by
    have h := hle i
    rwa [← hc'_eq, NonnegPDG.incompatibility_def, EReal.coe_ennreal_le_coe_ennreal_iff] at h
  simp_rw [NonnegPDG.incompatibilityENNReal_def] at hle_enn ⊢
  suffices hfinset : ∀ (s : Finset E) (νs : ℕ → PMF (World val)) (b : ℝ≥0∞),
      TendstoPMF νs μ → b ≤ c' →
      (∀ i, ∑ e ∈ s,
        ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG (νs i) e ≤ b) →
      ∑ e ∈ s, ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e ≤ b from
    hfinset Finset.univ μs c' hμ le_rfl hle_enn
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _; simp
  | insert e s' he ih =>
    intro νs b hν hb hsum
    simp only [Finset.sum_insert he] at hsum ⊢
    let A : ℕ → ℝ≥0∞ := fun i ↦
      ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG (νs i) e
    have hA_mem : ∀ i, A i ∈ Set.Icc (0 : ℝ≥0∞) c' := fun i ↦
      ⟨zero_le, (le_self_add.trans (hsum i)).trans hb⟩
    obtain ⟨a₀, ha₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hA_mem
    have hνφ : TendstoPMF (νs ∘ φ) μ := tendstoPMF_comp hν hφ_mono.tendsto_atTop
    have ha₀_top : a₀ ≠ ⊤ := ((ha₀_mem.2).trans_lt ENNReal.ofReal_lt_top).ne
    have hA_le : ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e ≤ a₀ := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
        (hφ_tend.eventually
          (eventually_lt_nhds (ENNReal.lt_add_right ha₀_top (ENNReal.coe_ne_zero.2 hε.ne'))))
      rcases (M.beta_nonneg e).eq_or_lt with hβ0 | hβ_pos
      · simp [← hβ0]
      · have hβ_ne0 : ENNReal.ofReal (M.beta e) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hβ_pos
        rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hβ_ne0) (Or.inl ENNReal.ofReal_ne_top)]
        refine le_of_tendstoPMF_edgeIncompatibility M.toUnweightedPDG e
          (tendstoPMF_comp hνφ (tendsto_add_atTop_nat N₀)) fun k ↦ ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hβ_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
    have hB_le : ∑ e' ∈ s', ENNReal.ofReal (M.beta e') *
        edgeIncompatibility M.toUnweightedPDG μ e' ≤ b - a₀ := by
      rcases eq_zero_or_pos a₀ with rfl | ha₀_pos
      · simp only [tsub_zero]
        exact ih (νs ∘ φ) b hνφ hb fun k ↦ le_add_self.trans (hsum (φ k))
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨t, ht_lt, ht_add⟩ : ∃ t < a₀, a₀ ≤ t + (ε : ℝ≥0∞) := by
          obtain ⟨t, _, ht2⟩ := exists_between ha₀_pos
          exact ⟨max t (a₀ - (ε : ℝ≥0∞)), max_lt ht2
            (ENNReal.sub_lt_self ha₀_top ha₀_pos.ne' (ENNReal.coe_ne_zero.2 hε.ne')),
            tsub_le_iff_right.1 (le_max_right _ _)⟩
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hφ_tend.eventually (eventually_gt_nhds ht_lt))
        have hsub_le : ∑ e' ∈ s', ENNReal.ofReal (M.beta e') *
            edgeIncompatibility M.toUnweightedPDG μ e' ≤ b - t := by
          refine ih (νs ∘ φ ∘ (· + N₀)) (b - t)
            (tendstoPMF_comp hνφ (tendsto_add_atTop_nat N₀)) (tsub_le_self.trans hb) fun k ↦ ?_
          have htc : t < c' := lt_of_lt_of_le ht_lt ha₀_mem.2
          have ht_top : t ≠ ⊤ := (lt_trans htc ENNReal.ofReal_lt_top).ne
          refine ENNReal.le_sub_of_add_le_left ht_top ?_
          exact (add_le_add_left (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le _).trans
            (hsum (φ (k + N₀)))
        calc ∑ e' ∈ s', ENNReal.ofReal (M.beta e') * edgeIncompatibility M.toUnweightedPDG μ e'
            ≤ b - t := hsub_le
          _ ≤ (b - a₀) + (ε : ℝ≥0∞) := by
              rw [tsub_le_iff_left]
              calc b ≤ (b - a₀) + a₀ := le_tsub_add
                _ ≤ (b - a₀) + (t + (ε : ℝ≥0∞)) := add_le_add_right ht_add _
                _ = t + ((b - a₀) + (ε : ℝ≥0∞)) := by ac_rfl
    calc ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e +
          ∑ e' ∈ s', ENNReal.ofReal (M.beta e') * edgeIncompatibility M.toUnweightedPDG μ e'
        ≤ a₀ + (b - a₀) := add_le_add hA_le hB_le
      _ = b := add_tsub_cancel_of_le
          (le_of_tendsto' hφ_tend fun j ↦ le_self_add.trans (hsum (φ j)))

/-- Sequential lower semicontinuity of `NonnegPDG.score` along `TendstoPMF`. -/
theorem le_of_tendstoPMF_score {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ)
    {μs : ℕ → PMF (World val)} {μ : PMF (World val)} (hμ : TendstoPMF μs μ) {c : EReal}
    (hle : ∀ i, M.score γ (μs i) ≤ c) :
    M.score γ μ ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact le_top
  have hc_bot : c ≠ ⊥ := fun hbot ↦ by
    have h0 := hle 0; rw [hbot, le_bot_iff] at h0; exact M.score_ne_bot γ (μs 0) h0
  rw [← EReal.coe_toReal hc_top hc_bot]
  have hid := (tendsto_infoDeficiency_of_tendstoPMF M hμ).const_mul γ
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hr
  have hr_pos : (0 : ℝ) < r - EReal.toReal c := sub_pos.2 hr
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hid.eventually (eventually_gt_nhds (sub_lt_self (γ * M.infoDeficiency μ) hr_pos)))
  let μs' : ℕ → PMF (World val) := fun k ↦ μs (k + N₀)
  have hinc_bound : ∀ k, M.incompatibility (μs' k) ≤
      ((r - γ * M.infoDeficiency μ : ℝ) : EReal) := fun k ↦ by
    have hk := hle (k + N₀)
    have hhk := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    rw [NonnegPDG.score_def] at hk
    have hfin_k : M.incompatibility (μs' k) ≠ ⊤ := fun htop ↦ by
      dsimp only [μs'] at htop
      rw [htop, EReal.top_add_coe, top_le_iff] at hk
      exact hc_top hk
    rw [← EReal.coe_toReal hfin_k (M.incompatibility_ne_bot _), ← EReal.coe_add,
      ← EReal.coe_toReal hc_top hc_bot, EReal.coe_le_coe_iff] at hk
    rw [← EReal.coe_toReal hfin_k (M.incompatibility_ne_bot _), EReal.coe_le_coe_iff]
    dsimp only [μs'] at hhk ⊢; linarith
  have hinc_μ := le_of_tendstoPMF_incompatibility M
    (tendstoPMF_comp hμ (tendsto_add_atTop_nat N₀)) hinc_bound
  rw [NonnegPDG.score_def]
  calc M.incompatibility μ + ((γ * M.infoDeficiency μ : ℝ) : EReal)
      ≤ ((r - γ * M.infoDeficiency μ : ℝ) : EReal) + ((γ * M.infoDeficiency μ : ℝ) : EReal) :=
        add_le_add_left hinc_μ _
    _ = (r : EReal) := by rw [← EReal.coe_add, sub_add_cancel]

/-- Existence of an optimal-score distribution in `NonnegPDG.optimalDists` whenever the world
space `World val` is nonempty. -/
theorem NonnegPDG.exists_mem_optimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)]
    (M : NonnegPDG N E val) (γ : ℝ) :
    (M.optimalDists γ).Nonempty := by
  let S : Set EReal := Set.range (fun μ : PMF (World val) ↦ M.score γ μ)
  have hS : S.Nonempty :=
    ⟨M.score γ (PMF.pure (Classical.arbitrary (World val))),
      PMF.pure (Classical.arbitrary (World val)), rfl⟩
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS (OrderBot.bddBelow S)
  simp only [S, Set.mem_range] at hu_mem
  choose μs hμs using hu_mem
  obtain ⟨μ, φ, hφ_mono, hφ_tend⟩ := exists_tendstoPMF_subseq μs
  have huφ : Tendsto (fun i ↦ M.score γ (μs (φ i))) atTop (𝓝 (sInf S)) := by
    have hcomp := hu_tend.comp hφ_mono.tendsto_atTop
    simpa only [Function.comp_def, hμs] using hcomp
  have hμ_le : M.score γ μ ≤ sInf S := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (huφ.eventually (eventually_lt_nhds hr))
    exact le_of_tendstoPMF_score M γ (tendstoPMF_comp hφ_tend (tendsto_add_atTop_nat N₀))
      fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
  refine ⟨μ, NonnegPDG.mem_optimalDists_iff.2 fun ν ↦ hμ_le.trans (sInf_le ⟨ν, rfl⟩)⟩

/-- Existence of an optimal-score distribution in `PDG.optimalDists` whenever the world space
`World val` is nonempty. -/
theorem PDG.exists_mem_optimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (γ : ℝ) :
    (M.optimalDists γ).Nonempty := by
  rw [PDG.optimalDists_def]
  exact M.toNonnegPDG.exists_mem_optimalDists γ

/-- Subsingleton property of `NonnegPDG.optimalDists` when
$0 < \gamma \le \min_L \beta_L / \alpha_L$ and at least one distribution has finite
incompatibility. -/
theorem NonnegPDG.subsingleton_optimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) :
    (M.optimalDists γ).Subsingleton := by
  rcases hfin with ⟨μ₀, hfin₀⟩
  have hs₀_top : M.score γ μ₀ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top hfin₀ (EReal.coe_ne_top _)
  have hopt_fin : ∀ {μ}, μ ∈ M.optimalDists γ → M.incompatibility μ ≠ ⊤ := by
    intro μ hμ htop
    rw [NonnegPDG.mem_optimalDists_iff] at hμ
    have hle := hμ μ₀
    rw [NonnegPDG.score_def, htop, EReal.top_add_coe, top_le_iff] at hle
    exact hs₀_top hle
  intro μ₁ hμ₁ μ₂ hμ₂
  by_contra hne
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hlt := M.score_mix_lt hγ hαγ (by norm_num) (by norm_num) hhalf hne
    (hopt_fin hμ₁) (hopt_fin hμ₂)
  rw [NonnegPDG.mem_optimalDists_iff] at hμ₁ hμ₂
  have heq_score : M.score γ μ₁ = M.score γ μ₂ := le_antisymm (hμ₁ μ₂) (hμ₂ μ₁)
  have hs₁_top : M.score γ μ₁ ≠ ⊤ :=
    NonnegPDG.score_def M γ _ ▸ EReal.add_ne_top (hopt_fin (NonnegPDG.mem_optimalDists_iff.2 hμ₁))
      (EReal.coe_ne_top _)
  have hs₁_bot : M.score γ μ₁ ≠ ⊥ := M.score_ne_bot γ μ₁
  have hopt_mix := hμ₁ (μ₁.mix hhalf μ₂)
  rw [← heq_score, ← EReal.coe_toReal hs₁_top hs₁_bot, NNReal.coe_inv, NNReal.coe_ofNat,
    ← EReal.coe_mul, ← EReal.coe_add] at hlt
  rw [← EReal.coe_toReal hs₁_top hs₁_bot] at hopt_mix
  have hlt' : (M.score γ (μ₁.mix hhalf μ₂)).toReal <
      2⁻¹ * (M.score γ μ₁).toReal + 2⁻¹ * (M.score γ μ₁).toReal := by
    have hmix_top : M.score γ (μ₁.mix hhalf μ₂) ≠ ⊤ :=
      lt_of_lt_of_le hlt le_top |>.ne
    rw [← EReal.coe_toReal hmix_top (M.score_ne_bot γ _), EReal.coe_lt_coe_iff] at hlt
    exact hlt
  have hmix_top : M.score γ (μ₁.mix hhalf μ₂) ≠ ⊤ :=
    lt_of_lt_of_le hlt le_top |>.ne
  rw [← EReal.coe_toReal hmix_top (M.score_ne_bot γ _), EReal.coe_le_coe_iff] at hopt_mix
  linarith

/-- Subsingleton property of `PDG.optimalDists` when $0 < \gamma \le \min_L \beta_L / \alpha_L$
and at least one distribution has finite incompatibility. -/
theorem PDG.subsingleton_optimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) :
    (M.optimalDists γ).Subsingleton := by
  rw [PDG.optimalDists_def]
  simp_rw [PDG.incompatibility_def] at hfin
  exact M.toNonnegPDG.subsingleton_optimalDists hfin hγ hαγ

/-- **Proposition 3.2, unique existence**: when $\mathcal{V}(\mathcal{M})$ is
nonempty, some distribution has finite incompatibility, and
$0 < \gamma \le \min_L \beta_L / \alpha_L$, there is a unique optimal distribution in
$[\![\mathcal{M}]\!]_\gamma^*$. -/
theorem PDG.existsUnique_mem_optimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) :
    ∃! μ : PMF (World val), μ ∈ M.optimalDists γ :=
  existsUnique_of_exists_of_unique (M.exists_mem_optimalDists γ)
    (fun _ _ h₁ h₂ ↦ M.subsingleton_optimalDists hfin hγ hαγ h₁ h₂)

/-- **Proposition 3.2, singleton form**:
$[\![\mathcal{M}]\!]_\gamma^* = \{\mu^*\}$ for a unique $\mu^*$ whenever
$0 < \gamma \le \min_L \beta_L / \alpha_L$. -/
theorem PDG.optimalDists_eq_singleton {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) :
    ∃ μ : PMF (World val), M.optimalDists γ = {μ} := by
  obtain ⟨μ, hμ, huniq⟩ := M.existsUnique_mem_optimalDists hfin hγ hαγ
  exact ⟨μ, Set.eq_singleton_iff_unique_mem.2 ⟨hμ, fun ν hν ↦ huniq ν hν⟩⟩

/-- **Proposition 3.2 for unit qualitative weights $\alpha_L = 1$**:
if $0 < \gamma \le \min_L \beta_L$, then $[\![\mathcal{M}]\!]_\gamma^*$ is a singleton. -/
theorem PDG.optimalDists_eq_singleton_of_alpha_eq_one {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)]
    (M : PDG N E val) (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) (hα : ∀ e, M.alpha e = 1)
    {γ : ℝ} (hγ : 0 < γ) (hβγ : ∀ e, γ ≤ M.beta e) :
    ∃ μ : PMF (World val), M.optimalDists γ = {μ} :=
  M.optimalDists_eq_singleton hfin hγ fun e ↦ by rw [hα e, one_mul]; exact hβγ e

/-- **Proposition 3.2 for strictly positive CPDs**: when every CPD entry
$\mathbf{p}_e(y \mid x)$ is nonzero, every distribution has finite incompatibility and
$[\![\mathcal{M}]\!]_\gamma^*$ is unconditionally a singleton for
$0 < \gamma \le \min_L \beta_L / \alpha_L$. -/
theorem PDG.optimalDists_eq_singleton_of_cpd_ne_zero {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)]
    (M : PDG N E val) (hcpd : ∀ e x y, M.cpd e x y ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    (hαγ : ∀ e, M.alpha e * γ ≤ M.beta e) :
    ∃ μ : PMF (World val), M.optimalDists γ = {μ} := by
  refine M.optimalDists_eq_singleton ⟨PMF.pure (Classical.arbitrary (World val)), ?_⟩ hγ hαγ
  rw [PDG.incompatibility_apply]
  simp only [ne_eq, EReal.coe_ennreal_eq_top_iff, ENNReal.sum_ne_top]
  intro e _
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [edgeIncompatibility_ne_top_iff]
  exact fun x y _ ↦ hcpd e x y

end StrictConvexityAndOptimality

end Papers.arxiv_2012_10800

end
