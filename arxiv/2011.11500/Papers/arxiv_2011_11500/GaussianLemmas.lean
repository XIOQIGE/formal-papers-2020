module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Probability.GaussianTail.NormalTailBounds
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import PaperLib.Probability.GaussianTail.BallTail
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Planted $k$-Densest Sub-Hypergraph: Gaussian Tail Bounds, Laws, KL Divergence, and Union Bounds

This module formalizes the Gaussian probabilistic lemmas of Luca Corinzia, Paolo Penna, Wojciech
Szpankowski, and Joachim M. Buhmann, *Statistical and computational thresholds for the planted
$k$-densest sub-hypergraph problem* (`arXiv:2011.11500v1`): Gaussian tail bounds (including
explicit counterexamples to the unscaled forms and their repaired sharp forms), threshold splitting,
exact Gaussian laws and zero-tie probability for `subhypergraphScore` and `reducedScore`,
concentration bounds for fixed-overlap shells, Kullback–Leibler divergence between observation laws,
and the MLE failure-probability union-bound decomposition.

## Main declarations

* `Papers.arxiv_2011_11500.exists_gaussianReal_upper_tail_gt_unscaled`,
  `Papers.arxiv_2011_11500.exists_gaussianReal_upper_tail_lt_unscaled_lhs`,
  `Papers.arxiv_2011_11500.gaussianReal_tail_bounds_repaired`: refutations of the unscaled
  upper and lower bounds in Lemma 9 and the repaired Feller–Laplace bracket.
* `Papers.arxiv_2011_11500.prob_le_prob_gt_add_prob_le`,
  `Papers.arxiv_2011_11500.prob_lt_prob_gt_add_prob_le`: threshold-splitting inequality
  (Lemma 11).
* `Papers.arxiv_2011_11500.measurable_reducedScore`,
  `Papers.arxiv_2011_11500.hasLaw_subhypergraphScore`,
  `Papers.arxiv_2011_11500.hasLaw_reducedScore_of_mem_fixedOverlapShell`,
  `Papers.arxiv_2011_11500.hasLaw_reducedScore_planted`,
  `Papers.arxiv_2011_11500.subhypergraphScore_lt_iff_reducedScore_lt`,
  `Papers.arxiv_2011_11500.obsLaw_subhypergraphScore_eq_zero`: exact Gaussian distributions of
  full and reduced sub-hypergraph scores, shared-edge cancellation, and zero tie probability.
* `Papers.arxiv_2011_11500.tDelta`, `Papers.arxiv_2011_11500.pBound`,
  `Papers.arxiv_2011_11500.exists_fixedOverlapShell_reducedScore_tail_gt_pBound`,
  `Papers.arxiv_2011_11500.exists_max_fixedOverlapShell_reducedScore_tail_gt_card_mul_pBound`,
  `Papers.arxiv_2011_11500.exists_planted_reducedScore_lower_tail_gt_pBound`,
  `Papers.arxiv_2011_11500.prob_reducedScore_ge_tDelta_le`,
  `Papers.arxiv_2011_11500.prob_max_fixedOverlapShell_reducedScore_ge_tDelta_le`,
  `Papers.arxiv_2011_11500.prob_planted_reducedScore_le_le`: refutations of the unscaled
  `p(k', \Delta)` tail bounds and repaired `\sqrt{D(k')} \cdot p(k', \Delta)` concentration bounds.
* `Papers.arxiv_2011_11500.klDiv_obsLaw_ne_top`,
  `Papers.arxiv_2011_11500.toReal_klDiv_obsLaw_eq`,
  `Papers.arxiv_2011_11500.toReal_klDiv_obsLaw_le`: exact and bounded Kullback–Leibler
  divergence between planted observation laws (Lemma 17).
* `Papers.arxiv_2011_11500.jointPlantedLaw_real_eq_avg`,
  `Papers.arxiv_2011_11500.one_sub_partialRecoveryProb_le_sum_overlapShell`,
  `Papers.arxiv_2011_11500.one_sub_exactRecoveryProb_ge_overlapShell`: planted-law
  conditional averaging and overlap-shell decomposition of MLE failure probability
  (Lemma 1).

## Source correspondence

* `appendix/useful_lemmas.tex`:
  * Lemma 9: `exists_gaussianReal_upper_tail_gt_unscaled`,
    `exists_gaussianReal_upper_tail_lt_unscaled_lhs`, `gaussianReal_tail_bounds_repaired`.
  * Lemma 11: `prob_le_prob_gt_add_prob_le`, `prob_lt_prob_gt_add_prob_le`.
  * Lemma 14: `tDelta`, `pBound`,
    `exists_fixedOverlapShell_reducedScore_tail_gt_pBound`,
    `exists_max_fixedOverlapShell_reducedScore_tail_gt_card_mul_pBound`,
    `exists_planted_reducedScore_lower_tail_gt_pBound`, `prob_reducedScore_ge_tDelta_le`,
    `prob_max_fixedOverlapShell_reducedScore_ge_tDelta_le`, `prob_planted_reducedScore_le_le`.
  * Lemma 17: `klDiv_obsLaw_ne_top`, `toReal_klDiv_obsLaw_eq`,
    `toReal_klDiv_obsLaw_le`.
* `sections/information_theoretic_bounds.tex` & `appendix/postponed_proofs_reloaded.tex`:
  * Lemma 1: `jointPlantedLaw_real_eq_avg`,
    `one_sub_partialRecoveryProb_le_sum_overlapShell`, `one_sub_exactRecoveryProb_ge_overlapShell`.

## Formalization notes

* In `appendix/useful_lemmas.tex` (Lemma 9, lines 1–7) of `arXiv:2011.11500v1`,
  both sides of the Gaussian tail bound omit the standard deviation factor $\sigma = \sqrt{v}$
  (and write $1/c^2$ rather than $(\sqrt{v}/c)^3$ on the left). Both unscaled inequalities fail
  (`exists_gaussianReal_upper_tail_gt_unscaled` at $v = 100, c = 2$, and
  `exists_gaussianReal_upper_tail_lt_unscaled_lhs` at $v = 1/100, c = 2$); the sharp repaired
  bracket is `gaussianReal_tail_bounds_repaired`.
* In `appendix/useful_lemmas.tex` (Lemma 14, lines 73–87), propagating the
  missing $\sigma = \sqrt{D(k')}$ factor omits $\sqrt{D(k')}$ from $p(k', \Delta)$, making all
  three stated bounds false (`exists_fixedOverlapShell_reducedScore_tail_gt_pBound`,
  `exists_max_fixedOverlapShell_reducedScore_tail_gt_card_mul_pBound`,
  `exists_planted_reducedScore_lower_tail_gt_pBound`); the repaired bounds carry the
  $\sqrt{D(k')}$ factor.
* In `appendix/useful_lemmas.tex` (Lemma 11, line 32), $\Pr(t \ge Y)$ is a
  variable-name slip for $\Pr(t \ge B)$, formalized cleanly in `prob_le_prob_gt_add_prob_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2011_11500

/-! ### 1. Gaussian Tail Erratum and Sharp Repair (Lemma 9) -/

/-- Counterexample refuting the unscaled upper bound in Lemma 9 at
$\mu = 0, v = 100, c = 2$: `(1 / c) * (2π)^{-1/2} * exp (-c^2 / (2v)) < P(X ≥ μ + c)`. -/
theorem exists_gaussianReal_upper_tail_gt_unscaled :
    ∃ (μ : ℝ) (v : ℝ≥0) (c : ℝ), 0 < v ∧ 0 < c ∧
      (1 / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) <
        (gaussianReal μ v).real (Set.Ici (μ + c)) := by
  refine ⟨0, 100, 2, by norm_num, by norm_num, ?_⟩
  have hv : (0 : ℝ≥0) < 100 := by norm_num
  rw [gaussianReal_real_Ici_eq_gaussianQ 0 hv 2]
  have hsqrt : Real.sqrt ((100 : ℝ≥0) : ℝ) = 10 := by
    rw [show ((100 : ℝ≥0) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, show (2 : ℝ) / 10 = 1 / 5 by norm_num]
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (1 / 5 : ℝ)
  have hrad : Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) < 21 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_pos : 0 < Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) + 1 / 5 := by positivity
  have hden_lt : Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) + 1 / 5 < 23 / 10 := by linarith
  have hcoef : (1 / 2 : ℝ) < 2 / (Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) + 1 / 5) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (1 / 5) := gaussianPDFReal_pos 0 1 (1 / 5) one_ne_zero
  have hpdf_eq : gaussianPDFReal 0 1 (1 / 5) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ) ^ 2 / (2 * ((100 : ℝ≥0) : ℝ))) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    norm_num
  have hmul : (1 / 2 : ℝ) * gaussianPDFReal 0 1 (1 / 5) <
      2 * gaussianPDFReal 0 1 (1 / 5) / (Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) + 1 / 5) := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hcoef hpdf_pos
  calc
    (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ) ^ 2 / (2 * ((100 : ℝ≥0) : ℝ)))
        = (1 / 2 : ℝ) * gaussianPDFReal 0 1 (1 / 5) := by rw [hpdf_eq, mul_assoc]
    _ < 2 * gaussianPDFReal 0 1 (1 / 5) / (Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4) + 1 / 5) := hmul
    _ < gaussianQ (1 / 5) := hbirn

/-- Counterexample refuting the unscaled lower bound in Lemma 9 at
$\mu = 0, v = 1/100, c = 2$: `P(X ≥ μ + c) < (1 / c - 1 / c^2) * (2π)^{-1/2} * exp (-c^2 / (2v))`.
-/
theorem exists_gaussianReal_upper_tail_lt_unscaled_lhs :
    ∃ (μ : ℝ) (v : ℝ≥0) (c : ℝ), 0 < v ∧ 0 < c ∧
      (gaussianReal μ v).real (Set.Ici (μ + c)) <
        (1 / c - 1 / c ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  refine ⟨0, (1 / 100 : ℝ≥0), 2, by norm_num, by norm_num, ?_⟩
  have hv : (0 : ℝ≥0) < (1 / 100 : ℝ≥0) := by norm_num
  rw [gaussianReal_real_Ici_eq_gaussianQ 0 hv 2]
  have hsqrt : Real.sqrt (((1 / 100 : ℝ≥0) : ℝ)) = 1 / 10 := by
    rw [show (((1 / 100 : ℝ≥0) : ℝ)) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, show (2 : ℝ) / (1 / 10) = 20 by norm_num]
  have hup := gaussianQ_lt_inv_mul_gaussianPDFReal (x := 20) (by norm_num)
  have hpdf_pos : 0 < gaussianPDFReal 0 1 20 := gaussianPDFReal_pos 0 1 20 one_ne_zero
  have hpdf_eq : gaussianPDFReal 0 1 20 =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(2 : ℝ) ^ 2 / (2 * (((1 / 100 : ℝ≥0) : ℝ)))) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    norm_num
  have hmul : (20 : ℝ)⁻¹ * gaussianPDFReal 0 1 20 <
      (1 / 2 - 1 / 2 ^ 2) * gaussianPDFReal 0 1 20 :=
    mul_lt_mul_of_pos_right (by norm_num) hpdf_pos
  calc
    gaussianQ 20 < (20 : ℝ)⁻¹ * gaussianPDFReal 0 1 20 := hup
    _ < (1 / 2 - 1 / 2 ^ 2) * gaussianPDFReal 0 1 20 := hmul
    _ = (1 / 2 - 1 / 2 ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(2 : ℝ) ^ 2 / (2 * (((1 / 100 : ℝ≥0) : ℝ)))) := by
        rw [hpdf_eq, mul_assoc]

/-- Repaired sharp Feller–Laplace tail bracket for `gaussianReal μ v` (`0 < v`, `0 < c`):
`(√v/c - (√v/c)^3) * (2π)^{-1/2} * exp (-c^2 / (2v)) ≤ P(X ≥ μ + c) ≤
(√v/c) * (2π)^{-1/2} * exp (-c^2 / (2v))`. -/
theorem gaussianReal_tail_bounds_repaired (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {c : ℝ} (hc : 0 < c) :
    ((Real.sqrt v / c) - (Real.sqrt v / c) ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-c ^ 2 / (2 * (v : ℝ))) ≤
      (gaussianReal μ v).real (Set.Ici (μ + c)) ∧
    (gaussianReal μ v).real (Set.Ici (μ + c)) ≤
      (Real.sqrt v / c) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / (2 * (v : ℝ))) := by
  have heq : (gaussianReal μ v).real (Set.Ici (μ + c)) =
      (gaussianReal μ v).real (Set.Ioi (μ + c)) := by
    rw [gaussianReal_real_Ici_eq_gaussianQ μ hv c, gaussianReal_real_Ioi_eq_gaussianQ μ hv c]
  rw [heq]
  exact ⟨gaussianReal_upper_tail_ge μ hv hc, gaussianReal_upper_tail_le μ hv hc⟩

/-! ### 2. Threshold Splitting (Lemma 11) -/

/-- Threshold-splitting inequality (Lemma 11): for any real functions `A, B` on
a finite measure space and any `t : ℝ`, `P(B ≤ A) ≤ P(t < A) + P(B ≤ t)`. -/
theorem prob_le_prob_gt_add_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A B : Ω → ℝ) (t : ℝ) :
    P.real {ω | B ω ≤ A ω} ≤ P.real {ω | t < A ω} + P.real {ω | B ω ≤ t} := by
  have hsub : {ω | B ω ≤ A ω} ⊆ {ω | t < A ω} ∪ {ω | B ω ≤ t} := by
    intro ω hω
    rcases lt_or_ge t (A ω) with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (hω.trans hle)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Strict-inequality threshold split (Lemma 11):
`P(B < A) ≤ P(t < A) + P(B ≤ t)`. -/
theorem prob_lt_prob_gt_add_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A B : Ω → ℝ) (t : ℝ) :
    P.real {ω | B ω < A ω} ≤ P.real {ω | t < A ω} + P.real {ω | B ω ≤ t} := by
  have hsub : {ω | B ω < A ω} ⊆ {ω | B ω ≤ A ω} := fun _ h ↦
    Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))
  exact (measureReal_mono hsub).trans (prob_le_prob_gt_add_prob_le A B t)

/-! ### 3. Gaussian Laws of Sub-Hypergraph Scores and Zero-Tie Probability -/

/-- `reducedScore d F · xHat` is measurable on `ObsVec p d`. -/
theorem measurable_reducedScore {p k : ℕ} (d : ℕ) (F : Finset (Fin p)) (xHat : Solution p k) :
    Measurable (fun Y : ObsVec p d ↦ reducedScore d F Y xHat) := by
  rw [funext fun Y ↦ reducedScore_def d F Y xHat]
  exact Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e

private lemma card_solutionEdges_filter_subset {p k : ℕ} (d : ℕ) {x : Solution p k}
    {F : Finset (Fin p)} (hF : F ⊆ x.nodes) :
    ((solutionEdges d x).filter fun e ↦ e.verts ⊆ F).card = Nat.choose F.card d := by
  rw [← Finset.card_powersetCard d F]
  refine Finset.card_bij (fun e _ ↦ e.verts) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_powersetCard.mpr ⟨he.2, e.card_verts⟩
  · intro e₁ _ e₂ _ h
    exact Hyperedge.ext h
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsF, hscard⟩
    refine ⟨Hyperedge.mkOfCard s hscard, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_solutionEdges_iff, Hyperedge.verts_mkOfCard]
      exact hsF.trans hF
    · rw [Hyperedge.verts_mkOfCard]
      exact hsF
    · exact Hyperedge.verts_mkOfCard s hscard

private lemma card_solutionEdges_filter_not_subset {p k : ℕ} (d : ℕ) {x : Solution p k}
    {F : Finset (Fin p)} (hF : F ⊆ x.nodes) :
    ((solutionEdges d x).filter fun e ↦ ¬ e.verts ⊆ F).card = edgeDiffCount k d F.card := by
  have hpart :
      ((solutionEdges d x).filter fun e ↦ e.verts ⊆ F).card +
        ((solutionEdges d x).filter fun e ↦ ¬ e.verts ⊆ F).card =
      (solutionEdges d x).card :=
    Finset.card_filter_add_card_filter_not _
  rw [card_solutionEdges, card_solutionEdges_filter_subset d hF] at hpart
  rw [edgeDiffCount_def]
  omega

private lemma choose_lt_choose_of_lt {m k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hmk : m < k) :
    Nat.choose m d < Nat.choose k d := by
  by_cases hdm : d ≤ m
  · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨d₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    change Nat.choose m (d₀ + 1) < Nat.choose (k₀ + 1) (d₀ + 1)
    have hpos : 0 < Nat.choose k₀ d₀ := Nat.choose_pos (by omega)
    have hle : Nat.choose m (d₀ + 1) ≤ Nat.choose k₀ (d₀ + 1) :=
      Nat.choose_le_choose _ (by omega)
    have hsucc : Nat.choose (k₀ + 1) (d₀ + 1) = Nat.choose k₀ d₀ + Nat.choose k₀ (d₀ + 1) := by
      simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ k₀ d₀
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos hdk

/-- For `1 ≤ d ≤ k` and `k' < k`, the edge difference count `edgeDiffCount k d k'` is positive. -/
theorem edgeDiffCount_pos {k d k' : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) :
    0 < edgeDiffCount k d k' := by
  rw [edgeDiffCount_def]
  have hlt := choose_lt_choose_of_lt hd hdk hk'
  omega

/-- Exact Gaussian law of the candidate score `subhypergraphScore d Y xHat` under `obsLaw d β x`:
$S(\hat{\mathbf{x}}) \sim \mathcal{N}(\beta \binom{\langle x, \hat{x} \rangle}{d}, \binom{k}{d})$.
-/
theorem hasLaw_subhypergraphScore {p k : ℕ} (d : ℕ) (β : ℝ) (x xHat : Solution p k) :
    HasLaw (fun Y : ObsVec p d ↦ subhypergraphScore d Y xHat)
      (gaussianReal (β * (Nat.choose (solutionOverlap x xHat) d : ℝ)) (Nat.choose k d))
      (obsLaw d β x) where
  aemeasurable := (measurable_subhypergraphScore d xHat).aemeasurable
  map_eq := by
    rw [obsLaw_def, funext fun Y ↦ subhypergraphScore_def d Y xHat,
      gaussianReal_conv_pi (solutionEdges d xHat)
        (fun e ↦ if e ∈ solutionEdges d x then β else 0) (fun _ ↦ 1)]
    congr 1
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
        Finset.sum_const, card_inter_solutionEdges, nsmul_eq_mul, mul_comm]
    · simp only [Finset.sum_const, card_solutionEdges, nsmul_eq_mul, mul_one]

/-- Exact Gaussian law of the reduced score `reducedScore d F Y xHat` for any
`xHat ∈ fixedOverlapShell x F` under `obsLaw d β x`:
$S^{-F}(\hat{\mathbf{x}}) \sim \mathcal{N}(0, D(|F|))$. -/
theorem hasLaw_reducedScore_of_mem_fixedOverlapShell {p k : ℕ} (d : ℕ) (β : ℝ)
    {x xHat : Solution p k} {F : Finset (Fin p)} (hxHat : xHat ∈ fixedOverlapShell x F) :
    HasLaw (fun Y : ObsVec p d ↦ reducedScore d F Y xHat)
      (gaussianReal 0 (edgeDiffCount k d F.card)) (obsLaw d β x) where
  aemeasurable := (measurable_reducedScore d F xHat).aemeasurable
  map_eq := by
    have hinter : x.nodes ∩ xHat.nodes = F := mem_fixedOverlapShell_iff.mp hxHat
    have hFxHat : F ⊆ xHat.nodes := hinter ▸ Finset.inter_subset_right
    rw [obsLaw_def, funext fun Y ↦ reducedScore_def d F Y xHat,
      gaussianReal_conv_pi ((solutionEdges d xHat).filter fun e ↦ ¬ e.verts ⊆ F)
        (fun e ↦ if e ∈ solutionEdges d x then β else 0) (fun _ ↦ 1)]
    congr 1
    · refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_filter, mem_solutionEdges_iff] at he
      have hnot : e ∉ solutionEdges d x := by
        intro hex
        rw [mem_solutionEdges_iff] at hex
        apply he.2
        rw [← hinter]
        exact Finset.subset_inter hex he.1
      simp [hnot]
    · simp only [Finset.sum_const, card_solutionEdges_filter_not_subset d hFxHat, nsmul_eq_mul,
        mul_one]

/-- Exact Gaussian law of the planted reduced score `reducedScore d F Y x` for `F ⊆ x.nodes`:
$S^{-F}(\mathbf{x}) \sim \mathcal{N}(D(|F|)\beta, D(|F|))$. -/
theorem hasLaw_reducedScore_planted {p k : ℕ} (d : ℕ) (β : ℝ) {x : Solution p k}
    {F : Finset (Fin p)} (hF : F ⊆ x.nodes) :
    HasLaw (fun Y : ObsVec p d ↦ reducedScore d F Y x)
      (gaussianReal ((edgeDiffCount k d F.card : ℝ) * β) (edgeDiffCount k d F.card))
      (obsLaw d β x) where
  aemeasurable := (measurable_reducedScore d F x).aemeasurable
  map_eq := by
    rw [obsLaw_def, funext fun Y ↦ reducedScore_def d F Y x,
      gaussianReal_conv_pi ((solutionEdges d x).filter fun e ↦ ¬ e.verts ⊆ F)
        (fun e ↦ if e ∈ solutionEdges d x then β else 0) (fun _ ↦ 1)]
    congr 1
    · have hsum : ∑ e ∈ (solutionEdges d x).filter (fun e ↦ ¬ e.verts ⊆ F),
          (if e ∈ solutionEdges d x then β else 0) =
          ∑ _e ∈ (solutionEdges d x).filter (fun e ↦ ¬ e.verts ⊆ F), β := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        simp [he.1]
      rw [hsum, Finset.sum_const, card_solutionEdges_filter_not_subset d hF, nsmul_eq_mul]
    · simp only [Finset.sum_const, card_solutionEdges_filter_not_subset d hF, nsmul_eq_mul,
        mul_one]

private lemma subhypergraphScore_eq_shared_add_reducedScore {p k : ℕ} (d : ℕ) (Y : ObsVec p d)
    {z : Solution p k} {F : Finset (Fin p)} (hF : F ⊆ z.nodes) :
    subhypergraphScore d Y z =
      (∑ e ∈ Finset.univ.filter (fun e : Hyperedge p d ↦ e.verts ⊆ F), Y e) +
        reducedScore d F Y z := by
  rw [subhypergraphScore_def, reducedScore_def,
    ← Finset.sum_filter_add_sum_filter_not (solutionEdges d z) (fun e ↦ e.verts ⊆ F) Y]
  congr 2
  ext e
  simp only [Finset.mem_filter, mem_solutionEdges_iff, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hF, h⟩⟩

/-- Shared-edge cancellation for `xHat ∈ fixedOverlapShell x F`:
$S(\mathbf{x}) < S(\hat{\mathbf{x}}) \iff S^{-F}(\mathbf{x}) < S^{-F}(\hat{\mathbf{x}})$. -/
theorem subhypergraphScore_lt_iff_reducedScore_lt {p k : ℕ} (d : ℕ) (Y : ObsVec p d)
    {x xHat : Solution p k} {F : Finset (Fin p)} (hxHat : xHat ∈ fixedOverlapShell x F) :
    subhypergraphScore d Y x < subhypergraphScore d Y xHat ↔
      reducedScore d F Y x < reducedScore d F Y xHat := by
  have hinter : x.nodes ∩ xHat.nodes = F := mem_fixedOverlapShell_iff.mp hxHat
  have hFx : F ⊆ x.nodes := hinter ▸ Finset.inter_subset_left
  have hFxHat : F ⊆ xHat.nodes := hinter ▸ Finset.inter_subset_right
  rw [subhypergraphScore_eq_shared_add_reducedScore d Y hFx,
    subhypergraphScore_eq_shared_add_reducedScore d Y hFxHat]
  exact add_lt_add_iff_left _

/-- Distinct candidate solutions `xHat ≠ x` never tie with `x` almost surely under `obsLaw d β x`
whenever `1 ≤ d ≤ k`. -/
theorem obsLaw_subhypergraphScore_eq_zero {p k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (β : ℝ)
    {x xHat : Solution p k} (hne : xHat ≠ x) :
    obsLaw d β x {Y | subhypergraphScore d Y xHat = subhypergraphScore d Y x} = 0 := by
  let S_pos := solutionEdges d xHat \ solutionEdges d x
  let S_neg := solutionEdges d x \ solutionEdges d xHat
  let S_sym := S_pos ∪ S_neg
  have hdisj : Disjoint S_pos S_neg := disjoint_sdiff_sdiff
  let μe : Hyperedge p d → ℝ := fun e ↦ if e ∈ solutionEdges d x then β else 0
  let X : Hyperedge p d → ObsVec p d → ℝ := fun e Y ↦ if e ∈ S_pos then Y e else -Y e
  let P : Measure (ObsVec p d) := obsLaw d β x
  have h_indep_coord : iIndepFun (fun e (Y : ObsVec p d) ↦ Y e) P := by
    rw [show P = Measure.pi fun e : Hyperedge p d ↦ gaussianReal (μe e) 1 from obsLaw_def d β x]
    exact iIndepFun_pi (X := fun _ (r : ℝ) ↦ r) (fun _ ↦ aemeasurable_id)
  have hg_meas : ∀ e : Hyperedge p d, Measurable (fun r : ℝ ↦ if e ∈ S_pos then r else -r) := by
    intro e
    by_cases h : e ∈ S_pos
    · simp only [h, ↓reduceIte]
      exact measurable_id
    · simp only [h, ↓reduceIte]
      exact measurable_neg
  have h_indep : iIndepFun X P := by
    have h := h_indep_coord.comp (fun e r ↦ if e ∈ S_pos then r else -r) hg_meas
    refine h.congr fun e ↦ Eventually.of_forall fun Y ↦ ?_
    rfl
  have hX_law : ∀ e ∈ S_sym,
      HasLaw (X e) (gaussianReal (if e ∈ S_pos then μe e else -μe e) 1) P := by
    intro e _
    have heval : HasLaw (fun Y : ObsVec p d ↦ Y e) (gaussianReal (μe e) 1) P :=
      { aemeasurable := (measurable_pi_apply e).aemeasurable
        map_eq := by
          rw [show P = Measure.pi fun e' : Hyperedge p d ↦ gaussianReal (μe e') 1 from
            obsLaw_def d β x]
          exact (measurePreserving_eval _ e).map_eq }
    by_cases he : e ∈ S_pos
    · simp only [he, ↓reduceIte]
      have hX_eq : X e = fun Y : ObsVec p d ↦ Y e := funext fun Y ↦ by simp [X, he]
      rw [hX_eq]
      exact heval
    · simp only [he, ↓reduceIte]
      have hX_eq : X e = Neg.neg ∘ (fun Y : ObsVec p d ↦ Y e) := by
        funext Y
        simp [X, he]
      rw [hX_eq]
      exact
        { aemeasurable := measurable_neg.comp_aemeasurable heval.aemeasurable
          map_eq := by
            have hcomp : Measure.map (Neg.neg ∘ fun Y : ObsVec p d ↦ Y e) P =
                Measure.map Neg.neg (Measure.map (fun Y : ObsVec p d ↦ Y e) P) :=
              (Measure.map_map measurable_neg (measurable_pi_apply e)).symm
            rw [hcomp, heval.map_eq, gaussianReal_map_neg] }
  have hsum_eq : ∀ Y : ObsVec p d,
      ∑ e ∈ S_sym, X e Y = subhypergraphScore d Y xHat - subhypergraphScore d Y x := by
    intro Y
    rw [Finset.sum_union hdisj]
    have h1 : ∑ e ∈ S_pos, X e Y = ∑ e ∈ S_pos, Y e :=
      Finset.sum_congr rfl fun e he ↦ by simp [X, he]
    have h2 : ∑ e ∈ S_neg, X e Y = -(∑ e ∈ S_neg, Y e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot : e ∉ S_pos := Finset.disjoint_right.mp hdisj he
      simp [X, hnot]
    rw [h1, h2, ← sub_eq_add_neg, subhypergraphScore_def, subhypergraphScore_def]
    have hdisj1 : Disjoint (solutionEdges d xHat \ solutionEdges d x)
        (solutionEdges d xHat ∩ solutionEdges d x) :=
      Finset.disjoint_left.mpr fun e he1 he2 ↦
        (Finset.mem_sdiff.mp he1).2 (Finset.mem_inter.mp he2).2
    have hdisj2 : Disjoint (solutionEdges d x \ solutionEdges d xHat)
        (solutionEdges d x ∩ solutionEdges d xHat) :=
      Finset.disjoint_left.mpr fun e he1 he2 ↦
        (Finset.mem_sdiff.mp he1).2 (Finset.mem_inter.mp he2).2
    have hs1 : ∑ e ∈ solutionEdges d xHat \ solutionEdges d x, Y e +
        ∑ e ∈ solutionEdges d xHat ∩ solutionEdges d x, Y e = ∑ e ∈ solutionEdges d xHat, Y e := by
      rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
    have hs2 : ∑ e ∈ solutionEdges d x \ solutionEdges d xHat, Y e +
        ∑ e ∈ solutionEdges d x ∩ solutionEdges d xHat, Y e = ∑ e ∈ solutionEdges d x, Y e := by
      rw [← Finset.sum_union hdisj2, Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at hs1
    linarith
  have hmap := gaussianReal_sum_of_iIndepFun h_indep S_sym hX_law
  have hfun_eq : (fun Y : ObsVec p d ↦ ∑ e ∈ S_sym, X e Y) =
      fun Y ↦ subhypergraphScore d Y xHat - subhypergraphScore d Y x := funext hsum_eq
  rw [hfun_eq] at hmap
  have h_ov_lt : solutionOverlap x xHat < k := by
    have hle := solutionOverlap_le x xHat
    have hne_k : solutionOverlap x xHat ≠ k := by
      intro heq
      exact hne ((solutionOverlap_eq_self_iff x xHat).mp heq).symm
    omega
  have h_choose_lt : Nat.choose (solutionOverlap x xHat) d < Nat.choose k d :=
    choose_lt_choose_of_lt hd hdk h_ov_lt
  have hS_neg_pos : 0 < S_neg.card := by
    change 0 < (solutionEdges d x \ solutionEdges d xHat).card
    rw [card_sdiff_solutionEdges]
    omega
  have hS_sym_pos : 0 < S_sym.card :=
    lt_of_lt_of_le hS_neg_pos (Finset.card_le_card Finset.subset_union_right)
  have hV_ne : (∑ e ∈ S_sym, (1 : ℝ≥0)) ≠ 0 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ne_eq, Nat.cast_eq_zero]
    exact hS_sym_pos.ne'
  have : NullSingletonClass (gaussianReal (∑ e ∈ S_sym, if e ∈ S_pos then μe e else -μe e)
      (∑ e ∈ S_sym, (1 : ℝ≥0))) :=
    nullSingletonClass_gaussianReal hV_ne
  have hdiff_meas : Measurable (fun Y : ObsVec p d ↦
      subhypergraphScore d Y xHat - subhypergraphScore d Y x) :=
    (measurable_subhypergraphScore d xHat).sub (measurable_subhypergraphScore d x)
  have hset_eq : {Y : ObsVec p d | subhypergraphScore d Y xHat = subhypergraphScore d Y x} =
      (fun Y : ObsVec p d ↦ subhypergraphScore d Y xHat - subhypergraphScore d Y x) ⁻¹' {0} := by
    ext Y
    simp [sub_eq_zero]
  change P {Y | subhypergraphScore d Y xHat = subhypergraphScore d Y x} = 0
  rw [hset_eq, ← Measure.map_apply hdiff_meas (measurableSet_singleton 0), hmap, measure_singleton]

/-! ### 4. Concentration Bounds (Lemma 14) -/

/-- Deviation threshold $t_\Delta \coloneqq \sqrt{2 \Delta \log p}$
(Lemma 14). -/
def tDelta (p : ℕ) (Δ : ℝ) : ℝ :=
  Real.sqrt (2 * Δ * Real.log p)

theorem tDelta_def (p : ℕ) (Δ : ℝ) :
    tDelta p Δ = Real.sqrt (2 * Δ * Real.log p) := by
  rfl

/-- Unscaled concentration function
$p(k', \Delta) \coloneqq (1 / p)^{\Delta / D(k')} / \sqrt{4 \pi \Delta \log p}$
(Lemma 14). -/
def pBound (p k d k' : ℕ) (Δ : ℝ) : ℝ :=
  (1 / (p : ℝ)) ^ (Δ / (edgeDiffCount k d k' : ℝ)) / Real.sqrt (4 * Real.pi * Δ * Real.log p)

theorem pBound_def (p k d k' : ℕ) (Δ : ℝ) :
    pBound p k d k' Δ =
      (1 / (p : ℝ)) ^ (Δ / (edgeDiffCount k d k' : ℝ)) /
        Real.sqrt (4 * Real.pi * Δ * Real.log p) := by
  rfl

private lemma sqrt_edgeDiff_mul_pBound_eq {p k d k' : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hk' : k' < k) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.sqrt (edgeDiffCount k d k') / tDelta p Δ) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(tDelta p Δ) ^ 2 / (2 * (edgeDiffCount k d k' : ℝ))) =
      Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hD_pos : (0 : ℝ) < edgeDiffCount k d k' := by exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have ht_pos : 0 < tDelta p Δ := by rw [tDelta_def]; positivity
  have ht_sq : (tDelta p Δ) ^ 2 = 2 * Δ * Real.log p := by
    rw [tDelta_def, Real.sq_sqrt (by positivity)]
  have hexp_eq : Real.exp (-(tDelta p Δ) ^ 2 / (2 * (edgeDiffCount k d k' : ℝ))) =
      (1 / (p : ℝ)) ^ (Δ / (edgeDiffCount k d k' : ℝ)) := by
    rw [ht_sq, Real.rpow_def_of_pos (div_pos one_pos hp_pos), one_div, Real.log_inv]
    congr 1
    field_simp [hD_pos.ne']
  have hden_eq : tDelta p Δ * Real.sqrt (2 * Real.pi) =
      Real.sqrt (4 * Real.pi * Δ * Real.log p) := by
    rw [tDelta_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hexp_eq, pBound_def, ← hden_eq]
  field_simp

private lemma birnbaum_lower_bound_gt_pBound {p : ℕ} (hp : 4 ≤ p) :
    pBound p 3 2 0 1 < (gaussianReal 0 3).real (Set.Ici (tDelta p 1)) := by
  have hp2 : 2 ≤ p := by omega
  have hlog4 : 4 / 3 < Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have hlog_lb : 4 / 3 < Real.log p :=
    hlog4.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have hlog_pos : 0 < Real.log p := by linarith
  have hD : edgeDiffCount 3 2 0 = 3 := by
    rw [edgeDiffCount_def]
    decide
  have ht_pos : 0 < tDelta p 1 := by
    rw [tDelta_def]
    positivity
  set z : ℝ := tDelta p 1 / Real.sqrt 3
  have hz_pos : 0 < z := div_pos ht_pos (Real.sqrt_pos.mpr (by norm_num))
  have hz_sq : z ^ 2 = 2 * Real.log p / 3 := by
    dsimp only [z]
    rw [div_pow, tDelta_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    ring
  have hz_sq_lb : 8 / 9 < z ^ 2 := by linarith
  have htail : (gaussianReal 0 3).real (Set.Ici (tDelta p 1)) = gaussianQ z := by
    have hv : (0 : ℝ≥0) < 3 := by norm_num
    simpa [zero_add] using gaussianReal_real_Ici_eq_gaussianQ 0 hv (tDelta p 1)
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ z
  have hpBound_eq : pBound p 3 2 0 1 = gaussianPDFReal 0 1 z / (z * Real.sqrt 3) := by
    have hprod_sqrt : Real.sqrt (4 * Real.pi * 1 * Real.log p) =
        z * Real.sqrt 3 * Real.sqrt (2 * Real.pi) := by
      rw [show z * Real.sqrt 3 = tDelta p 1 by
        dsimp only [z]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']]
      rw [tDelta_def, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hexp_eq : Real.exp (-z ^ 2 / 2) = (1 / (p : ℝ)) ^ (1 / (3 : ℝ)) := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [hz_sq, Real.rpow_def_of_pos (div_pos one_pos hp_pos), one_div, Real.log_inv]
      congr 1
      ring
    rw [pBound_def, hD, Nat.cast_ofNat, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring, hexp_eq, hprod_sqrt]
    field_simp
  have hsqrt3_ub : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_lb : 3 / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcoef_pos : 0 < 2 * Real.sqrt 3 - 1 := by linarith
  have hrad_lt : Real.sqrt (z ^ 2 + 4) < (2 * Real.sqrt 3 - 1) * z := by
    rw [Real.sqrt_lt' (mul_pos hcoef_pos hz_pos)]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul_sq : ((2 * Real.sqrt 3 - 1) * z) ^ 2 - (z ^ 2 + 4) =
        (12 - 4 * Real.sqrt 3) * z ^ 2 - 4 := by
      linear_combination (4 * z ^ 2) * hsq3
    have hfac_lb : 5 < 12 - 4 * Real.sqrt 3 := by linarith
    have hprod_lb : 40 / 9 < (12 - 4 * Real.sqrt 3) * z ^ 2 := by nlinarith
    linarith
  have hden_pos : 0 < Real.sqrt (z ^ 2 + 4) + z := by positivity
  have hinv_le : 1 / (z * Real.sqrt 3) ≤ 2 / (Real.sqrt (z ^ 2 + 4) + z) := by
    rw [div_le_div_iff₀ (mul_pos hz_pos (by positivity)) hden_pos]
    linarith
  have hpdf_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hmul_le : gaussianPDFReal 0 1 z / (z * Real.sqrt 3) ≤
      2 * gaussianPDFReal 0 1 z / (Real.sqrt (z ^ 2 + 4) + z) := by
    calc
      gaussianPDFReal 0 1 z / (z * Real.sqrt 3)
          = gaussianPDFReal 0 1 z * (1 / (z * Real.sqrt 3)) := by ring
      _ ≤ gaussianPDFReal 0 1 z * (2 / (Real.sqrt (z ^ 2 + 4) + z)) :=
          mul_le_mul_of_nonneg_left hinv_le hpdf_pos.le
      _ = 2 * gaussianPDFReal 0 1 z / (Real.sqrt (z ^ 2 + 4) + z) := by ring
  rw [htail, hpBound_eq]
  exact hmul_le.trans_lt hbirn

/-- Counterexample refuting Eq. (28) in
Lemma 14 for a genuine shell candidate `xHat ∈ fixedOverlapShell x F`
at `p = 6, k = 3, d = 2, k' = 0, Δ = 1, β = 0, F = ∅`. -/
theorem exists_fixedOverlapShell_reducedScore_tail_gt_pBound :
    ∃ (p k d k' : ℕ) (Δ β : ℝ) (x xHat : Solution p k) (F : Finset (Fin p)),
      2 ≤ p ∧ 1 ≤ d ∧ d ≤ k ∧ k' < k ∧ 0 < Δ ∧ 0 ≤ β ∧ F ⊆ x.nodes ∧ F.card = k' ∧
        xHat ∈ fixedOverlapShell x F ∧
        pBound p k d k' Δ < (obsLaw d β x).real {Y | tDelta p Δ ≤ reducedScore d F Y xHat} := by
  let x : Solution 6 3 := Solution.mkOfCard {(0 : Fin 6), 1, 2} (by decide)
  let xHat : Solution 6 3 := Solution.mkOfCard {(3 : Fin 6), 4, 5} (by decide)
  have hxHat : xHat ∈ fixedOverlapShell x ∅ := by
    rw [mem_fixedOverlapShell_iff, Solution.nodes_mkOfCard, Solution.nodes_mkOfCard]
    decide
  refine ⟨6, 3, 2, 0, 1, 0, x, xHat, ∅, by omega, by omega, by omega, by omega, by norm_num,
    le_rfl, Finset.empty_subset _, rfl, hxHat, ?_⟩
  have hlaw := hasLaw_reducedScore_of_mem_fixedOverlapShell (p := 6) (k := 3) 2 0 hxHat
  have hD : edgeDiffCount 3 2 0 = 3 := by rw [edgeDiffCount_def]; decide
  rw [Finset.card_empty, hD] at hlaw
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ tDelta 6 1 ≤ r) measurableSet_Ici]
  exact birnbaum_lower_bound_gt_pBound (p := 6) (by omega)

/-- Counterexample refuting Eq. (29) in
Lemma 14 at `p = 6, k = 3, d = 2, k' = 0, Δ = 1, β = 0, F = ∅`,
where `|(fixedOverlapShell x ∅)| = 1`. -/
theorem exists_max_fixedOverlapShell_reducedScore_tail_gt_card_mul_pBound :
    ∃ (p k d k' : ℕ) (Δ β : ℝ) (x : Solution p k) (F : Finset (Fin p)),
      2 ≤ p ∧ 1 ≤ d ∧ d ≤ k ∧ k' < k ∧ 0 < Δ ∧ 0 ≤ β ∧ F ⊆ x.nodes ∧ F.card = k' ∧
        ((fixedOverlapShell x F).card : ℝ) * pBound p k d k' Δ <
          (obsLaw d β x).real
            {Y | ∃ xHat ∈ fixedOverlapShell x F, tDelta p Δ ≤ reducedScore d F Y xHat} := by
  let x : Solution 6 3 := Solution.mkOfCard {(0 : Fin 6), 1, 2} (by decide)
  let xHat : Solution 6 3 := Solution.mkOfCard {(3 : Fin 6), 4, 5} (by decide)
  have hxHat : xHat ∈ fixedOverlapShell x ∅ := by
    rw [mem_fixedOverlapShell_iff, Solution.nodes_mkOfCard, Solution.nodes_mkOfCard]
    decide
  have hshell : fixedOverlapShell x ∅ = {xHat} := by
    ext y
    rw [Finset.mem_singleton, mem_fixedOverlapShell_iff, Solution.ext_iff,
      Solution.nodes_mkOfCard, Solution.nodes_mkOfCard]
    constructor
    · intro hinter
      refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by simp [y.card_nodes])
      have hi_not : i ∉ ({(0 : Fin 6), 1, 2} : Finset (Fin 6)) := by
        intro hmem
        have h : i ∈ ({(0 : Fin 6), 1, 2} : Finset (Fin 6)) ∩ y.nodes :=
          Finset.mem_inter.mpr ⟨hmem, hi⟩
        rw [hinter] at h
        exact Finset.notMem_empty i h
      fin_cases i <;> simp_all
    · intro hy
      rw [hy]
      decide
  refine ⟨6, 3, 2, 0, 1, 0, x, ∅, by omega, by omega, by omega, by omega, by norm_num, le_rfl,
    Finset.empty_subset _, rfl, ?_⟩
  have hcard : (fixedOverlapShell x ∅).card = 1 := by rw [hshell, Finset.card_singleton]
  have hevent :
      {Y : ObsVec 6 2 | ∃ xHat' ∈ fixedOverlapShell x ∅, tDelta 6 1 ≤ reducedScore 2 ∅ Y xHat'} =
        {Y : ObsVec 6 2 | tDelta 6 1 ≤ reducedScore 2 ∅ Y xHat} := by
    ext Y
    simp [hshell]
  rw [hcard, Nat.cast_one, one_mul, hevent]
  have hlaw := hasLaw_reducedScore_of_mem_fixedOverlapShell (p := 6) (k := 3) 2 0 hxHat
  have hD : edgeDiffCount 3 2 0 = 3 := by rw [edgeDiffCount_def]; decide
  rw [Finset.card_empty, hD] at hlaw
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ tDelta 6 1 ≤ r) measurableSet_Ici]
  exact birnbaum_lower_bound_gt_pBound (p := 6) (by omega)

/-- Counterexample refuting Eq. (30) in Lemma 14
at `p = 4, k = 3, d = 2, k' = 0, Δ = 1, β = 0, F = ∅`. -/
theorem exists_planted_reducedScore_lower_tail_gt_pBound :
    ∃ (p k d k' : ℕ) (Δ β : ℝ) (x : Solution p k) (F : Finset (Fin p)),
      2 ≤ p ∧ 1 ≤ d ∧ d ≤ k ∧ k' < k ∧ 0 < Δ ∧ 0 ≤ β ∧ F ⊆ x.nodes ∧ F.card = k' ∧
        pBound p k d k' Δ <
          (obsLaw d β x).real {Y | reducedScore d F Y x < (edgeDiffCount k d k' : ℝ) * β -
            tDelta p Δ} := by
  let x : Solution 4 3 := Solution.mkOfCard {(0 : Fin 4), 1, 2} (by decide)
  refine ⟨4, 3, 2, 0, 1, 0, x, ∅, by omega, by omega, by omega, by omega, by norm_num, le_rfl,
    Finset.empty_subset _, rfl, ?_⟩
  have hlaw := hasLaw_reducedScore_planted (p := 4) (k := 3) 2 0 (Finset.empty_subset x.nodes)
  have hD : edgeDiffCount 3 2 0 = 3 := by rw [edgeDiffCount_def]; decide
  rw [Finset.card_empty, hD, Nat.cast_ofNat, mul_zero] at hlaw
  rw [mul_zero, zero_sub]
  have hset : {r : ℝ | r < -tDelta 4 1} = Set.Iio (-tDelta 4 1) := rfl
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ r < -tDelta 4 1) measurableSet_Iio, hset,
    Nat.cast_ofNat]
  have hv : (0 : ℝ≥0) < 3 := by norm_num
  have hsymm : (gaussianReal 0 3).real (Set.Iio (-tDelta 4 1)) =
      (gaussianReal 0 3).real (Set.Ici (tDelta 4 1)) := by
    have h1 := gaussianReal_real_Iio_eq_gaussianQ 0 hv (tDelta 4 1)
    have h2 := gaussianReal_real_Ici_eq_gaussianQ 0 hv (tDelta 4 1)
    simp only [zero_sub, zero_add] at h1 h2
    rw [h1, h2]
  rw [hsymm]
  exact birnbaum_lower_bound_gt_pBound (p := 4) (by omega)

/-- Repaired upper-tail concentration bound for a single candidate `xHat ∈ fixedOverlapShell x F`
(Lemma 14):
`P(S^{-F}(xHat) ≥ t_Δ) ≤ √D(k') * p(k', Δ)`. -/
theorem prob_reducedScore_ge_tDelta_le {p k d k' : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hk' : k' < k) {Δ : ℝ} (hΔ : 0 < Δ) (β : ℝ) {x xHat : Solution p k}
    {F : Finset (Fin p)} (hFcard : F.card = k') (hxHat : xHat ∈ fixedOverlapShell x F) :
    (obsLaw d β x).real {Y | tDelta p Δ ≤ reducedScore d F Y xHat} ≤
      Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ := by
  have hlaw := hasLaw_reducedScore_of_mem_fixedOverlapShell d β hxHat
  rw [hFcard] at hlaw
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ tDelta p Δ ≤ r) measurableSet_Ici]
  have hv : (0 : ℝ≥0) < edgeDiffCount k d k' := by
    exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have ht_pos : 0 < tDelta p Δ := by
    rw [tDelta_def]
    positivity
  have hIci : (gaussianReal 0 (edgeDiffCount k d k')).real {r : ℝ | tDelta p Δ ≤ r} =
      (gaussianReal 0 (edgeDiffCount k d k')).real (Set.Ioi (0 + tDelta p Δ)) := by
    have hset : {r : ℝ | tDelta p Δ ≤ r} = Set.Ici (0 + tDelta p Δ) := by
      ext r
      simp [Set.mem_Ici]
    rw [hset, gaussianReal_real_Ici_eq_gaussianQ 0 hv (tDelta p Δ),
      gaussianReal_real_Ioi_eq_gaussianQ 0 hv (tDelta p Δ)]
  rw [hIci]
  exact (gaussianReal_upper_tail_le 0 hv ht_pos).trans_eq
    (sqrt_edgeDiff_mul_pBound_eq hp hd hdk hk' hΔ)

/-- Repaired union bound over `fixedOverlapShell x F` (Lemma 14):
`P(∃ xHat ∈ S_{k'}^F(x), S^{-F}(xHat) ≥ t_Δ) ≤ |S_{k'}^F(x)| * √D(k') * p(k', Δ)`. -/
theorem prob_max_fixedOverlapShell_reducedScore_ge_tDelta_le {p k d k' : ℕ} (hp : 2 ≤ p)
    (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) {Δ : ℝ} (hΔ : 0 < Δ) (β : ℝ)
    (x : Solution p k) {F : Finset (Fin p)} (hFcard : F.card = k') :
    (obsLaw d β x).real
        {Y | ∃ xHat ∈ fixedOverlapShell x F, tDelta p Δ ≤ reducedScore d F Y xHat} ≤
      ((fixedOverlapShell x F).card : ℝ) *
        (Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ) := by
  have hset : {Y : ObsVec p d |
      ∃ xHat ∈ fixedOverlapShell x F, tDelta p Δ ≤ reducedScore d F Y xHat} =
      ⋃ xHat ∈ fixedOverlapShell x F, {Y | tDelta p Δ ≤ reducedScore d F Y xHat} := by
    ext Y
    simp
  rw [hset]
  have h_ub := measureReal_biUnion_finset_le (μ := obsLaw d β x) (fixedOverlapShell x F)
    fun xHat ↦ {Y | tDelta p Δ ≤ reducedScore d F Y xHat}
  refine h_ub.trans ?_
  calc
    ∑ xHat ∈ fixedOverlapShell x F,
        (obsLaw d β x).real {Y | tDelta p Δ ≤ reducedScore d F Y xHat}
        ≤ ∑ _xHat ∈ fixedOverlapShell x F,
            Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ :=
      Finset.sum_le_sum fun xHat hxHat ↦
        prob_reducedScore_ge_tDelta_le hp hd hdk hk' hΔ β hFcard hxHat
    _ = ((fixedOverlapShell x F).card : ℝ) *
          (Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ) := by
      simp [nsmul_eq_mul]

/-- Repaired lower-tail concentration bound for the planted reduced score
(Lemma 14):
`P(S^{-F}(x) ≤ D(k')β - t_Δ) ≤ √D(k') * p(k', Δ)`. -/
theorem prob_planted_reducedScore_le_le {p k d k' : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hk' : k' < k) {Δ : ℝ} (hΔ : 0 < Δ) (β : ℝ) (x : Solution p k)
    {F : Finset (Fin p)} (hF : F ⊆ x.nodes) (hFcard : F.card = k') :
    (obsLaw d β x).real
        {Y | reducedScore d F Y x ≤ (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ} ≤
      Real.sqrt (edgeDiffCount k d k') * pBound p k d k' Δ := by
  have hlaw := hasLaw_reducedScore_planted d β hF
  rw [hFcard] at hlaw
  rw [hlaw.measureReal_eq (p := fun r : ℝ ↦ r ≤ (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ)
    measurableSet_Iic]
  have hv : (0 : ℝ≥0) < edgeDiffCount k d k' := by
    exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have ht_pos : 0 < tDelta p Δ := by
    rw [tDelta_def]
    positivity
  have hIic : (gaussianReal ((edgeDiffCount k d k' : ℝ) * β) (edgeDiffCount k d k')).real
        {r : ℝ | r ≤ (edgeDiffCount k d k' : ℝ) * β - tDelta p Δ} =
      (gaussianReal ((edgeDiffCount k d k' : ℝ) * β) (edgeDiffCount k d k')).real
        (Set.Iio ((edgeDiffCount k d k' : ℝ) * β - tDelta p Δ)) :=
    (gaussianReal_real_Iic_eq_gaussianQ _ hv (tDelta p Δ)).trans
      (gaussianReal_real_Iio_eq_gaussianQ _ hv (tDelta p Δ)).symm
  rw [hIic]
  exact (gaussianReal_lower_tail_le _ hv ht_pos).trans_eq
    (sqrt_edgeDiff_mul_pBound_eq hp hd hdk hk' hΔ)

/-! ### 5. Kullback–Leibler Divergence (Lemma 17) -/

/-- Relative entropy between any two observation laws `obsLaw d β x₁` and `obsLaw d β x₂` is
finite (Lemma 17). -/
theorem klDiv_obsLaw_ne_top {p k : ℕ} (d : ℕ) (β : ℝ) (x₁ x₂ : Solution p k) :
    InformationTheory.klDiv (obsLaw d β x₁) (obsLaw d β x₂) ≠ ∞ := by
  rw [obsLaw_def, obsLaw_def]
  exact InformationTheory.klDiv_pi_gaussianReal_ne_top _ _
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)

/-- Exact closed form for the Kullback–Leibler divergence between `obsLaw d β x₁` and
`obsLaw d β x₂` (Lemma 17):
$D(P_{\mathbf{x}_1} \| P_{\mathbf{x}_2}) = \beta^2 (\binom{k}{d} - \binom{\langle x_1, x_2
\rangle}{d})$. -/
theorem toReal_klDiv_obsLaw_eq {p k : ℕ} (d : ℕ) (β : ℝ) (x₁ x₂ : Solution p k) :
    (InformationTheory.klDiv (obsLaw d β x₁) (obsLaw d β x₂)).toReal =
      β ^ 2 * ((Nat.choose k d : ℝ) - (Nat.choose (solutionOverlap x₁ x₂) d : ℝ)) := by
  rw [obsLaw_def, obsLaw_def, InformationTheory.toReal_klDiv_pi_gaussianReal _ _
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
  have hterm : ∀ e : Hyperedge p d,
      Real.log (((1 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ)) +
          (((1 : ℝ≥0) : ℝ) +
            ((if e ∈ solutionEdges d x₁ then β else 0) -
              (if e ∈ solutionEdges d x₂ then β else 0)) ^ 2) /
            ((1 : ℝ≥0) : ℝ) - 1 =
        if e ∈ (solutionEdges d x₁ \ solutionEdges d x₂) ∪
            (solutionEdges d x₂ \ solutionEdges d x₁) then β ^ 2 else 0 := by
    intro e
    simp only [NNReal.coe_one, div_one, Real.log_one, zero_add, add_sub_cancel_left]
    by_cases h1 : e ∈ solutionEdges d x₁ <;> by_cases h2 : e ∈ solutionEdges d x₂ <;>
      simp [h1, h2]
  simp_rw [hterm]
  have hdisj : Disjoint (solutionEdges d x₁ \ solutionEdges d x₂)
      (solutionEdges d x₂ \ solutionEdges d x₁) := disjoint_sdiff_sdiff
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_union_of_disjoint hdisj, card_sdiff_solutionEdges, card_sdiff_solutionEdges,
    solutionOverlap_comm x₂ x₁]
  have hle : Nat.choose (solutionOverlap x₁ x₂) d ≤ Nat.choose k d :=
    Nat.choose_le_choose d (solutionOverlap_le x₁ x₂)
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_sub hle]
  ring

/-- Upper bound $D(P_{\mathbf{x}_1} \| P_{\mathbf{x}_2}) \le \binom{k}{d} \beta^2$
(Lemma 17). -/
theorem toReal_klDiv_obsLaw_le {p k : ℕ} (d : ℕ) (β : ℝ) (x₁ x₂ : Solution p k) :
    (InformationTheory.klDiv (obsLaw d β x₁) (obsLaw d β x₂)).toReal ≤
      (Nat.choose k d : ℝ) * β ^ 2 := by
  rw [toReal_klDiv_obsLaw_eq]
  have hnonneg : (0 : ℝ) ≤ (Nat.choose (solutionOverlap x₁ x₂) d : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg β]

/-! ### 6. Failure Probability Decomposition (Lemma 1) -/

/-- Exact averaging formula for `jointPlantedLaw` over the uniform prior on `Solution p k`:
`(jointPlantedLaw p k d β).real S = (∑ x, (obsLaw d β x).real {Y | (x, Y) ∈ S}) / choose p k`. -/
theorem jointPlantedLaw_real_eq_avg {p k d : ℕ} (hkp : k ≤ p) (β : ℝ)
    {S : Set (Solution p k × ObsVec p d)} (hS : MeasurableSet S) :
    (jointPlantedLaw p k d β).real S =
      (∑ x : Solution p k, (obsLaw d β x).real {Y | (x, Y) ∈ S}) / (Nat.choose p k : ℝ) := by
  have _ : Nonempty (Solution p k) := nonempty_solution_of_le hkp
  have _ : ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k) d β)) :=
    ⟨fun x ↦ by change IsProbabilityMeasure (obsLaw d β x); infer_instance⟩
  rw [Measure.real_def, jointPlantedLaw_def, Measure.compProd_apply hS, lintegral_fintype]
  have hterm : ∀ x : Solution p k,
      (ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k) d β) x)
          (Prod.mk x ⁻¹' S) * uniformPrior p k {x} =
        (obsLaw d β x) {Y | (x, Y) ∈ S} * (Nat.choose p k : ℝ≥0∞)⁻¹ := by
    intro x
    have hker : ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k) d β) x =
        obsLaw d β x := rfl
    rw [hker, uniformPrior_def,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
      Finset.card_univ, card_solution]
    rfl
  simp_rw [hterm]
  have hne : ∀ x ∈ (Finset.univ : Finset (Solution p k)),
      (obsLaw d β x) {Y | (x, Y) ∈ S} * (Nat.choose p k : ℝ≥0∞)⁻¹ ≠ ∞ := by
    intro x _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.mpr (by
      exact_mod_cast (Nat.choose_pos hkp).ne'))
  rw [ENNReal.toReal_sum hne, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real_def]

private lemma measurableSet_of_solution_obs {p k d : ℕ} {P : Solution p k → ObsVec p d → Prop}
    (hP : ∀ x : Solution p k, MeasurableSet {Y : ObsVec p d | P x Y}) :
    MeasurableSet {ω : Solution p k × ObsVec p d | P ω.1 ω.2} := by
  have heq : {ω : Solution p k × ObsVec p d | P ω.1 ω.2} =
      ⋃ x : Solution p k, ({x} : Set (Solution p k)) ×ˢ {Y : ObsVec p d | P x Y} := by
    ext ⟨x, Y⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hP x)

/-- Union bound for $k'$-partial recovery failure (Lemma 1,
Eq. (7)):
`1 - P_r^{(k')} ≤ ∑ m < k', P(∃ xHat ∈ S_m(x), S(x) < S(xHat))`. -/
theorem one_sub_partialRecoveryProb_le_sum_overlapShell {p k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkp : k ≤ p) (β : ℝ) {k' : ℕ} (hk' : k' ≤ k) {est : ObsVec p d → Solution p k}
    (hest : IsMLEEstimator d est) :
    1 - partialRecoveryProb d β k' est ≤
      ∑ m ∈ Finset.range k',
        (jointPlantedLaw p k d β).real
          {ω | ∃ xHat ∈ overlapShell ω.1 m,
            subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} := by
  have _ : Nonempty (Solution p k) := nonempty_solution_of_le hkp
  obtain ⟨hmeas_est, hest_max⟩ := (isMLEEstimator_def d est).mp hest
  have hS_rec : MeasurableSet {ω : Solution p k × ObsVec p d |
      k' ≤ solutionOverlap (est ω.2) ω.1} := by
    refine measurableSet_of_solution_obs (P := fun x Y ↦ k' ≤ solutionOverlap (est Y) x) fun x ↦ ?_
    have hset : {Y : ObsVec p d | k' ≤ solutionOverlap (est Y) x} =
        est ⁻¹' {z : Solution p k | k' ≤ solutionOverlap z x} := rfl
    rw [hset]
    exact hmeas_est (by trivial)
  have hcompl : {ω : Solution p k × ObsVec p d | k' ≤ solutionOverlap (est ω.2) ω.1}ᶜ =
      {ω : Solution p k × ObsVec p d | solutionOverlap (est ω.2) ω.1 < k'} := by
    ext ω
    simp [not_le]
  have hprob : 1 - partialRecoveryProb d β k' est =
      (jointPlantedLaw p k d β).real
        {ω : Solution p k × ObsVec p d | solutionOverlap (est ω.2) ω.1 < k'} := by
    rw [partialRecoveryProb_def, ← probReal_compl_eq_one_sub hS_rec, hcompl]
  rw [hprob, jointPlantedLaw_real_eq_avg hkp β (hcompl ▸ hS_rec.compl)]
  have hS_shell : ∀ m : ℕ, MeasurableSet {ω : Solution p k × ObsVec p d |
      ∃ xHat ∈ overlapShell ω.1 m,
        subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} := by
    intro m
    refine measurableSet_of_solution_obs
      (P := fun x Y ↦ ∃ xHat ∈ overlapShell x m,
        subhypergraphScore d Y x < subhypergraphScore d Y xHat) fun x ↦ ?_
    have heq : {Y : ObsVec p d | ∃ xHat ∈ overlapShell x m,
        subhypergraphScore d Y x < subhypergraphScore d Y xHat} =
        ⋃ xHat ∈ overlapShell x m,
          {Y | subhypergraphScore d Y x < subhypergraphScore d Y xHat} := by
      ext Y
      simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun xHat _ ↦
      measurableSet_lt (measurable_subhypergraphScore d x) (measurable_subhypergraphScore d xHat)
  have h_ptwise : ∀ x : Solution p k,
      (obsLaw d β x).real {Y | solutionOverlap (est Y) x < k'} ≤
        ∑ m ∈ Finset.range k', (obsLaw d β x).real
          {Y | ∃ xHat ∈ overlapShell x m,
            subhypergraphScore d Y x < subhypergraphScore d Y xHat} := by
    intro x
    let E_tie : Set (ObsVec p d) :=
      ⋃ xHat ∈ Finset.univ.filter (fun z : Solution p k ↦ z ≠ x),
        {Y | subhypergraphScore d Y xHat = subhypergraphScore d Y x}
    have hE_tie_zero : (obsLaw d β x).real E_tie = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have h_ub := measureReal_biUnion_finset_le (μ := obsLaw d β x)
        (Finset.univ.filter (fun z : Solution p k ↦ z ≠ x))
        fun xHat ↦ {Y | subhypergraphScore d Y xHat = subhypergraphScore d Y x}
      refine h_ub.trans (Finset.sum_nonpos fun xHat hxHat ↦ ?_)
      have hne : xHat ≠ x := (Finset.mem_filter.mp hxHat).2
      rw [Measure.real_def, obsLaw_subhypergraphScore_eq_zero hd hdk β hne, ENNReal.toReal_zero]
    have hsub : {Y : ObsVec p d | solutionOverlap (est Y) x < k'} ⊆
        (⋃ m ∈ Finset.range k', {Y | ∃ xHat ∈ overlapShell x m,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat}) ∪ E_tie := by
      intro Y hY
      simp only [Set.mem_ofPred_eq] at hY
      have hm_mem : solutionOverlap (est Y) x ∈ Finset.range k' := Finset.mem_range.mpr hY
      have hne : est Y ≠ x := by
        intro heq
        rw [heq, solutionOverlap_self] at hY
        omega
      have hm_shell : est Y ∈ overlapShell x (solutionOverlap (est Y) x) := by
        rw [mem_overlapShell_iff, solutionOverlap_comm]
      have hle : subhypergraphScore d Y x ≤ subhypergraphScore d Y (est Y) := hest_max Y x
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (Set.mem_biUnion hm_mem ⟨est Y, hm_shell, hlt⟩)
      · refine Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) ?_)
        exact heq.symm
    have h1 : (obsLaw d β x).real {Y | solutionOverlap (est Y) x < k'} ≤
        (obsLaw d β x).real
          (⋃ m ∈ Finset.range k', {Y | ∃ xHat ∈ overlapShell x m,
            subhypergraphScore d Y x < subhypergraphScore d Y xHat}) +
          (obsLaw d β x).real E_tie :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [hE_tie_zero, add_zero] at h1
    have h2 : (obsLaw d β x).real
          (⋃ m ∈ Finset.range k', {Y | ∃ xHat ∈ overlapShell x m,
            subhypergraphScore d Y x < subhypergraphScore d Y xHat}) ≤
        ∑ m ∈ Finset.range k', (obsLaw d β x).real
          {Y | ∃ xHat ∈ overlapShell x m,
            subhypergraphScore d Y x < subhypergraphScore d Y xHat} :=
      measureReal_biUnion_finset_le (μ := obsLaw d β x) (Finset.range k')
        fun m ↦ {Y | ∃ xHat ∈ overlapShell x m,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat}
    exact h1.trans h2
  calc
    (∑ x : Solution p k, (obsLaw d β x).real {Y | (x, Y) ∈
        {ω : Solution p k × ObsVec p d | solutionOverlap (est ω.2) ω.1 < k'}}) /
          (Nat.choose p k : ℝ)
        ≤ (∑ x : Solution p k, ∑ m ∈ Finset.range k', (obsLaw d β x).real
            {Y | ∃ xHat ∈ overlapShell x m,
              subhypergraphScore d Y x < subhypergraphScore d Y xHat}) /
            (Nat.choose p k : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h_ptwise x)
        (Nat.cast_nonneg _)
    _ = ∑ m ∈ Finset.range k',
          (jointPlantedLaw p k d β).real
            {ω | ∃ xHat ∈ overlapShell ω.1 m,
              subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact (jointPlantedLaw_real_eq_avg hkp β (hS_shell m)).symm

/-- Lower bound on exact-recovery failure via a single overlap shell (Lemma 1,
Eq. (8)):
`P(∃ xHat ∈ S_m(x), S(x) < S(xHat)) ≤ 1 - P_r`. -/
theorem one_sub_exactRecoveryProb_ge_overlapShell {p k d : ℕ} (hkp : k ≤ p) (β : ℝ) (m : ℕ)
    {est : ObsVec p d → Solution p k} (hest : IsMLEEstimator d est) :
    (jointPlantedLaw p k d β).real
        {ω | ∃ xHat ∈ overlapShell ω.1 m,
          subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} ≤
      1 - exactRecoveryProb d β est := by
  have _ : Nonempty (Solution p k) := nonempty_solution_of_le hkp
  obtain ⟨hmeas_est, hest_max⟩ := (isMLEEstimator_def d est).mp hest
  have hS_exact : MeasurableSet {ω : Solution p k × ObsVec p d | est ω.2 = ω.1} := by
    refine measurableSet_of_solution_obs (P := fun x Y ↦ est Y = x) fun x ↦ ?_
    have hset : {Y : ObsVec p d | est Y = x} = est ⁻¹' {x} := rfl
    rw [hset]
    exact hmeas_est (measurableSet_singleton x)
  have hcompl : {ω : Solution p k × ObsVec p d | est ω.2 = ω.1}ᶜ =
      {ω : Solution p k × ObsVec p d | est ω.2 ≠ ω.1} := by
    ext ω
    simp
  have hprob : 1 - exactRecoveryProb d β est =
      (jointPlantedLaw p k d β).real {ω : Solution p k × ObsVec p d | est ω.2 ≠ ω.1} := by
    rw [exactRecoveryProb_def, ← probReal_compl_eq_one_sub hS_exact, hcompl]
  rw [hprob]
  refine measureReal_mono fun ω hω ↦ ?_
  rcases hω with ⟨xHat, _, hlt⟩
  have hle : subhypergraphScore d ω.2 xHat ≤ subhypergraphScore d ω.2 (est ω.2) :=
    hest_max ω.2 xHat
  intro heq
  rw [heq] at hle
  linarith

end Papers.arxiv_2011_11500

end
