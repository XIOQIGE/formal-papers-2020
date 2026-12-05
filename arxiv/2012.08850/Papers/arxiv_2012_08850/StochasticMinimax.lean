module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sion

/-!
# Stochastic Min-Max Equality over Weakly Compact Convex Ambiguity Sets

This module formalizes convexity for families of probability measures together with the
Shapiro--Kleywegt stochastic min-max equality from the Appendix of Cherukuri and Hota,
*Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms.

Given a nonempty, convex, weakly compact family $\mathcal{M}$ of Borel probability measures on a
metric space $\Xi$, a closed convex decision set $T \subseteq \mathbb{R}^n$ with a convex
neighborhood $V$ satisfying $T \subseteq \mathrm{int}(V)$, and an integrand
$g : \mathbb{R}^n \times \Xi \to \mathbb{R}$ that is integrable on $V \times \mathcal{M}$,
convex in $t \in V$ for each $\xi \in \Xi$, bounded above in expectation over $\mathcal{M}$ at each
$t \in V$, minimized over $T$ at some $\bar{t} \in T$, and bounded and upper semicontinuous in
$\xi$ for all $t$ in a neighborhood of $\bar{t}$, the minimax and maximin values over
$T \times \mathcal{M}$ coincide.

## Main declarations

* `Papers.arxiv_2012_08850.IsConvexProbSet`: convexity of a subset of `ProbabilityMeasure Ξ`
  under `ProbabilityMeasure.convexComb`, with `Papers.arxiv_2012_08850.isConvexProbSet_def`,
  `Papers.arxiv_2012_08850.isConvexProbSet_iff`,
  `Papers.arxiv_2012_08850.isConvexProbSet_singleton`,
  `Papers.arxiv_2012_08850.isConvexProbSet_univ`, and
  `Papers.arxiv_2012_08850.not_isConvexProbSet_pair`.
* `Papers.arxiv_2012_08850.probSegment`: closed convex segment of all convex combinations
  joining two probability measures, with
  `Papers.arxiv_2012_08850.isConvexProbSet_probSegment` and
  `Papers.arxiv_2012_08850.isCompact_probSegment`.
* `Papers.arxiv_2012_08850.stochastic_minimax_ereal`,
  `Papers.arxiv_2012_08850.stochastic_minimax_real`: repaired Shapiro--Kleywegt stochastic
  min-max equality in `EReal` and guarded `ℝ` forms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Appendix:

*  (lines 547--553):
  `Papers.arxiv_2012_08850.stochastic_minimax_ereal`,
  `Papers.arxiv_2012_08850.stochastic_minimax_real`, and
  `Papers.arxiv_2012_08850.IsConvexProbSet` (see also
  `Papers.arxiv_2012_08850.stochastic_minimax_counterexample_without_convexity` in
  `Papers.arxiv_2012_08850.StochasticMinimaxExamples`).

## Formalization Notes

* In `arXiv:2012.08850v1`, Appendix  (citing Shapiro and Kleywegt,
  2002) states $\mathcal{M}$ as a nonempty and weakly compact set of probability measures on
  $(\Xi, \mathcal{B}(\Xi))$ without stating convexity of $\mathcal{M}$. Without convexity, the
  two-point set $\mathcal{M} = \{\delta_0, \delta_1\}$ on $\Xi = \mathbb{R}$ with
  $T = V = \mathbb{R}$ and $g(t, \xi) = \cos(\pi \xi)\, t + t^2$ is nonempty and weakly compact
  and satisfies every stated hypothesis at $\bar{t} = 0$, yet has minimax value $0$ and maximin
  value $-1/4$ (formalized in
  `Papers.arxiv_2012_08850.stochastic_minimax_counterexample_without_convexity`). Adding
  `Papers.arxiv_2012_08850.IsConvexProbSet M` restores the Shapiro--Kleywegt min-max equality
  (`Papers.arxiv_2012_08850.stochastic_minimax_ereal`,
  `Papers.arxiv_2012_08850.stochastic_minimax_real`).
* Boundedness and upper semicontinuity of $g(t, \cdot)$ for every $t$ in a neighborhood of
  $\bar{t}$ already provides boundedness and upper semicontinuity at $\bar{t}$ itself, so separate
  continuity of $g(\bar{t}, \cdot)$ is omitted in
  `Papers.arxiv_2012_08850.stochastic_minimax_ereal` and
  `Papers.arxiv_2012_08850.stochastic_minimax_real` as a strict generalization.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section ConvexProbSet

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- A set `M` of probability measures on `Ξ` is convex if it is closed under probability convex
combinations `ProbabilityMeasure.convexComb hab P Q` for all weights `a + b = 1` in `ℝ≥0∞`. -/
def IsConvexProbSet (M : Set (ProbabilityMeasure Ξ)) : Prop :=
  ∀ P ∈ M, ∀ Q ∈ M, ∀ {a b : ℝ≥0∞} (hab : a + b = 1),
    ProbabilityMeasure.convexComb hab P Q ∈ M

/-- Definitional unfolding of `Papers.arxiv_2012_08850.IsConvexProbSet`. -/
theorem isConvexProbSet_def (M : Set (ProbabilityMeasure Ξ)) :
    IsConvexProbSet M =
      (∀ P ∈ M, ∀ Q ∈ M, ∀ {a b : ℝ≥0∞} (hab : a + b = 1),
        ProbabilityMeasure.convexComb hab P Q ∈ M) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2012_08850.IsConvexProbSet`. -/
@[simp, grind =]
theorem isConvexProbSet_iff {M : Set (ProbabilityMeasure Ξ)} :
    IsConvexProbSet M ↔
      ∀ P ∈ M, ∀ Q ∈ M, ∀ {a b : ℝ≥0∞} (hab : a + b = 1),
        ProbabilityMeasure.convexComb hab P Q ∈ M :=
  Iff.rfl

/-- Every singleton `{P}` of probability measures satisfies `IsConvexProbSet`. -/
theorem isConvexProbSet_singleton (P : ProbabilityMeasure Ξ) :
    IsConvexProbSet ({P} : Set (ProbabilityMeasure Ξ)) := by
  rw [isConvexProbSet_iff]
  rintro Q hQ R hR a b hab
  rw [Set.mem_singleton_iff] at hQ hR ⊢
  rw [hQ, hR]
  exact ProbabilityMeasure.convexComb_self hab P

/-- The full space `Set.univ` of probability measures satisfies `IsConvexProbSet`. -/
theorem isConvexProbSet_univ : IsConvexProbSet (Set.univ : Set (ProbabilityMeasure Ξ)) :=
  isConvexProbSet_iff.mpr fun _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- A two-point set `{P, Q}` of distinct probability measures is not convex. -/
theorem not_isConvexProbSet_pair {P Q : ProbabilityMeasure Ξ} (hne : P ≠ Q) :
    ¬ IsConvexProbSet ({P, Q} : Set (ProbabilityMeasure Ξ)) := by
  intro hconv
  have hab : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hmem := isConvexProbSet_iff.mp hconv P (by simp) Q (by simp) hab
  let w : ℝ≥0 := ((2 : ℝ≥0∞)⁻¹).toNNReal
  have hw_coe : (w : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (by norm_num))
  have hw_sum : (w : ℝ) + (w : ℝ) = 1 := by
    have hnn : w + w = 1 := ENNReal.coe_injective (by simp [hw_coe, ENNReal.inv_two_add_inv_two])
    exact_mod_cast hnn
  have hw_val : (w : ℝ) = 1 / 2 := by linarith
  rcases hmem with hP | hQ
  · apply hne
    refine ProbabilityMeasure.eq_of_forall_apply_eq P Q fun s _ ↦ NNReal.coe_injective ?_
    have heval : (w : ℝ) * (P s : ℝ) + (w : ℝ) * (Q s : ℝ) = (P s : ℝ) := by
      simpa [ProbabilityMeasure.convexComb_apply, w] using
        congr_arg (fun μ : ProbabilityMeasure Ξ ↦ (μ s : ℝ)) hP
    rw [hw_val] at heval
    linarith
  · apply hne
    have hQ' : ProbabilityMeasure.convexComb hab P Q = Q := Set.mem_singleton_iff.mp hQ
    refine ProbabilityMeasure.eq_of_forall_apply_eq P Q fun s _ ↦ NNReal.coe_injective ?_
    have heval : (w : ℝ) * (P s : ℝ) + (w : ℝ) * (Q s : ℝ) = (Q s : ℝ) := by
      simpa [ProbabilityMeasure.convexComb_apply, w] using
        congr_arg (fun μ : ProbabilityMeasure Ξ ↦ (μ s : ℝ)) hQ'
    rw [hw_val] at heval
    linarith

/-- The closed convex segment of probability measures joining `P` and `Q`, consisting of all
convex combinations `ProbabilityMeasure.convexComb hab P Q` with `a + b = 1` in `ℝ≥0∞`. -/
def probSegment (P Q : ProbabilityMeasure Ξ) : Set (ProbabilityMeasure Ξ) :=
  {R | ∃ (a b : ℝ≥0∞) (hab : a + b = 1), R = ProbabilityMeasure.convexComb hab P Q}

/-- Definitional unfolding of `Papers.arxiv_2012_08850.probSegment`. -/
theorem probSegment_def (P Q : ProbabilityMeasure Ξ) :
    probSegment P Q =
      {R | ∃ (a b : ℝ≥0∞) (hab : a + b = 1), R = ProbabilityMeasure.convexComb hab P Q} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2012_08850.probSegment`. -/
@[simp, grind =]
theorem mem_probSegment_iff {P Q R : ProbabilityMeasure Ξ} :
    R ∈ probSegment P Q ↔
      ∃ (a b : ℝ≥0∞) (hab : a + b = 1), R = ProbabilityMeasure.convexComb hab P Q :=
  Iff.rfl

/-- Left endpoint membership `P ∈ probSegment P Q`. -/
theorem left_mem_probSegment (P Q : ProbabilityMeasure Ξ) : P ∈ probSegment P Q :=
  ⟨1, 0, add_zero 1, (ProbabilityMeasure.convexComb_zero_right (add_zero 1) P Q).symm⟩

/-- Right endpoint membership `Q ∈ probSegment P Q`. -/
theorem right_mem_probSegment (P Q : ProbabilityMeasure Ξ) : Q ∈ probSegment P Q :=
  ⟨0, 1, zero_add 1, (ProbabilityMeasure.convexComb_zero_left (zero_add 1) P Q).symm⟩

/-- Every probability segment `probSegment P Q` is nonempty. -/
theorem probSegment_nonempty (P Q : ProbabilityMeasure Ξ) : (probSegment P Q).Nonempty :=
  ⟨P, left_mem_probSegment P Q⟩

/-- If `P ≠ Q`, the probability segment `probSegment P Q` is nontrivial (non-singleton). -/
theorem probSegment_nontrivial {P Q : ProbabilityMeasure Ξ} (hne : P ≠ Q) :
    (probSegment P Q).Nontrivial :=
  ⟨P, left_mem_probSegment P Q, Q, right_mem_probSegment P Q, hne⟩

/-- The closed segment `probSegment P Q` of two probability measures satisfies
`IsConvexProbSet`. -/
theorem isConvexProbSet_probSegment (P Q : ProbabilityMeasure Ξ) :
    IsConvexProbSet (probSegment P Q) := by
  rw [isConvexProbSet_iff]
  rintro R₁ ⟨a₁, b₁, hab₁, rfl⟩ R₂ ⟨a₂, b₂, hab₂, rfl⟩ c d hcd
  have hab : (c * a₁ + d * a₂) + (c * b₁ + d * b₂) = 1 := by
    calc (c * a₁ + d * a₂) + (c * b₁ + d * b₂)
        = c * (a₁ + b₁) + d * (a₂ + b₂) := by ring
      _ = c * 1 + d * 1 := by rw [hab₁, hab₂]
      _ = 1 := by simp [hcd]
  refine ⟨c * a₁ + d * a₂, c * b₁ + d * b₂, hab, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [ProbabilityMeasure.toMeasure_convexComb, add_apply, smul_apply, smul_eq_mul]
  ring

/-- On any topological measurable space with measurable open sets, the closed probability segment
`probSegment P Q` is weakly compact (`IsCompact`). -/
theorem isCompact_probSegment [TopologicalSpace Ξ] [OpensMeasurableSpace Ξ]
    (P Q : ProbabilityMeasure Ξ) : IsCompact (probSegment P Q) := by
  have hab_nn : ∀ t : Set.Icc (0 : ℝ≥0) 1,
      ((1 - t.1 : ℝ≥0) : ℝ≥0∞) + (t.1 : ℝ≥0∞) = 1 := fun t ↦ by
    norm_cast
    exact tsub_add_cancel_of_le t.2.2
  let γ : Set.Icc (0 : ℝ≥0) 1 → ProbabilityMeasure Ξ :=
    fun t ↦ ProbabilityMeasure.convexComb (hab_nn t) P Q
  have hrange : probSegment P Q = Set.range γ := by
    ext R
    simp only [mem_probSegment_iff, Set.mem_range]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      have ha_top : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
      have hb_top : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
      let t₀ : ℝ≥0 := b.toNNReal
      have ht₀_coe : (t₀ : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb_top
      have ht₀_le : t₀ ≤ 1 := by
        have hb_le : b ≤ 1 := le_add_self.trans_eq hab
        exact ENNReal.coe_le_one_iff.mp (ht₀_coe.trans_le hb_le)
      have ha_eq : ((1 - t₀ : ℝ≥0) : ℝ≥0∞) = a := by
        let s₀ : ℝ≥0 := a.toNNReal
        have hs₀_coe : (s₀ : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha_top
        have hst : s₀ + t₀ = 1 :=
          ENNReal.coe_injective (by simp [hs₀_coe, ht₀_coe, hab])
        have hs_eq : 1 - t₀ = s₀ := by
          rw [← hst, add_tsub_cancel_right]
        rw [hs_eq, hs₀_coe]
      refine ⟨⟨t₀, zero_le, ht₀_le⟩, ProbabilityMeasure.toMeasure_injective ?_⟩
      simp only [γ, ProbabilityMeasure.toMeasure_convexComb, ha_eq, ht₀_coe]
    · rintro ⟨t, rfl⟩
      exact ⟨_, _, hab_nn t, rfl⟩
  have hγ_cont : Continuous γ := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have heq : (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ ∫ ξ, f ξ ∂(γ t : Measure Ξ)) =
        fun t ↦ (1 - (t.1 : ℝ)) * (∫ ξ, f ξ ∂(P : Measure Ξ)) +
          (t.1 : ℝ) * (∫ ξ, f ξ ∂(Q : Measure Ξ)) := by
      ext t
      have hmeas : (γ t : Measure Ξ) =
          (1 - t.1 : ℝ≥0) • (P : Measure Ξ) + t.1 • (Q : Measure Ξ) := by
        simp only [γ, ProbabilityMeasure.toMeasure_convexComb, Measure.coe_nnreal_smul]
      rw [hmeas]
      have hintP : Integrable f ((1 - t.1 : ℝ≥0) • (P : Measure Ξ)) :=
        (BoundedContinuousFunction.integrable (P : Measure Ξ) f).smul_measure ENNReal.coe_ne_top
      have hintQ : Integrable f (t.1 • (Q : Measure Ξ)) :=
        (BoundedContinuousFunction.integrable (Q : Measure Ξ) f).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hintP hintQ, integral_smul_nnreal_measure,
        integral_smul_nnreal_measure]
      simp only [NNReal.smul_def, NNReal.coe_sub t.2.2, NNReal.coe_one, smul_eq_mul]
    rw [heq]
    have hval : Continuous (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ (t.1 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_subtype_val
    fun_prop
  have : CompactSpace (Set.Icc (0 : ℝ≥0) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [hrange]
  exact isCompact_range hγ_cont

end ConvexProbSet

section Helpers

private lemma integral_convexComb_real {Ξ : Type*} [MeasurableSpace Ξ]
    {P Q : ProbabilityMeasure Ξ} {ψ : Ξ → ℝ}
    (hintP : Integrable ψ (P : Measure Ξ)) (hintQ : Integrable ψ (Q : Measure Ξ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1,
      ∫ ξ, ψ ξ ∂(ProbabilityMeasure.convexComb hab' P Q : Measure Ξ) =
        a * ∫ ξ, ψ ξ ∂(P : Measure Ξ) + b * ∫ ξ, ψ ξ ∂(Q : Measure Ξ) := by
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨hab', ?_⟩
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hintP.smul_measure ENNReal.ofReal_ne_top)
      (hintQ.smul_measure ENNReal.ofReal_ne_top)]
  simp only [ENNReal.ofReal, Measure.coe_nnreal_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, smul_eq_mul]

private lemma upperSemicontinuous_integral_of_isBounded_of_usc
    {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    {h : Ξ → ℝ} (hbdd : Bornology.IsBounded (Set.range h)) (husc : UpperSemicontinuous h) :
    UpperSemicontinuous (fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, h ξ ∂(P : Measure Ξ)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbdd
  let B : ℝ := max C 0
  have hB_nonneg : 0 ≤ B := le_max_right C 0
  have h_abs : ∀ ξ : Ξ, |h ξ| ≤ B := fun ξ ↦ by
    have hmem := hC ⟨ξ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left C 0)
  have h_int : ∀ Q : ProbabilityMeasure Ξ, Integrable h (Q : Measure Ξ) := fun Q ↦
    Integrable.of_bound husc.measurable.aestronglyMeasurable B
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact h_abs ξ)
  intro P c hc
  have : Nonempty Ξ := P.nonempty
  let hk_fn (k : ℕ) (ξ : Ξ) : ℝ :=
    sSup (Set.range fun ω : Ξ ↦ h ω - ((k : ℝ) + 1) * dist ξ ω)
  have hk_bdd (k : ℕ) (ξ : Ξ) :
      BddAbove (Set.range fun ω : Ξ ↦ h ω - ((k : ℝ) + 1) * dist ξ ω) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨ω, rfl⟩
    have hd : 0 ≤ ((k : ℝ) + 1) * dist ξ ω := mul_nonneg (by positivity) dist_nonneg
    linarith [(abs_le.mp (h_abs ω)).2]
  have h_le_hk (k : ℕ) (ξ : Ξ) : h ξ ≤ hk_fn k ξ := by
    simpa only [dist_self, mul_zero, sub_zero] using le_csSup (hk_bdd k ξ) ⟨ξ, rfl⟩
  have hk_le_of (k : ℕ) (ξ : Ξ) {M : ℝ}
      (hM : ∀ ω : Ξ, h ω - ((k : ℝ) + 1) * dist ξ ω ≤ M) : hk_fn k ξ ≤ M :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hM ω)
  have hk_abs (k : ℕ) (ξ : Ξ) : |hk_fn k ξ| ≤ B := by
    refine abs_le.mpr ⟨(abs_le.mp (h_abs ξ)).1.trans (h_le_hk k ξ), hk_le_of k ξ fun ω ↦ ?_⟩
    have hd : 0 ≤ ((k : ℝ) + 1) * dist ξ ω := mul_nonneg (by positivity) dist_nonneg
    linarith [(abs_le.mp (h_abs ω)).2]
  have hk_lip (k : ℕ) : LipschitzWith (k + 1) (hk_fn k) := by
    refine LipschitzWith.of_le_add_mul (k + 1) fun ξ₁ ξ₂ ↦ hk_le_of k ξ₁ fun ω ↦ ?_
    have htri : dist ξ₂ ω ≤ dist ξ₁ ξ₂ + dist ξ₁ ω :=
      dist_comm ξ₁ ξ₂ ▸ dist_triangle ξ₂ ξ₁ ω
    have hω : h ω - ((k : ℝ) + 1) * dist ξ₂ ω ≤ hk_fn k ξ₂ :=
      le_csSup (hk_bdd k ξ₂) ⟨ω, rfl⟩
    have hcast : ((k + 1 : ℝ≥0) : ℝ) = (k : ℝ) + 1 := by norm_cast
    rw [hcast]
    have hmul : ((k : ℝ) + 1) * dist ξ₂ ω ≤ ((k : ℝ) + 1) * (dist ξ₁ ξ₂ + dist ξ₁ ω) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    linarith
  let H (k : ℕ) : Ξ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (hk_fn k) (hk_lip k).continuous B
      fun ξ ↦ by rw [Real.norm_eq_abs]; exact hk_abs k ξ
  have hk_tendsto (ξ : Ξ) : Tendsto (fun k : ℕ ↦ H k ξ) atTop (𝓝 (h ξ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (husc ξ (h ξ + ε / 2) (by linarith))
    obtain ⟨K, hK⟩ := exists_nat_ge ((B - h ξ) / δ)
    refine ⟨K, fun k hk ↦ ?_⟩
    change dist (hk_fn k ξ) (h ξ) < ε
    have hle : hk_fn k ξ ≤ h ξ + ε / 2 := by
      refine hk_le_of k ξ fun ω ↦ ?_
      rcases lt_or_ge (dist ξ ω) δ with hlt | hge
      · have hω : h ω < h ξ + ε / 2 := hδ (by rwa [dist_comm])
        have hd : 0 ≤ ((k : ℝ) + 1) * dist ξ ω := mul_nonneg (by positivity) dist_nonneg
        linarith
      · have hk_ge : (B - h ξ) / δ ≤ (k : ℝ) + 1 := by
          have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        have hm₁ : B - h ξ ≤ ((k : ℝ) + 1) * δ := (div_le_iff₀ hδ_pos).mp hk_ge
        have hm₂ : ((k : ℝ) + 1) * δ ≤ ((k : ℝ) + 1) * dist ξ ω :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        linarith [(abs_le.mp (h_abs ω)).2]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h_le_hk k ξ))]
    linarith
  have hint_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ ξ, H k ξ ∂(P : Measure Ξ)) atTop (𝓝 (∫ ξ, h ξ ∂(P : Measure Ξ))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun k ↦ (H k).continuous.measurable.aestronglyMeasurable)
      (integrable_const B)
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact hk_abs k ξ)
      (Eventually.of_forall hk_tendsto)
  obtain ⟨k, hk_lt⟩ := (hint_tendsto.eventually (isOpen_Iio.mem_nhds hc)).exists
  have hΦ_cont : Continuous (fun Q : ProbabilityMeasure Ξ ↦ ∫ ξ, H k ξ ∂(Q : Measure Ξ)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (H k)
  filter_upwards [hΦ_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hk_lt)] with Q hQ_lt
  have hle_Q : ∫ ξ, h ξ ∂(Q : Measure Ξ) ≤ ∫ ξ, H k ξ ∂(Q : Measure Ξ) :=
    integral_mono (h_int Q) (BoundedContinuousFunction.integrable (Q : Measure Ξ) (H k))
      (h_le_hk k)
  exact hle_Q.trans_lt hQ_lt

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (f '' s)) :
    ((sSup (f '' s) : ℝ) : EReal) = sSup ((fun x ↦ (f x : EReal)) '' s) := by
  refine le_antisymm ?_ ?_
  · generalize hS : sSup ((fun x ↦ (f x : EReal)) '' s) = S
    induction S using EReal.rec with
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hs
      have hle : (f x₀ : EReal) ≤ ⊥ := hS ▸ le_sSup ⟨x₀, hx₀, rfl⟩
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp hle))
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (csSup_le (hs.image f) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hle : (f x : EReal) ≤ (r : EReal) := hS ▸ le_sSup ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    | top => exact le_top
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (f '' s)) :
    ((sInf (f '' s) : ℝ) : EReal) = sInf ((fun x ↦ (f x : EReal)) '' s) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · generalize hI : sInf ((fun x ↦ (f x : EReal)) '' s) = I
    induction I using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (le_csInf (hs.image f) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hle : (r : EReal) ≤ (f x : EReal) := hI ▸ sInf_le ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    | top =>
      obtain ⟨x₀, hx₀⟩ := hs
      have hle : ⊤ ≤ (f x₀ : EReal) := hI ▸ sInf_le ⟨x₀, hx₀, rfl⟩
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hle))

private lemma convexOn_integral_fst {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ξ] {V : Set E} {g : E × Ξ → ℝ} {μ : Measure Ξ}
    (hV_conv : Convex ℝ V) (hint : ∀ t ∈ V, Integrable (fun ξ ↦ g (t, ξ)) μ)
    (hconv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ g (t, ξ))) :
    ConvexOn ℝ V (fun t ↦ ∫ ξ, g (t, ξ) ∂μ) := by
  refine ⟨hV_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have ht_mem : a • t₁ + b • t₂ ∈ V := hV_conv ht₁ ht₂ ha hb hab
  have hint_comb : Integrable (fun ξ ↦ g (a • t₁ + b • t₂, ξ)) μ := hint _ ht_mem
  have hint_rhs : Integrable (fun ξ ↦ a * g (t₁, ξ) + b * g (t₂, ξ)) μ :=
    ((hint t₁ ht₁).const_mul a).add ((hint t₂ ht₂).const_mul b)
  have hle := integral_mono hint_comb hint_rhs fun ξ ↦ (hconv ξ).2 ht₁ ht₂ ha hb hab
  rw [integral_add ((hint t₁ ht₁).const_mul a) ((hint t₂ ht₂).const_mul b),
    integral_const_mul, integral_const_mul] at hle
  simpa [smul_eq_mul] using hle

end Helpers

/-! ### Repaired Shapiro--Kleywegt stochastic min-max equality -/

section StochasticMinimax

/-- **Shapiro--Kleywegt stochastic min-max equality (`EReal` form)**: let $\mathcal{M}$ be a
nonempty, convex (`Papers.arxiv_2012_08850.IsConvexProbSet`), and weakly compact set of Borel
probability measures on a metric space $\Xi$, let $T \subseteq \mathbb{R}^n$ be closed and convex
with a convex set $V \subseteq \mathbb{R}^n$ satisfying $T \subseteq \mathrm{int}(V)$, and let
$g : \mathbb{R}^n \times \Xi \to \mathbb{R}$ be integrable on $V \times \mathcal{M}$, bounded above
in expectation over $\mathcal{M}$ at each $t \in V$, and convex on $V$ in its first argument for
each $\xi \in \Xi$. If $\bar{t} \in T$ minimizes $t \mapsto \sup_{P \in \mathcal{M}} \int g(t, \xi)
\,\mathrm{d}P$ on $T$ and $g(t, \cdot)$ is bounded and upper semicontinuous on $\Xi$ for all $t$ in
a neighborhood of $\bar{t}$, then
$\inf_{t \in T} \sup_{P \in \mathcal{M}} \int g(t, \xi)\,\mathrm{d}P =
\sup_{P \in \mathcal{M}} \inf_{t \in T} \int g(t, \xi)\,\mathrm{d}P$ in `EReal`. -/
theorem stochastic_minimax_ereal
    {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {M : Set (ProbabilityMeasure Ξ)} {T V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {tBar : EuclideanSpace ℝ (Fin n)}
    (hM_ne : M.Nonempty) (hM_conv : IsConvexProbSet M)
    (hM_comp : IsCompact M) (hT_closed : IsClosed T) (hT_conv : Convex ℝ T)
    (hV_conv : Convex ℝ V) (hTV : T ⊆ interior V)
    (hint : ∀ t ∈ V, ∀ P ∈ M, Integrable (fun ξ ↦ g (t, ξ)) (P : Measure Ξ))
    (hbdd : ∀ t ∈ V,
      BddAbove ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' M))
    (hconv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ g (t, ξ)))
    (htBar_mem : tBar ∈ T)
    (htBar : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' M))
      T tBar)
    (husc : ∀ᶠ t in 𝓝 tBar,
      Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
        UpperSemicontinuous (fun ξ ↦ g (t, ξ))) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
        ((∫ ξ, g (t, ξ) ∂(P : Measure Ξ) : ℝ) : EReal)) '' M)) '' T) =
      sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun t ↦
        ((∫ ξ, g (t, ξ) ∂(P : Measure Ξ) : ℝ) : EReal)) '' T)) '' M) := by
  classical
  let F := (Ξ →ᵇ ℝ) → ℝ
  let ι : ProbabilityMeasure Ξ → F := fun P f ↦ ∫ ξ, f ξ ∂(P : Measure Ξ)
  have hι_cont : Continuous ι :=
    continuous_pi fun f ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hι_inj : Function.Injective ι := by
    intro P Q hPQ
    have hfin : P.toFiniteMeasure = Q.toFiniteMeasure :=
      FiniteMeasure.ext_of_forall_integral_eq fun f ↦ congr_fun hPQ f
    exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding Ξ).injective hfin
  let Y : Set F := ι '' M
  have hY_ne : Y.Nonempty := hM_ne.image ι
  have hY_comp : IsCompact Y := hM_comp.image hι_cont
  have hY_conv : Convex ℝ Y := by
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
    have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨ProbabilityMeasure.convexComb hab' P₁ P₂,
      isConvexProbSet_iff.mp hM_conv P₁ hP₁ P₂ hP₂ hab', funext fun f ↦ ?_⟩
    exact (integral_convexComb_real
      (BoundedContinuousFunction.integrable (P₁ : Measure Ξ) f)
      (BoundedContinuousFunction.integrable (P₂ : Measure Ξ) f) ha hb hab).choose_spec
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  let homeo : M ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.image ι M hι_inj)
    (Continuous.subtype_mk (hι_cont.comp continuous_subtype_val) _)
  have ⟨P₀, _⟩ := hM_ne
  let μOf (y : F) : ProbabilityMeasure Ξ := if hy : y ∈ Y then (homeo.symm ⟨y, hy⟩).1 else P₀
  have hμOf_mem : ∀ {y : F}, y ∈ Y → μOf y ∈ M := fun {y} hy ↦ by
    simp only [μOf, dite_eq_left hy]; exact (homeo.symm ⟨y, hy⟩).2
  have hμOf_ι : ∀ {P : ProbabilityMeasure Ξ}, P ∈ M → μOf (ι P) = P := fun {P} hP ↦ by
    have hy : ι P ∈ Y := ⟨P, hP, rfl⟩
    simp only [μOf, dite_eq_left hy]
    have hsymm : homeo.symm ⟨ι P, hy⟩ = ⟨P, hP⟩ := homeo.symm_apply_eq.mpr (Subtype.ext rfl)
    exact congr_arg Subtype.val hsymm
  let φ (P : ProbabilityMeasure Ξ) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)
  have hφ_conv : ∀ P ∈ M, ConvexOn ℝ V (φ P) := fun P hP ↦
    convexOn_integral_fst hV_conv (fun t ht ↦ hint t ht P hP) hconv
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds (hTV htBar_mem)) husc)
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hball_sub : Metric.closedBall tBar r ⊆
      interior V ∩ {t | Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
        UpperSemicontinuous (fun ξ ↦ g (t, ξ))} :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := T ∩ Metric.closedBall tBar r
  have htBar_K₁ : tBar ∈ K₁ := ⟨htBar_mem, Metric.mem_closedBall_self hr_pos.le⟩
  have hK₁_conv : Convex ℝ K₁ := hT_conv.inter (convex_closedBall tBar r)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall tBar r).inter_left hT_closed
  have hK₁_intV : K₁ ⊆ interior V := fun t ht ↦ (hball_sub ht.2).1
  let L (t : EuclideanSpace ℝ (Fin n)) (y : F) : ℝ := φ (μOf y) t
  have hL_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun t ↦ L t y) K₁ := fun y hy ↦
    ((hφ_conv (μOf y) (hμOf_mem hy)).continuousOn_interior.mono hK₁_intV).lowerSemicontinuousOn
  have hL_qconv : ∀ y ∈ Y, QuasiconvexOn ℝ K₁ (fun t ↦ L t y) := fun y hy ↦
    ((hφ_conv (μOf y) (hμOf_mem hy)).subset
      (hK₁_intV.trans interior_subset) hK₁_conv).quasiconvexOn
  have hL_usc : ∀ t ∈ K₁, UpperSemicontinuousOn (fun y ↦ L t y) Y := fun t ht ↦ by
    obtain ⟨hbdd_t, husc_t⟩ := (hball_sub ht.2).2
    have husc_P := upperSemicontinuous_integral_of_isBounded_of_usc hbdd_t husc_t
    rw [← upperSemicontinuousOn_iff_restrict]
    have heq_res : Y.domRestrict (fun y ↦ L t y) = (fun m : M ↦ φ m.1 t) ∘ homeo.symm := by
      ext ⟨y, hy⟩; simp [L, μOf, hy]
    rw [heq_res]
    exact (husc_P.comp continuous_subtype_val).comp homeo.symm.continuous
  have hL_qconc : ∀ t ∈ K₁, QuasiconcaveOn ℝ Y (fun y ↦ L t y) := fun t ht ↦ by
    have htV : t ∈ V := interior_subset (hK₁_intV ht)
    refine ConcaveOn.quasiconcaveOn ⟨hY_conv, ?_⟩
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
    obtain ⟨hab', hint_eq⟩ :=
      integral_convexComb_real (hint t htV P₁ hP₁) (hint t htV P₂ hP₂) ha hb hab
    have hPcomb_mem : ProbabilityMeasure.convexComb hab' P₁ P₂ ∈ M :=
      isConvexProbSet_iff.mp hM_conv P₁ hP₁ P₂ hP₂ hab'
    have hι_comb : a • ι P₁ + b • ι P₂ = ι (ProbabilityMeasure.convexComb hab' P₁ P₂) :=
      funext fun f ↦ (integral_convexComb_real
        (BoundedContinuousFunction.integrable (P₁ : Measure Ξ) f)
        (BoundedContinuousFunction.integrable (P₂ : Measure Ξ) f) ha hb hab).choose_spec.symm
    rw [hι_comb]
    simp only [L, hμOf_ι hP₁, hμOf_ι hP₂, hμOf_ι hPcomb_mem, φ, smul_eq_mul]
    exact hint_eq.ge
  obtain ⟨tStar, htStar, yStar, hyStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn ⟨tBar, htBar_K₁⟩ hK₁_conv hK₁_comp hL_lsc hL_qconv
      hY_conv hY_ne hY_comp hL_usc hL_qconc
  let PStar : ProbabilityMeasure Ξ := μOf yStar
  have hPStar_mem : PStar ∈ M := hμOf_mem hyStar
  let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ φ P tBar) '' M)
  have htBar_V : tBar ∈ V := interior_subset (hTV htBar_mem)
  have hv_le_on_K₁ : ∀ t ∈ K₁, v ≤ φ PStar t := fun t ht ↦
    (htBar htStar.1).trans <| csSup_le (hM_ne.image _) <| by
      rintro _ ⟨P, hP, rfl⟩
      simpa only [L, hμOf_ι hP, PStar] using hsaddle t ht (ι P) ⟨P, hP, rfl⟩
  have hPStar_tBar_eq : φ PStar tBar = v :=
    le_antisymm (le_csSup (hbdd tBar htBar_V) ⟨PStar, hPStar_mem, rfl⟩)
      (hv_le_on_K₁ tBar htBar_K₁)
  have hloc_min : IsLocalMinOn (φ PStar) T tBar := by
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds tBar hr_pos))] with t ht
    exact hPStar_tBar_eq.trans_le (hv_le_on_K₁ t ht)
  have hglob_min : IsMinOn (φ PStar) T tBar :=
    IsMinOn.of_isLocalMinOn_of_convexOn htBar_mem hloc_min
      ((hφ_conv PStar hPStar_mem).subset (hTV.trans interior_subset) hT_conv)
  refine le_antisymm (le_trans ?_ (show (v : EReal) ≤ _ from ?_)) ?_
  · refine sInf_le_of_le ⟨tBar, htBar_mem, rfl⟩ (sSup_le ?_)
    rintro _ ⟨P, hP, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup (hbdd tBar htBar_V) ⟨P, hP, rfl⟩)
  · refine le_sSup_of_le ⟨PStar, hPStar_mem, rfl⟩ (le_sInf ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hPStar_tBar_eq ▸ hglob_min ht)
  · refine sSup_le ?_; rintro _ ⟨P, hP, rfl⟩; refine le_sInf ?_; rintro _ ⟨t, ht, rfl⟩
    exact sInf_le_of_le ⟨t, ht, rfl⟩ (le_sSup ⟨P, hP, rfl⟩)

/-- **Shapiro--Kleywegt stochastic min-max equality (guarded `ℝ` form)**: under the hypotheses of
`Papers.arxiv_2012_08850.stochastic_minimax_ereal`, if in addition each expectation slice
$t \mapsto \int g(t, \xi)\,\mathrm{d}P$ ($P \in \mathcal{M}$) is bounded below on $T$, then the
real-valued minimax and maximin values agree:
$\inf_{t \in T} \sup_{P \in \mathcal{M}} \int g(t, \xi)\,\mathrm{d}P =
\sup_{P \in \mathcal{M}} \inf_{t \in T} \int g(t, \xi)\,\mathrm{d}P$. -/
theorem stochastic_minimax_real
    {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}
    {M : Set (ProbabilityMeasure Ξ)} {T V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {tBar : EuclideanSpace ℝ (Fin n)}
    (hM_ne : M.Nonempty) (hM_conv : IsConvexProbSet M)
    (hM_comp : IsCompact M) (hT_closed : IsClosed T) (hT_conv : Convex ℝ T)
    (hV_conv : Convex ℝ V) (hTV : T ⊆ interior V)
    (hint : ∀ t ∈ V, ∀ P ∈ M, Integrable (fun ξ ↦ g (t, ξ)) (P : Measure Ξ))
    (hbdd : ∀ t ∈ V,
      BddAbove ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' M))
    (hbdd_below : ∀ P ∈ M,
      BddBelow ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' T))
    (hconv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ g (t, ξ)))
    (htBar_mem : tBar ∈ T)
    (htBar : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' M))
      T tBar)
    (husc : ∀ᶠ t in 𝓝 tBar,
      Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
        UpperSemicontinuous (fun ξ ↦ g (t, ξ))) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
        ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' M)) '' T) =
      sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun t ↦
        ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)) '' T)) '' M) := by
  let φ (P : ProbabilityMeasure Ξ) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ∫ ξ, g (t, ξ) ∂(P : Measure Ξ)
  obtain ⟨P₀, hP₀⟩ := hM_ne
  have hT_ne : T.Nonempty := ⟨tBar, htBar_mem⟩
  have houter_below : BddBelow ((fun t ↦ sSup ((fun P ↦ φ P t) '' M)) '' T) := by
    refine ⟨sInf ((fun t ↦ φ P₀ t) '' T), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (csInf_le (hbdd_below P₀ hP₀) ⟨t, ht, rfl⟩).trans
      (le_csSup (hbdd t (interior_subset (hTV ht))) ⟨P₀, hP₀, rfl⟩)
  have houter_above : BddAbove ((fun P ↦ sInf ((fun t ↦ φ P t) '' T)) '' M) := by
    refine ⟨sSup ((fun P ↦ φ P tBar) '' M), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (csInf_le (hbdd_below P hP) ⟨tBar, htBar_mem, rfl⟩).trans
      (le_csSup (hbdd tBar (interior_subset (hTV htBar_mem))) ⟨P, hP, rfl⟩)
  have hlhs :
      ((sInf ((fun t ↦ sSup ((fun P ↦ φ P t) '' M)) '' T) : ℝ) : EReal) =
        sInf ((fun t ↦ sSup ((fun P ↦ ((φ P t : ℝ) : EReal)) '' M)) '' T) := by
    rw [ereal_coe_sInf_image hT_ne houter_below]
    congr 1
    ext z
    simp only [Set.mem_image]
    refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
    rw [ereal_coe_sSup_image ⟨P₀, hP₀⟩ (hbdd t (interior_subset (hTV ht)))]
  have hrhs :
      ((sSup ((fun P ↦ sInf ((fun t ↦ φ P t) '' T)) '' M) : ℝ) : EReal) =
        sSup ((fun P ↦ sInf ((fun t ↦ ((φ P t : ℝ) : EReal)) '' T)) '' M) := by
    rw [ereal_coe_sSup_image ⟨P₀, hP₀⟩ houter_above]
    congr 1
    ext z
    simp only [Set.mem_image]
    refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
    rw [ereal_coe_sInf_image hT_ne (hbdd_below P hP)]
  have hEq := stochastic_minimax_ereal ⟨P₀, hP₀⟩ hM_conv hM_comp hT_closed hT_conv
    hV_conv hTV hint hbdd hconv htBar_mem htBar husc
  exact EReal.coe_eq_coe_iff.mp (hlhs.trans (hEq.trans hrhs.symm))

end StochasticMinimax

end Papers.arxiv_2012_08850
